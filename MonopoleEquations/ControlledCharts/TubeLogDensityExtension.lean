import MonopoleEquations.ControlledCharts.RawFaceChartDerivDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma faceChart_baseFace_eq_rawFaceChart (D : TubeFace) : faceChart (baseFace D) = rawFaceChart (baseFace D) := by cases D <;> rfl

lemma tubeChartDerivDet_ne_zero (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) : tubeChartDerivDet D q ≠ 0 := by
  obtain ⟨h0, -, -, hH⟩ := hg
  unfold tubeChartDerivDet
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false]
  · simp [ha, h0]
  · simp [h0, hH hD]

lemma isHolomorphicWithSignAt_rawFaceChart (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) : IsHolomorphicWithSignAt (rawFaceChart D) 1 q :=
  Or.inl ⟨rfl, analyticAt_rawFaceChart D ha hg, by rw [complexDerivDet_rawFaceChart D ha hg]; exact tubeChartDerivDet_ne_zero D ha hg⟩

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]

lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  unfold logNorm; rw [norm_div, Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]

variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]

lemma logVolumeDensity_add_logAbsDetFDeriv_rawFaceChart (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) (h3 : extensionMap D q 3 ≠ 0) :
    logVolumeDensity (rawFaceChart D q) + logAbsDetFDeriv (rawFaceChart D) q = logSumSqExtension D q - 2 * logNorm q.1 - 2 * logNorm (q.2 * (q.2 - 1)) := by
  obtain ⟨hg0, -, hk⟩ := logSumSqExtension_eq_rawFaceChart_add_log_norm D ha hg h3
  obtain ⟨hgq, hden⟩ := extensionScalar_eq_and_potentialDenominator_ne_zero D q ha hg
  have hlj := (((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt (rawFaceChart D) 1 q (isHolomorphicWithSignAt_rawFaceChart D ha hg)).2.2.2 rfl).1
  rw [complexDerivDet_rawFaceChart D ha hg] at hlj
  have hc := tubeChartDerivDet_ne_zero D ha hg
  have h0 := hg.1
  have h1 : q.2 - 1 ≠ 0 := sub_ne_zero.2 hg.2.1
  have hlog : Real.log ‖extensionScalar D q‖ = logNorm (tubeChartDerivDet D q) + logNorm q.1 + logNorm (q.2 * (q.2 - 1)) - logNorm (potentialDenominator (rawFaceChart D q)) := by
    change logNorm (extensionScalar D q) = _
    rw [hgq, logNorm_div (mul_ne_zero hc (mul_ne_zero ha (mul_ne_zero h0 h1))) hden,
      logNorm_mul hc (mul_ne_zero ha (mul_ne_zero h0 h1)), logNorm_mul ha (mul_ne_zero h0 h1)]
    ring
  have hu0 : logVolumeDensity (rawFaceChart D q) = logSumSqTwoForms (rawFaceChart D q) - 2 * logNorm (potentialDenominator (rawFaceChart D q)) := rfl
  rw [hu0, hlj, hk, hlog]; ring

def errorTermNearDivisor (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : ℝ :=
  logSumSqExtension D (tubeCoordChange k D p) - 2 * logNorm (tubeCoordChangeFactor k D p) - 2 * logNorm (tubeCoordChangeSnd k D p * (tubeCoordChangeSnd k D p - 1)) + logAbsDetFDeriv (tubeCoordChange k D) p - pantsLogDensity p.2

variable [Fact FaceSymmetryProperties]

theorem tubeLogDensityRatioExtends_of_tubeChartProperties [Fact TubeChartProperties] [Fact BubbleGluing.EventuallyTubeAtlas] : TubeLogDensityRatioExtends := by
  have hT : TubeChartProperties := Fact.out
  have hP : BubbleGluing.EventuallyTubeAtlas := Fact.out
  filter_upwards [hT, hP] with k hk hkP
  intro D
  refine ⟨errorTermNearDivisor k (baseFace D), fun w hw0 hw1 => ?_⟩
  set D0 := baseFace D with hD0
  obtain ⟨hsmM, hsmW, hM1, hW1, hloc, hev⟩ := (hk D0).1 w hw0 hw1
  obtain ⟨-, -, -, -, -, hevD⟩ := (hk D).1 w hw0 hw1
  have hτ : tubeCoordChange k D0 = fun p : ComplexTwoSpace => (p.1 * tubeCoordChangeFactor k D0 p, tubeCoordChangeSnd k D0 p) := rfl
  have hτsm : IsSmoothNear (tubeCoordChange k D0) ((0 : ℂ), w) := by
    rw [hτ]
    filter_upwards [hsmM, hsmW] with y h1 h2 using (contDiffAt_fst.mul h1).prodMk h2
  have hτ0 : tubeCoordChange k D0 ((0 : ℂ), w) = ((0 : ℂ), w) := by rw [hτ]; simp [hM1, hW1]
  have hww : w * (w - 1) ≠ 0 := mul_ne_zero hw0 (sub_ne_zero.2 hw1)
  refine ⟨?_, ?_, ?_⟩
  · have s1 : IsSmoothNear (logSumSqExtension D0 ∘ tubeCoordChange k D0) ((0 : ℂ), w) :=
      isSmoothNear_comp (by rw [hτ0]; exact isSmoothNear_logSumSqExtension D0 (extensionDenominator_zero_left_ne_zero D0 w hw1) (extensionMap_three_ne_zero D0 hw1)) hτsm
    have s2 : IsSmoothNear (logNorm ∘ tubeCoordChangeFactor k D0) ((0 : ℂ), w) := isSmoothNear_comp (by rw [hM1]; exact isSmoothNear_logNorm one_ne_zero) hsmM
    have s3' : IsSmoothNear (fun p => tubeCoordChangeSnd k D0 p * (tubeCoordChangeSnd k D0 p - 1)) ((0 : ℂ), w) := by
      filter_upwards [hsmW] with y hy using hy.mul (hy.sub contDiffAt_const)
    have s3 : IsSmoothNear (logNorm ∘ fun p => tubeCoordChangeSnd k D0 p * (tubeCoordChangeSnd k D0 p - 1)) ((0 : ℂ), w) :=
      isSmoothNear_comp (by simp only [hW1]; exact isSmoothNear_logNorm hww) s3'
    have s4 : IsSmoothNear (logAbsDetFDeriv (tubeCoordChange k D0)) ((0 : ℂ), w) := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ hloc).1
    have s5 : IsSmoothNear (pantsLogDensity ∘ Prod.snd) ((0 : ℂ), w) :=
      isSmoothNear_comp ((Fact.out : FaceSymmetryProperties).planePotential_invariant_strictSubharmonic w hw0 hw1).1 (Eventually.of_forall fun _ => contDiffAt_snd)
    filter_upwards [s1, s2, s3, s4, s5] with y h1 h2 h3 h4 h5
    exact (((h1.sub (contDiffAt_const.mul h2)).sub (contDiffAt_const.mul h3)).add h4).sub h5
  · have hWl : ∀ᶠ b in 𝓝 w, tubeCoordChangeSnd k D0 ((0 : ℂ), b) = b := by
      filter_upwards [eventually_ne_nhds hw0, eventually_ne_nhds hw1] with b hb0 hb1
      exact ((hk D0).1 b hb0 hb1).2.2.2.1
    have hlj : logAbsDetFDeriv (tubeCoordChange k D0) ((0 : ℂ), w) = 0 :=
      logAbsDetFDeriv_shear_eq_zero (hsmM.self_of_nhds.differentiableAt (by simp))
        (hsmW.self_of_nhds.differentiableAt (by simp)) hM1 hWl
    have huh : logSumSqExtension D0 ((0 : ℂ), w) = Real.log ((1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2) := by
      unfold logSumSqExtension; simp_rw [extensionMap_zero_left_eq_extensionOnDivisor D0 w hw1]; rw [sum_norm_sq_extensionOnDivisor]
    unfold errorTermNearDivisor
    rw [hτ0, hM1, hW1, hlj, huh]
    simp [logNorm, pantsLogDensity]
  · have E3 : ∀ᶠ p in 𝓝 ((0 : ℂ), w), IsOffDivisor D0 (tubeCoordChange k D0 p) ∧ extensionMap D0 (tubeCoordChange k D0 p) 3 ≠ 0 := by
      have ht : Tendsto (tubeCoordChange k D0) (𝓝 ((0 : ℂ), w)) (𝓝 ((0 : ℂ), w)) := by
        have := hτsm.self_of_nhds.continuousAt.tendsto; rwa [hτ0] at this
      exact ht.eventually (eventually_isOffDivisor_and_extensionMap_three_ne_zero D0 hw0 hw1)
    have E4 : ∀ᶠ p in 𝓝 ((0 : ℂ), w), tubeCoordChangeFactor k D0 p ≠ 0 :=
      hsmM.self_of_nhds.continuousAt.eventually (eventually_ne_nhds (by rw [hM1]; exact one_ne_zero))
    have E5 : ∀ᶠ p in 𝓝 ((0 : ℂ), w), IsSmoothLocalDiffeomorphAt (tubeCoordChange k D0) p := by
      obtain ⟨Φ, hx, heq⟩ := hloc
      filter_upwards [Φ.open_source.mem_nhds hx] with y hy using ⟨Φ, hy, heq⟩
    filter_upwards [hev.eventually_nhds, hevD, E3, E4, E5] with p h1 h2 h3 h4 h5 hp1
    have hdom := (h2 hp1).2.2.1
    rw [((Fact.out : FaceSymmetryProperties).tubeLogDensityRatio_eq_baseFace k hkP D p hdom).1]
    have hq1 : (tubeCoordChange k D0 p).1 ≠ 0 := by rw [hτ]; exact mul_ne_zero hp1 h4
    have heq : tubeChart k D0 =ᶠ[𝓝 p] rawFaceChart D0 ∘ tubeCoordChange k D0 := by
      filter_upwards [h1, continuous_fst.continuousAt.eventually (eventually_ne_nhds hp1)] with p' a b
      rw [(a b).2.2.2, hD0, faceChart_baseFace_eq_rawFaceChart]; rfl
    have hlj : logAbsDetFDeriv (tubeChart k D0) p = logAbsDetFDeriv (rawFaceChart D0 ∘ tubeCoordChange k D0) p := by unfold logAbsDetFDeriv; rw [heq.fderiv_eq]
    have hloc0 := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt (rawFaceChart D0) 1 _ (isHolomorphicWithSignAt_rawFaceChart D0 hq1 h3.1)).1
    have hcomp := ((Fact.out : LogAbsDetFDerivPullbackProperties).logAbsDetFDeriv_comp (rawFaceChart D0) (tubeCoordChange k D0) p h5 hloc0).1
    have hk0 := logVolumeDensity_add_logAbsDetFDeriv_rawFaceChart D0 hq1 h3.1 h3.2
    have hlg : logNorm (tubeCoordChange k D0 p).1 = logNorm p.1 + logNorm (tubeCoordChangeFactor k D0 p) := by rw [hτ]; exact logNorm_mul hp1 h4
    have hsnd : (tubeCoordChange k D0 p).2 = tubeCoordChangeSnd k D0 p := rfl
    unfold tubeLogDensityRatio errorTermNearDivisor
    rw [← hD0, hlj, hcomp, heq.self_of_nhds]
    simp only [Function.comp] at hk0 ⊢
    rw [hlg, hsnd] at hk0
    linarith

end MonopoleEquations.DivisorExtensionMap

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.DivisorExtensionMap

theorem logSumSqExtendsAcrossDivisor [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] : LogSumSqExtendsAcrossDivisor :=
  MonopoleEquations.DivisorExtensionMap.logSumSqExtendsAcrossDivisor_holds

instance instFactErrorTermExtends
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] : Fact LogSumSqExtendsAcrossDivisor :=
  ⟨logSumSqExtendsAcrossDivisor⟩

theorem tubeLogDensityRatioExtends [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact TubeChartProperties]
    [Fact BubbleGluing.EventuallyTubeAtlas] : TubeLogDensityRatioExtends :=
  tubeLogDensityRatioExtends_of_tubeChartProperties

instance instFactTubeLogDensityRatioExtends
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact TubeChartProperties]
    [Fact BubbleGluing.EventuallyTubeAtlas] : Fact TubeLogDensityRatioExtends := ⟨tubeLogDensityRatioExtends⟩

end MonopoleEquations.BubbleGluing
