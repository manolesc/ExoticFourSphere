import MonopoleEquations.ControlledCharts.DivisorExtensionMapDerivative
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

attribute [local fun_prop] analyticAt_fst analyticAt_snd

lemma eventually_isOffDivisor_and_extensionMap_three_ne_zero (D : TubeFace) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), w), IsOffDivisor D q ∧ extensionMap D q 3 ≠ 0 := by
  have c2 : ContinuousAt (fun q : ComplexTwoSpace => q.2) ((0 : ℂ), w) := continuous_snd.continuousAt
  have e0 : ∀ᶠ q in 𝓝 ((0 : ℂ), w), q.2 ≠ 0 := c2.eventually (eventually_ne_nhds hw0)
  have e1 : ∀ᶠ q in 𝓝 ((0 : ℂ), w), q.2 ≠ 1 := c2.eventually (eventually_ne_nhds hw1)
  have ed : ∀ᶠ q in 𝓝 ((0 : ℂ), w), extensionDenominator D q ≠ 0 :=
    (analyticAt_extensionDenominator D _).continuousAt.eventually (eventually_ne_nhds (extensionDenominator_zero_left_ne_zero D w hw1))
  have eH : ∀ᶠ q in 𝓝 ((0 : ℂ), w), (1 : ℂ) - q.1 * q.2 ≠ 0 :=
    (by fun_prop : Continuous fun q : ComplexTwoSpace => (1 : ℂ) - q.1 * q.2).continuousAt.eventually
      (eventually_ne_nhds (by simp))
  have e3 : ∀ᶠ q in 𝓝 ((0 : ℂ), w), extensionMap D q 3 ≠ 0 :=
    (analyticAt_extensionMap D 3 (extensionDenominator_zero_left_ne_zero D w hw1)).continuousAt.eventually (eventually_ne_nhds (extensionMap_three_ne_zero D hw1))
  filter_upwards [e0, e1, ed, eH, e3] with q h0 h1 hd hH h3 using ⟨⟨h0, h1, hd, fun _ => hH⟩, h3⟩

variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

lemma complexPairToRealFourSpace_zero : complexPairToRealFourSpace 0 = 0 := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1]; exact map_zero L

lemma isSmoothNear_logSumSq_and_inner_complexSecondDeriv_eq (D : TubeFace) {q : ComplexTwoSpace} (hd : extensionDenominator D q ≠ 0) (h3 : extensionMap D q 3 ≠ 0) :
    IsSmoothNear (fun y => Real.log (∑ i, ‖extensionMap D (realFourSpaceToComplexPair y) i‖ ^ 2)) (complexPairToRealFourSpace q) ∧
    ∀ v, ⟪complexSecondDeriv (fun y => Real.log (∑ i, ‖extensionMap D (realFourSpaceToComplexPair y) i‖ ^ 2)) (complexPairToRealFourSpace q) v, v⟫ =
      (∑ i, ∑ j, ‖extensionMap D (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) i * fderiv ℂ (fun q => extensionMap D q j) (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) (realFourSpaceToComplexPair v) -
        extensionMap D (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) j * fderiv ℂ (fun q => extensionMap D q i) (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) (realFourSpaceToComplexPair v)‖ ^ 2) /
        (∑ i, ‖extensionMap D (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) i‖ ^ 2) ^ 2 :=
  (Fact.out : HolomorphicMapCalculus).inner_complexSecondDeriv_log_sum_sq (h := fun i q => extensionMap D q i) (x := complexPairToRealFourSpace q)
    (fun i => by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_extensionMap D i hd) ⟨3, by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h3⟩

lemma isSmoothNear_logSumSqExtension_comp_realFourSpaceToComplexPair (D : TubeFace) {q : ComplexTwoSpace} (hd : extensionDenominator D q ≠ 0) (h3 : extensionMap D q 3 ≠ 0) : IsSmoothNear (logSumSqExtension D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) :=
  (isSmoothNear_logSumSq_and_inner_complexSecondDeriv_eq D hd h3).1

lemma isSmoothNear_logSumSqExtension (D : TubeFace) {q : ComplexTwoSpace} (hd : extensionDenominator D q ≠ 0) (h3 : extensionMap D q 3 ≠ 0) : IsSmoothNear (logSumSqExtension D) q := by
  have e : logSumSqExtension D = (logSumSqExtension D ∘ realFourSpaceToComplexPair) ∘ complexPairToRealFourSpace := by funext y; simp [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  rw [e]; exact isSmoothNear_comp (isSmoothNear_logSumSqExtension_comp_realFourSpaceToComplexPair D hd h3) (isSmoothNear_complexPairToRealFourSpace q)

variable [Fact LogAbsDetFDerivPullbackProperties]

lemma complexSecondDeriv_logSumSqExtension_mem_posDef_on_divisor (D : TubeFace) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    complexSecondDeriv (logSumSqExtension D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace ((0 : ℂ), w)) ∈ posDefComplexLinearOperators := by
  have hd := extensionDenominator_zero_left_ne_zero D w hw1
  have h3 := extensionMap_three_ne_zero D hw1
  have hsm := isSmoothNear_logSumSqExtension_comp_realFourSpaceToComplexPair D hd h3
  rw [← ((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ _ hsm).1]
  intro v hv
  have hf := (isSmoothNear_logSumSq_and_inner_complexSecondDeriv_eq D hd h3).2 v
  simp only [realFourSpaceToComplexPair_complexPairToRealFourSpace] at hf
  have e : (logSumSqExtension D ∘ realFourSpaceToComplexPair) = fun y => Real.log (∑ i, ‖extensionMap D (realFourSpaceToComplexPair y) i‖ ^ 2) := rfl
  rw [e, hf]
  have hz : realFourSpaceToComplexPair v ≠ 0 := by
    intro h; apply hv; rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v, h, complexPairToRealFourSpace_zero]
  obtain ⟨i, j, hij⟩ := exists_extensionMap_minor_fderiv_ne_zero D hw0 hw1 (realFourSpaceToComplexPair v) hz
  refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hij) 2⟩⟩)
    (pow_pos (Finset.sum_pos' (fun _ _ => by positivity)
      ⟨3, Finset.mem_univ _, pow_pos (norm_pos_iff.2 h3) 2⟩) 2)

variable [Fact FaceSymmetryProperties]

lemma complexSecondDeriv_faceChart_eq_rawFaceChart (D : TubeFace) {p : ComplexTwoSpace} (ha : p.1 ≠ 0) (hg : IsOffDivisor D p) :
    complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (logSumSqTwoForms ∘ rawFaceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by
  set u' := rawFaceChart D p with hu'def
  have hu' : u' ∈ genericLocus := rawFaceChart_mem_genericLocus D ha hg
  have han : AnalyticAt ℂ (rawFaceChart D) (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_rawFaceChart D ha hg
  obtain ⟨hsmφ, hJ, -, -, -⟩ := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt han
  have hNJ : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), NormalizesComplexStructure (fderiv ℝ (realMapOfComplexPairMap (rawFaceChart D)) y) := by
    filter_upwards [hJ] with y hy using Or.inl hy
  have hφx : realMapOfComplexPairMap (rawFaceChart D) (complexPairToRealFourSpace p) = complexPairToRealFourSpace u' := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, u']
  obtain ⟨hMp, hhol, -, hlev⟩ := (Fact.out : FaceSymmetryProperties).faceSymmetry_holomorphic_invariant D u' hu'
  have hsm := (Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth
  have hsF : ∀ v ∈ genericLocus, IsSmoothNear (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace v) := fun v hv =>
    isSmoothNear_comp (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact (hsm.2 v hv).1) (isSmoothNear_realFourSpaceToComplexPair _)
  have hanS : AnalyticAt ℂ (MonopoleEquations.BubbleGluing.faceSymmetry D) (realFourSpaceToComplexPair (complexPairToRealFourSpace u')) := by
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    rcases hhol with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · norm_num at h
  have hU1 : IsSmoothNear (logSumSqTwoForms ∘ MonopoleEquations.BubbleGluing.faceSymmetry D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u') := by
    have e : logSumSqTwoForms ∘ MonopoleEquations.BubbleGluing.faceSymmetry D ∘ realFourSpaceToComplexPair = (logSumSqTwoForms ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (MonopoleEquations.BubbleGluing.faceSymmetry D) := by funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    rw [e]; refine isSmoothNear_comp ?_ ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt hanS).1
    have : realMapOfComplexPairMap (MonopoleEquations.BubbleGluing.faceSymmetry D) (complexPairToRealFourSpace u') = complexPairToRealFourSpace (MonopoleEquations.BubbleGluing.faceSymmetry D u') := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    rw [this]; exact hsF _ hMp
  have hU2 : IsSmoothNear (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u') := hsF u' hu'
  have e1 : logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair = (logSumSqTwoForms ∘ MonopoleEquations.BubbleGluing.faceSymmetry D ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (rawFaceChart D) := by
    funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, faceChart]
  have e2 : logSumSqTwoForms ∘ rawFaceChart D ∘ realFourSpaceToComplexPair = (logSumSqTwoForms ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (rawFaceChart D) := by funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have L := (Fact.out : ComplexSecondDerivCalculus)
  rw [e1, e2]
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [L.inner_complexSecondDeriv_comp_of_normalizes hsmφ (by rw [hφx]; exact hU1) hNJ, L.inner_complexSecondDeriv_comp_of_normalizes hsmφ (by rw [hφx]; exact hU2) hNJ, hφx, hlev]

lemma complexSecondDeriv_rawFaceChart_eq_logSumSqExtension (D : TubeFace) {p : ComplexTwoSpace} (hev : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 ∧ IsOffDivisor D q ∧ extensionMap D q 3 ≠ 0) :
    complexSecondDeriv (logSumSqTwoForms ∘ rawFaceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (logSumSqExtension D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by
  have hp := hev.self_of_nhds
  have L := (Fact.out : ComplexSecondDerivCalculus)
  have hev' : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (realFourSpaceToComplexPair y).1 ≠ 0 ∧ IsOffDivisor D (realFourSpaceToComplexPair y) ∧ extensionMap D (realFourSpaceToComplexPair y) 3 ≠ 0 := by
    have ht := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace p); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at ht; exact ht.eventually hev
  have heq : (logSumSqTwoForms ∘ rawFaceChart D ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 (complexPairToRealFourSpace p)] fun y => logSumSqExtension D (realFourSpaceToComplexPair y) - 2 * Real.log ‖extensionScalar D (realFourSpaceToComplexPair y)‖ := by
    filter_upwards [hev'] with y ⟨h1, h2, h3⟩
    have := (logSumSqExtension_eq_rawFaceChart_add_log_norm D h1 h2 h3).2.2; simp only [Function.comp]; linarith
  rw [(L.complexSecondDeriv_congr_eventuallyEq heq).self_of_nhds]
  have hU : IsSmoothNear (fun y => logSumSqExtension D (realFourSpaceToComplexPair y)) (complexPairToRealFourSpace p) := isSmoothNear_logSumSqExtension_comp_realFourSpaceToComplexPair D hp.2.1.2.2.1 hp.2.2
  have hpl := (Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt (h := extensionScalar D) (x := complexPairToRealFourSpace p) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_extensionScalar D hp.2.1)
  have hg0 : extensionScalar D (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) ≠ 0 := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact (logSumSqExtension_eq_rawFaceChart_add_log_norm D hp.1 hp.2.1 hp.2.2).1
  obtain ⟨hsmL, hlevL⟩ := hpl.2.2.2.1 hg0
  have hsm2 : IsSmoothNear (fun y => 2 * Real.log ‖extensionScalar D (realFourSpaceToComplexPair y)‖) (complexPairToRealFourSpace p) := by
    filter_upwards [hsmL] with y hy using contDiffAt_const.mul hy
  rw [(L.complexSecondDeriv_add_sub hU hsm2).2, L.complexSecondDeriv_const_mul 2 hsmL, hlevL, smul_zero, sub_zero]
  rfl

theorem logSumSqExtendsAcrossDivisor_holds : LogSumSqExtendsAcrossDivisor := by
  intro D
  refine ⟨logSumSqExtension D, fun w hw0 hw1 => ?_⟩
  have hE := eventually_isOffDivisor_and_extensionMap_three_ne_zero D hw0 hw1
  refine ⟨isSmoothNear_logSumSqExtension D (extensionDenominator_zero_left_ne_zero D w hw1) (extensionMap_three_ne_zero D hw1), complexSecondDeriv_logSumSqExtension_mem_posDef_on_divisor D hw0 hw1, ?_⟩
  filter_upwards [hE.eventually_nhds] with p hp hp1
  have hev : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 ∧ IsOffDivisor D q ∧ extensionMap D q 3 ≠ 0 := by
    filter_upwards [hp, continuous_fst.continuousAt.eventually (eventually_ne_nhds hp1)] with q h1 h2
    exact ⟨h2, h1⟩
  rw [complexSecondDeriv_faceChart_eq_rawFaceChart D hp1 hp.self_of_nhds.1, complexSecondDeriv_rawFaceChart_eq_logSumSqExtension D hev]

end MonopoleEquations.DivisorExtensionMap
