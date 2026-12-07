import MonopoleEquations.NeckMetricEstimates.SmoothnessOfNeckMetric
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem contDiff_det : ContDiff ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (EuclideanSpace.proj (σ i) ∘L
        ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) M := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContinuousLinearMap.contDiff _)

theorem isOpen_setOf_mem_gluingRegion [Fact ProfileJetBounds] {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB c : ℝ} (hH : K.StandingHypotheses D CB) (hA : K.UniformlyPositive c) :
    IsOpen {z : ℝ × RealFourSpace | z.2 ∈ K.gluingRegion z.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p0, y0⟩ hz0
  have hR := (hA.2 p0 0 y0 hz0).1.2.2.2
  obtain ⟨h1, h2, h3⟩ := hz0
  have hB := baseGeometry_of_standingHypotheses hH
  have c1 : ∀ᶠ w : ℝ × RealFourSpace in 𝓝 (p0, y0), (realFourSpaceToComplexPair w.2).2 ∈ K.gluing.cuspComplement :=
    (contDiff_snd_realFourSpaceToComplexPair.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (hB.isOpen_cuspComplement.mem_nhds h1)
  have c2 : ∀ᶠ w : ℝ × RealFourSpace in 𝓝 (p0, y0), K.gluing.depth ^ (1 / 20 : ℝ) < BubblingData.height w.2 :=
    (contDiff_height.continuous.comp continuous_snd).continuousAt.eventually_const_lt h2
  have hjet := ((Fact.out : ProfileJetBounds).1 K hH.1 _ _ _ hR).2.1.self_of_nhds
  have hM : ContDiffAt ℝ ∞ (fun w : ℝ × RealFourSpace => K.widthAt w.1 w.2) (p0, y0) := by
    have h := hjet.comp (p0, y0) (contDiffAt_fst.prodMk
      ((contDiffAt_baseDepth hH h1).comp (g := K.baseDepth) (f := fun q : ℝ × RealFourSpace => q.2) (p0, y0) contDiffAt_snd))
    exact h
  have hX : ContDiffAt ℝ ∞ (fun w : ℝ × RealFourSpace => K.shiftedHeight w.2) (p0, y0) := by
    have h := (contDiffAt_shiftedHeight hH h1).comp (g := K.shiftedHeight) (f := fun q : ℝ × RealFourSpace => q.2) (p0, y0) contDiffAt_snd
    exact h
  have hg : ContinuousAt (fun w : ℝ × RealFourSpace => 11 / 20 * K.widthAt w.1 w.2 - K.shiftedHeight w.2) (p0, y0) :=
    ((continuousAt_const.mul hM.continuousAt).sub hX.continuousAt)
  have c3 : ∀ᶠ w : ℝ × RealFourSpace in 𝓝 (p0, y0), 0 < 11 / 20 * K.widthAt w.1 w.2 - K.shiftedHeight w.2 :=
    hg.eventually_const_lt (by simp only; linarith)
  filter_upwards [c1, c2, c3] with w a b d
  exact ⟨a, b, by linarith⟩

section
variable {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) [Fact ProfileJetBounds] [Fact CoframeComplexSecondDerivCalculus] {Z0 : TwoParameterSpace}
  (hz : (realFourSpaceToComplexPair Z0.2).2 ∈ K.gluing.cuspComplement) (hR : K.IsAdmissibleHeightDepth Z0.1.1 (BubblingData.height Z0.2) (K.baseDepth Z0.2))
  (hgood : ∀ᶠ Z in 𝓝 Z0, (realFourSpaceToComplexPair Z.2).2 ∈ K.gluing.cuspComplement ∧ K.IsAdmissibleHeightDepth Z.1.1 (BubblingData.height Z.2) (K.baseDepth Z.2))
  (hθ : (K.coframe Z0.1.2 Z0.2).IsInvertible)
include hH hgood hθ

theorem contDiffAt_complexSecondDerivMatrix : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.complexSecondDerivMatrix Z.1.1 Z.1.2 Z.2) Z0 := by
  have h1 : IsSmoothNear (fun Z : TwoParameterSpace => K.coframe Z.1.2 Z.2) Z0 := by
    filter_upwards [hgood] with Z hZ using contDiffAt_coframe hH hZ.1 hZ.2
  have h2 : IsSmoothNear (fun Z : TwoParameterSpace => K.potential Z.1.1 Z.1.2 Z.2) Z0 := by
    filter_upwards [hgood] with Z hZ using contDiffAt_potential hH hZ.1 hZ.2
  have h := ((Fact.out : CoframeComplexSecondDerivCalculus).isSmoothNear_parametric (E := ℝ × ℝ) h1 h2 hθ).1
  exact h.self_of_nhds

include hz hR
theorem contDiffAt_blendedMetricMatrix (hinv : (K.widthShiftedCoframe Z0.1.1 Z0.1.2 Z0.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.blendedMetricMatrix Z.1.1 Z.1.2 Z.2) Z0 := by
  show ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.interpolationWeight Z.1.1 Z.2 • K.complexSecondDerivMatrix Z.1.1 Z.1.2 Z.2 +
    (1 - K.interpolationWeight Z.1.1 Z.2) • K.neckMetricMatrix Z.1.1 Z.1.2 Z.2) Z0
  exact ((contDiffAt_interpolationWeight hH hz hR).smul (contDiffAt_complexSecondDerivMatrix hH hgood hθ)).add
    ((contDiffAt_const.sub (contDiffAt_interpolationWeight hH hz hR)).smul (contDiffAt_neckMetricMatrix hH hz hR hinv))

theorem contDiffAt_frame (hinv : (K.widthShiftedCoframe Z0.1.1 Z0.1.2 Z0.2).IsInvertible)
    (hP : K.blendedMetricMatrix Z0.1.1 Z0.1.2 Z0.2 ∈ posDefComplexLinearOperators) : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.frame Z.1.1 Z.1.2 Z.2) Z0 := by
  show ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.widthShiftedCoframe Z.1.1 Z.1.2 Z.2).inverse ∘L inverseSqrt (K.blendedMetricMatrix Z.1.1 Z.1.2 Z.2)) Z0
  have hO : K.blendedMetricMatrix Z0.1.1 Z0.1.2 Z0.2 ∈ positiveDefiniteOperators := fun v hv => hP.1.2 v hv
  have hi : ContDiffAt ℝ ∞ inverseSqrt (K.blendedMetricMatrix Z0.1.1 Z0.1.2 Z0.2) :=
    inverseSqrtProperties_holds.invSqrt_spec.1.contDiffAt (inverseSqrtProperties_holds.isOpen_posSymmPart.mem_nhds hO)
  have h2 := hi.comp Z0 (contDiffAt_blendedMetricMatrix hH hz hR hgood hθ hinv)
  exact (contDiffAt_inverse_widthShiftedCoframe hH hz hR hinv).clm_comp h2

theorem contDiffAt_logVolumeRatio (hL : (K.complexSecondDerivMatrix Z0.1.1 Z0.1.2 Z0.2 ∈ posDefComplexLinearOperators) ∨
      ∀ᶠ z : ℝ × RealFourSpace in 𝓝 (Z0.1.1, Z0.2), K.interpolationWeight z.1 z.2 = 0) :
    ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.logVolumeRatio Z.1.1 Z.1.2 Z.2) Z0 := by
  rcases hL with hP | hev
  · have hne : (K.complexSecondDerivMatrix Z0.1.1 Z0.1.2 Z0.2).det ≠ 0 := by
      intro h0
      have := (inverseSqrtProperties_holds.isInvertible_invSqrt_of_mem _ hP.1).2.2.1
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    have hdet : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.complexSecondDerivMatrix Z.1.1 Z.1.2 Z.2).det) Z0 :=
      contDiff_det.contDiffAt.comp Z0 (contDiffAt_complexSecondDerivMatrix hH hgood hθ)
    show ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.interpolationWeight Z.1.1 Z.2 *
      (Real.log (K.complexSecondDerivMatrix Z.1.1 Z.1.2 Z.2).det / 2 - K.potential Z.1.1 Z.1.2 Z.2)) Z0
    exact (contDiffAt_interpolationWeight hH hz hR).mul (((hdet.log hne).div_const 2).sub (contDiffAt_potential hH hz hR))
  · have hc : ContinuousAt (fun Z : TwoParameterSpace => (Z.1.1, Z.2)) Z0 :=
      (contDiff_fst_fst.continuous.prodMk continuous_snd).continuousAt
    have h2 : ∀ᶠ Z : TwoParameterSpace in 𝓝 Z0, K.interpolationWeight Z.1.1 Z.2 = 0 := hc.eventually hev
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with Z hZ
    show K.interpolationWeight Z.1.1 Z.2 * _ = 0
    rw [hZ, zero_mul]

end

end MonopoleEquations.SmoothParameterDependence
