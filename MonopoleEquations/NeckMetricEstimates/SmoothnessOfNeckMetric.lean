import MonopoleEquations.NeckMetricEstimates.SmoothnessOfPotential
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

theorem mul_sqrt_depth_pos_and_depth_pos {K : BubblingData} (hN : K.NumericalHypotheses) : 0 < K.kappa * √K.gluing.depth ∧ 0 < K.gluing.depth := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have ha : 0 < K.kappa * √K.gluing.depth := by linarith
  refine ⟨ha, ?_⟩
  have : 0 < √K.gluing.depth := by
    rcases (Real.sqrt_nonneg K.gluing.depth).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at ha; exact absurd ha (lt_irrefl 0)
  exact Real.sqrt_pos.1 this

section
variable {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) [Fact ProfileJetBounds] {Z0 : TwoParameterSpace}
  (hz : (realFourSpaceToComplexPair Z0.2).2 ∈ K.gluing.cuspComplement) (hR : K.IsAdmissibleHeightDepth Z0.1.1 (BubblingData.height Z0.2) (K.baseDepth Z0.2))
include hH hz hR

theorem lengthOffset_add_baseDepth_pos : 0 < K.constants.lengthOffset + K.baseDepth Z0.2 := by
  have := hH.1.1; have := hR.2.1; linarith

theorem contDiffAt_fderiv_widthAt : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => fderiv ℝ (K.widthAt Z.1.1) Z.2) Z0 := by
  have hjet := ((Fact.out : ProfileJetBounds).1 K hH.1 _ _ _ hR).2.1.self_of_nhds
  have hg : ContDiffAt ℝ ∞ (fun q : TwoParameterSpace × RealFourSpace => (q.1.1.1, K.baseDepth q.2)) (Z0, Z0.2) :=
    (contDiff_fst_fst.comp contDiff_fst).contDiffAt.prodMk
      ((contDiffAt_baseDepth hH hz).comp (g := K.baseDepth) (f := fun q : TwoParameterSpace × RealFourSpace => q.2) (Z0, Z0.2) contDiffAt_snd)
  have h3 := hjet.comp (Z0, Z0.2) hg
  have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (Z : TwoParameterSpace) (y : RealFourSpace) => K.widthAt Z.1.1 y) (Z0, Z0.2) := h3
  exact h2.fderiv contDiffAt_snd infty_add_one_le_infty

theorem contDiffAt_widthCutoff : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.widthCutoff Z.1.1 Z.2) Z0 := by
  have e : (fun Z : TwoParameterSpace => K.widthCutoff Z.1.1 Z.2) =
      fun Z => smoothStep (5 * ((BubblingData.height Z.2 + K.baseDepth Z.2 / 2) / K.widthAt Z.1.1 Z.2) - 2) := rfl
  rw [e]
  have ha : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => BubblingData.height Z.2) Z0 := (contDiff_height.comp contDiff_snd).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => 5 * ((BubblingData.height Z.2 + K.baseDepth Z.2 / 2) / K.widthAt Z.1.1 Z.2) - 2) Z0 :=
    ((contDiffAt_const (c := (5 : ℝ))).mul ((ha.add ((contDiffAt_baseDepth_snd hH hz hR).div_const 2)).div
      (contDiffAt_widthAt hH hz hR) (widthAt_pos hH hz hR).ne')).sub contDiffAt_const
  have h3 := contDiff_smoothStep.contDiffAt.comp Z0 h1
  exact h3

theorem contDiffAt_widthShiftedCoframe : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.widthShiftedCoframe Z.1.1 Z.1.2 Z.2) Z0 := by
  show ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.coframe Z.1.2 Z.2 +
    ofComplexCoords (Complex.ofRealCLM ∘L (K.widthCutoff Z.1.1 Z.2 • fderiv ℝ (K.widthAt Z.1.1) Z.2)) 0) Z0
  exact (contDiffAt_coframe hH hz hR).add (contDiffAt_ofComplexCoords (contDiffAt_const.clm_comp
    ((contDiffAt_widthCutoff hH hz hR).smul (contDiffAt_fderiv_widthAt hH hz hR))) contDiffAt_const)

theorem contDiffAt_fderiv_shiftedHeight : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => fderiv ℝ K.shiftedHeight Z.2) Z0 := by
  have h := ((contDiffAt_shiftedHeight hH hz).fderiv_right infty_add_one_le_infty).comp Z0 contDiffAt_snd
  exact h

theorem contDiffAt_fderiv_baseDepth : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => fderiv ℝ K.baseDepth Z.2) Z0 := by
  have h := ((contDiffAt_baseDepth hH hz).fderiv_right infty_add_one_le_infty).comp Z0 contDiffAt_snd
  exact h

theorem contDiffAt_inverse_widthShiftedCoframe (hinv : (K.widthShiftedCoframe Z0.1.1 Z0.1.2 Z0.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.widthShiftedCoframe Z.1.1 Z.1.2 Z.2).inverse) Z0 := by
  obtain ⟨E, hE⟩ := hinv
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (K.widthShiftedCoframe Z0.1.1 Z0.1.2 Z0.2) := by
    rw [← hE]; exact contDiffAt_map_inverse E
  have h2 := h1.comp Z0 (contDiffAt_widthShiftedCoframe hH hz hR)
  exact h2

theorem contDiffAt_neckMetricMatrix (hinv : (K.widthShiftedCoframe Z0.1.1 Z0.1.2 Z0.2).IsInvertible) :
    ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.neckMetricMatrix Z.1.1 Z.1.2 Z.2) Z0 := by
  have hl := (((contDiffAt_widthCutoff hH hz hR).smul (contDiffAt_fderiv_widthAt hH hz hR)).sub (contDiffAt_fderiv_shiftedHeight hH hz hR)).clm_comp
    (contDiffAt_inverse_widthShiftedCoframe hH hz hR hinv)
  have hb := (contDiffAt_fderiv_baseDepth hH hz hR).clm_comp (contDiffAt_inverse_widthShiftedCoframe hH hz hR hinv)
  have i1 : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => (K.widthAt Z.1.1 Z.2 ^ 2)⁻¹) Z0 :=
    ((contDiffAt_widthAt hH hz hR).pow 2).inv (pow_ne_zero _ (widthAt_pos hH hz hR).ne')
  have i2 : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => ((K.constants.lengthOffset + K.baseDepth Z.2) ^ 2)⁻¹) Z0 :=
    (((contDiffAt_const (c := K.constants.lengthOffset)).add (contDiffAt_baseDepth_snd hH hz hR)).pow 2).inv
      (pow_ne_zero _ (lengthOffset_add_baseDepth_pos hH hz hR).ne')
  exact (i1.smul (contDiffAt_complexSymmProduct hl hl)).add (i2.smul (contDiffAt_complexSymmProduct hb hb))

theorem contDiffAt_depthCutoff_baseDepth : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.depthCutoff (K.baseDepth Z.2)) Z0 := by
  obtain ⟨h1, h2⟩ := mul_sqrt_depth_pos_and_depth_pos hH.1
  have hA := lengthOffset_add_baseDepth_pos hH hz hR
  have e : (fun Z : TwoParameterSpace => K.depthCutoff (K.baseDepth Z.2)) = fun Z =>
      smoothStep (Real.log ((K.constants.lengthOffset + K.baseDepth Z.2) / (K.kappa * √K.gluing.depth)) + 1) *
        smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth Z.2)) + 1) := rfl
  rw [e]
  have hb := (contDiffAt_const (c := K.constants.lengthOffset)).add (contDiffAt_baseDepth_snd hH hz hR)
  have a1 := ((hb.div_const (K.kappa * √K.gluing.depth)).log (div_pos hA h1).ne').add (contDiffAt_const (c := (1 : ℝ)))
  have a2 := (((contDiffAt_const (c := K.kappa * K.gluing.depth)).div hb hA.ne').log
    (div_pos (mul_pos hH.1.2.1 h2) hA).ne').add (contDiffAt_const (c := (1 : ℝ)))
  have h := (contDiff_smoothStep.contDiffAt.comp Z0 a1).mul (contDiff_smoothStep.contDiffAt.comp Z0 a2)
  exact h

theorem contDiffAt_interpolationWeight : ContDiffAt ℝ ∞ (fun Z : TwoParameterSpace => K.interpolationWeight Z.1.1 Z.2) Z0 := by
  have hk := hH.1.2.1
  have hM := widthAt_pos hH hz hR
  have e : (fun Z : TwoParameterSpace => K.interpolationWeight Z.1.1 Z.2) = fun Z => 1 - smoothStep (Z.1.1 + 1) * (K.depthCutoff (K.baseDepth Z.2) *
      smoothStep (BubblingData.height Z.2 / K.widthAt Z.1.1 Z.2 / K.kappa - 1) *
      smoothStep ((K.widthAt Z.1.1 Z.2 - K.baseDepth Z.2 - BubblingData.height Z.2) / K.widthAt Z.1.1 Z.2 / K.kappa - 1)) := rfl
  rw [e]
  have ha := (contDiff_height.comp contDiff_snd).contDiffAt (x := Z0)
  have hMM := contDiffAt_widthAt hH hz hR
  have s1 := contDiff_smoothStep.contDiffAt.comp Z0 (((ha.div hMM hM.ne').div_const K.kappa).sub
    (contDiffAt_const (c := (1 : ℝ))))
  have s2 := contDiff_smoothStep.contDiffAt.comp Z0 (((((hMM.sub (contDiffAt_baseDepth_snd hH hz hR)).sub ha).div hMM hM.ne').div_const
    K.kappa).sub (contDiffAt_const (c := (1 : ℝ))))
  have s0 := contDiff_smoothStep.contDiffAt.comp Z0 (contDiff_fst_fst.contDiffAt.add (contDiffAt_const (c := (1 : ℝ))))
  have h := (contDiffAt_const (c := (1 : ℝ))).sub (s0.mul (((contDiffAt_depthCutoff_baseDepth hH hz hR).mul s1).mul s2))
  exact h

end

end MonopoleEquations.SmoothParameterDependence
