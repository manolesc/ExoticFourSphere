import MonopoleEquations.ExponentialDecay.HalfCylinderShiftedPotential
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDecayBounds
open PlanarFieldEquations

section
variable (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace)

theorem exists_bound_derivAlongReal_shiftedPotentialIm (hE : FieldEquationsCoordFormulas) (hCy : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u)
    (pφ pb q : ℝ) (Cφ Cb : ℕ → ℝ) (hφ : ExpBoundedOnLeftHalfPlane pφ 0 Cφ (spinorField u)) (hb : ExpBoundedOnLeftHalfPlane pb 0 Cb (fiberPotentials u))
    (hq1 : q ≤ pφ + pφ) (hq2 : q ≤ pb + pb) :
    ∃ K : ℕ → ℝ, ∀ j, ∀ w ∈ halfPlaneReLtNegOne, iteratedFDerivNorm j (derivAlongReal (shiftedPotentialIm τ y u)) w ≤ K j * Real.exp ((2 * coneExponent τ + q) * w.re) := by
  have hph := contDiffOn_spinorField t₀ t' τ y u hu
  have hbb := contDiffOn_fiberPotentials t₀ t' τ y u hu
  have hφS := iteratedFDerivNorm_le_exp_of_expBoundedOnLeftHalfPlane pφ pφ Cφ (spinorField u) hφ le_rfl
  have hbS := iteratedFDerivNorm_le_exp_of_expBoundedOnLeftHalfPlane pb pb Cb (fiberPotentials u) hb le_rfl
  have hT := iteratedFDerivNorm_bilinear_le (gradingScaledQuadraticMomentMap (doubletCouplings t₀ t')) halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne (spinorField u) (spinorField u) hph hph pφ pφ Cφ Cφ hφS hφS
  have h2 := iteratedFDerivNorm_clm_comp_le (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra) halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne (fiberPotentials u) hbb pb Cb hbS
  have h1 := iteratedFDerivNorm_clm_comp_le (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra) halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne (fiberPotentials u) hbb pb Cb hbS
  have hs2 : ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x)) halfPlaneReLtNegOne :=
    (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra).contDiff.comp_contDiffOn hbb
  have hs1 : ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x)) halfPlaneReLtNegOne :=
    (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra).contDiff.comp_contDiffOn hbb
  have hQ := iteratedFDerivNorm_bilinear_le InfinitesimalGaugeAlgebra.bracket halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne _ _ hs2 hs1 pb pb _ _ h2 h1
  have hTsm : ContDiffOn ℝ ∞ (fun x => gradingScaledQuadraticMomentMap (doubletCouplings t₀ t') (spinorField u x) (spinorField u x)) halfPlaneReLtNegOne :=
    ((gradingScaledQuadraticMomentMap (doubletCouplings t₀ t')).contDiff.comp_contDiffOn hph).clm_apply hph
  have hQsm : ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.bracket (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x))
      (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x))) halfPlaneReLtNegOne :=
    (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hs2).clm_apply hs1
  have hCφ := nonneg_of_expBoundedOnLeftHalfPlane pφ Cφ (spinorField u) hφ
  have hCb := nonneg_of_expBoundedOnLeftHalfPlane pb Cb (fiberPotentials u) hb
  set KT : ℕ → ℝ := fun j => ‖gradingScaledQuadraticMomentMap (doubletCouplings t₀ t')‖ *
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cφ i * Cφ (j - i) with hKT
  set KQ : ℕ → ℝ := fun j => ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ *
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (‖ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra‖ * Cb i) *
      (‖ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra‖ * Cb (j - i)) with hKQ
  have hKT0 : ∀ j, 0 ≤ KT j := fun j => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ _)) (hCφ _))
  have hKQ0 : ∀ j, 0 ≤ KQ j := fun j => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg _) (hCb _))) (mul_nonneg (norm_nonneg _) (hCb _)))
  set P : ℂ → GaugeAlgebra := fun x => gradingScaledQuadraticMomentMap (doubletCouplings t₀ t') (spinorField u x) (spinorField u x) -
    InfinitesimalGaugeAlgebra.bracket (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x)) (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x)) with hPdef
  have hPsm : ContDiffOn ℝ ∞ P halfPlaneReLtNegOne := hTsm.sub hQsm
  have hP : ∀ j, ∀ w ∈ halfPlaneReLtNegOne, iteratedFDerivNorm j P w ≤ (KT j + KQ j) * Real.exp (q * w.re) := by
    intro j w hw
    refine (iteratedFDerivNorm_sub_le halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne _ _ hTsm hQsm j w hw).trans ?_
    rw [add_mul]
    exact add_le_add ((hT j w hw).trans (mul_exp_mul_re_le_of_le _ _ _ (hKT0 j) hq1 w hw))
      ((hQ j w hw).trans (mul_exp_mul_re_le_of_le _ _ _ (hKQ0 j) hq2 w hw))
  have hEsm : ContDiffOn ℝ ∞ (fun z : ℂ => Real.exp (2 * coneExponent τ * z.re)) halfPlaneReLtNegOne :=
    (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).contDiffOn
  have hH := iteratedFDerivNorm_bilinear_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra) halfPlaneReLtNegOne isOpen_halfPlaneReLtNegOne _ P hEsm hPsm
    (2 * coneExponent τ) q (fun j => |2 * coneExponent τ| ^ j) (fun j => KT j + KQ j)
    (fun j w _ => iteratedFDerivNorm_exp_mul_re_le (2 * coneExponent τ) j w) hP
  refine ⟨fun j => ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ *
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |2 * coneExponent τ| ^ i * (KT (j - i) + KQ (j - i)),
    fun j w hw => ?_⟩
  have heq := derivAlongReal_shiftedPotentialIm_eventuallyEq t₀ t' τ y u hE hCy hτ hu w hw
  have := hH j w hw
  simp only [iteratedFDerivNorm] at this ⊢
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact this

end
end HalfCylinderDecayBounds
end MonopoleEquations
