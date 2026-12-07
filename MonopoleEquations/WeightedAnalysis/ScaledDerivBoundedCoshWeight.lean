import MonopoleEquations.WeightedAnalysis.CouplingWeightedInnerProduct
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

section
variable [Fact ScaledDerivBoundedCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
theorem isScaledDerivBounded_congr {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g hf h
theorem isScaledDerivBounded_mono {p q : ℝ} {f : ℂ → A} (h : p ≤ q) (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded q f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.1 p q f h hf
theorem isScaledDerivBounded_bilinear_comp (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_clm_comp (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f hf
end

theorem isScaledDerivBounded_mul [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {f g : ℂ → ℝ} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => f z * g z) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_bilinear_comp (ContinuousLinearMap.mul ℝ ℝ) hf hg) fun z _ => by simp

theorem isScaledDerivBounded_smul [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p q : ℝ} {f : ℂ → ℝ}
    {g : ℂ → A} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) (fun z => f z • g z) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) hf hg) fun z _ => by simp

theorem isScaledDerivBounded_couplingWeightedInner [Fact ScaledDerivBoundedCalculus] (t : GaugeFactor 2 2 → ℝ) {p : ℝ} {f g : ℂ → GaugeAlgebra} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded 0 g) :
    IsScaledDerivBounded p (fun z => couplingWeightedInner t (f z) (g z)) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_mono (by simp) (isScaledDerivBounded_bilinear_comp (invCouplingInnerCLM t) hf hg)) fun z _ => couplingWeightedInnerLinear_apply t _ _

theorem isWeight_mul [Fact WeightClassProperties] {m m' : ℂ → ℝ} (h : IsWeight m) (h' : IsWeight m') : IsWeight (fun z => m z * m' z) :=
  (Fact.out : WeightClassProperties).2.1 m m' h h'

theorem isScaledDerivBounded_zero_of_isWeight_of_le_one [Fact WeightClassProperties] {m : ℂ → ℝ} (h : IsWeight m) (hb : ∀ z ∈ originComplement, m z ≤ 1) : IsScaledDerivBounded 0 m :=
  (Fact.out : WeightClassProperties).2.2.2.2.1 m 0 1 h fun z hz => by simpa using hb z hz

theorem isWeight_inv_sqrt_coshWeight [Fact WeightClassProperties] [Fact WeightProperties] : IsWeight (fun z => (√(coshWeight z))⁻¹) := by
  have h1 := (Fact.out : WeightClassProperties).2.2.1 coshWeight (1 / 2) (Fact.out : WeightProperties).2.1
  have h2 := (Fact.out : WeightClassProperties).2.2.2.1 _ h1
  convert h2 using 2 with z
  rw [Real.sqrt_eq_rpow]

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem isScaledDerivBounded_cutoff_mul_sqrt_coshWeight [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => diskCutoff z * √(coshWeight z)) := by
  have hg := (Fact.out : ScaleFunctionsProperties)
  refine isScaledDerivBounded_of_hasCompactSupport ?_ ?_
  · have hW : ContDiff ℝ ∞ coshWeight :=
      (Real.contDiff_cosh.comp Complex.reCLM.contDiff).mul (Real.contDiff_cosh.comp Complex.imCLM.contDiff)
    exact hg.1.mul (hW.sqrt fun z => (coshWeight_pos z).ne')
  · refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => ?_
    have : 1 ≤ ‖z‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le
    simp [(hg.2.1 z).2.2.2 this]

end GaugeActionFreeness
end MonopoleEquations
