import MonopoleEquations.WeightedAnalysis.RadialFluxDensityReflection
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

structure IsRadialFluxCutoff (φ : ℂ → ℝ) : Prop where
  isWeight : IsWeight φ
  apply_eq_apply_norm : ∀ z, φ z = φ (‖z‖ : ℝ)
  eq_one_and_fderiv_eq_zero_of_le_norm : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = 1 ∧ fderiv ℝ φ z = 0
  radial_fderiv_bounds : ∀ z ∈ originComplement, 0 ≤ fderiv ℝ φ z z ∧ fderiv ℝ φ z z ≤ φ z / 5 ∧ fderiv ℝ φ z (Complex.I * z) = 0 ∧
    fderiv ℝ φ z z = fderiv ℝ φ (‖z‖ : ℝ) (‖z‖ : ℝ)
  le_mul_rpow_doubledLengthScale : ∃ C, ∀ z ∈ originComplement, φ z ≤ C * doubledLengthScale z ^ (1 / 5 : ℝ)

theorem exists_isRadialFluxCutoff [Fact ExistsRadialFluxWeight] : ∃ φ, IsRadialFluxCutoff φ := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := (Fact.out : ExistsRadialFluxWeight)
  exact ⟨φ, ⟨h1, h2, h3, h4, h5⟩⟩

section
variable [Fact ScaledDerivBoundedCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
theorem isScaledDerivBounded_of_eqOn {p : ℝ} {f g : ℂ → A} (h : IsScaledDerivBounded p f) (he : EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g h he
theorem exists_norm_le_mul_slowWeight_rpow {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : ∃ C, ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 p f h).2.1
theorem isScaledDerivBounded_lengthScale_smul_fderiv {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 p f h).2.2.1
theorem isScaledDerivBounded_clm_apply (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f h
theorem isScaledDerivBounded_bilinear_apply (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f)
    (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_of_eqOn_open_cover {f : ℂ → A} {p : ℝ} {O O' : Set ℂ} {g g' : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement)
    (hO : IsOpen O) (hO' : IsOpen O') (hR : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (he : EqOn f g O)
    (he' : EqOn f g' O') (hg : IsScaledDerivBounded p g) (hg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.1 f p O O' g g' hf hO hO' hR he he' hg hg'
end

def fluxWeight (z : ℂ) : ℝ := √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)

theorem doubledLengthScale_pos [Fact WeightProperties] (z : ℂ) : 0 < doubledLengthScale z := by
  obtain ⟨-, -, -, -, -, hlz, -⟩ := (Fact.out : WeightProperties)
  exact (hlz z).2.2.2.1
theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
theorem fluxWeight_pos [Fact WeightProperties] (z : ℂ) : 0 < fluxWeight z :=
  mul_pos (Real.sqrt_pos.2 (by linarith [one_le_coshWeight z])) (Real.rpow_pos_of_pos (doubledLengthScale_pos z) _)
theorem fluxWeight_sq [Fact WeightProperties] (z : ℂ) : fluxWeight z ^ 2 = coshWeight z * doubledLengthScale z ^ (1 / 5 : ℝ) := by
  unfold fluxWeight
  rw [mul_pow, Real.sq_sqrt (by linarith [one_le_coshWeight z]), sq, ← Real.rpow_add (doubledLengthScale_pos z)]
  norm_num

theorem isWeight_fluxWeight_and_inv [Fact WeightProperties] [Fact WeightClassProperties] : IsWeight fluxWeight ∧ IsWeight (fun z => (fluxWeight z)⁻¹) := by
  obtain ⟨hl1, hW1, -⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, hmul, hpow, hinv, -⟩ := (Fact.out : WeightClassProperties)
  have hs : IsWeight (fun z => √(coshWeight z)) := by
    have : (fun z => √(coshWeight z)) = fun z => coshWeight z ^ (1 / 2 : ℝ) := funext fun z => Real.sqrt_eq_rpow _
    rw [this]; exact hpow _ _ hW1
  have h := hmul _ _ hs (hpow _ (1 / 10) hl1)
  exact ⟨h, hinv _ h⟩

theorem contDiffOn_of_isRapidlyDecaying_smul [Fact WeightProperties] [Fact WeightClassProperties] {ζ : ℂ → GaugeAlgebra}
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)) : ContDiffOn ℝ ∞ ζ originComplement := by
  have h := (isWeight_fluxWeight_and_inv.2.contDiffOn).smul (hR 0).contDiffOn
  refine h.congr fun z _ => ?_
  show ζ z = (fluxWeight z)⁻¹ • ((√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)
  rw [smul_smul, show √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ) = fluxWeight z from rfl, inv_mul_cancel₀ (fluxWeight_pos z).ne',
    one_smul]

theorem norm_le_div_norm_of_isRapidlyDecaying_smul [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaleFunctionsProperties] {ζ : ℂ → GaugeAlgebra}
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z)) :
    ∃ C, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ζ z‖ ≤ C / ‖z‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_slowWeight_rpow (hR (-1))
  obtain ⟨-, -, hgeo, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, -, -, -, hlz, -⟩ := (Fact.out : WeightProperties)
  refine ⟨C, fun z hz => ?_⟩
  have hz0 : z ∈ originComplement := by
    simp only [originComplement, mem_compl_iff, mem_singleton_iff]; intro h; rw [h, norm_zero] at hz; linarith
  obtain ⟨-, -, -, -, -, -, hg⟩ := hgeo z
  obtain ⟨-, hr1, -⟩ := hg hz
  have hl : doubledLengthScale z = 1 := (hlz z).2.2.2.2.2.1 (by linarith)
  have hw : 1 ≤ √(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [hl, Real.one_rpow, mul_one]; exact Real.one_le_sqrt.2 (one_le_coshWeight z)
  have h1 := hC z hz0
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  have hr : 0 < slowWeight z := by linarith
  have hrp : slowWeight z ^ (-1 : ℝ) = (slowWeight z)⁻¹ := Real.rpow_neg_one _
  rw [hrp] at h1
  have hn : 0 ≤ ‖ζ z‖ := norm_nonneg _
  have hC0 : 0 ≤ C := by
    by_contra hneg; push_neg at hneg
    have : C * (slowWeight z)⁻¹ < 0 := mul_neg_of_neg_of_pos hneg (inv_pos.2 hr)
    nlinarith
  calc ‖ζ z‖ ≤ (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) * ‖ζ z‖ := le_mul_of_one_le_left hn hw
    _ ≤ C * (slowWeight z)⁻¹ := h1
    _ ≤ C / ‖z‖ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hr1) hC0

theorem scaledJetNormSq_one (f : ℂ → GaugeAlgebra) (z : ℂ) : scaledJetNormSq 1 f z = ‖f z‖ ^ 2 + (lengthScale z * ‖fderiv ℝ f z‖) ^ 2 := by
  simp [scaledJetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]

end RadialFluxEstimates
end MonopoleEquations
