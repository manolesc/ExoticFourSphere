import MonopoleEquations.WeightedAnalysis.LengthScaleCutoff
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricWeights
open WeightedPuncturedPlane ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane

theorem isWeight_congr {m m' : ℂ → ℝ} (h : IsWeight m) (e : ∀ z, m z = m' z) : IsWeight m' := by
  rwa [← funext e]

theorem isWeightFamily_congr {m m' : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (e : ∀ t z, m t z = m' t z) : IsWeightFamily m' := by
  have : m = m' := funext fun t => funext fun z => e t z
  rwa [← this]

section
variable [Fact WeightClassProperties]
theorem isWeight_mul {m m' : ℂ → ℝ} (h : IsWeight m) (h' : IsWeight m') : IsWeight fun z => m z * m' z := by
  obtain ⟨-, H, -⟩ := (Fact.out : WeightClassProperties); exact H m m' h h'
theorem isWeight_rpow {m : ℂ → ℝ} (a : ℝ) (h : IsWeight m) : IsWeight fun z => m z ^ a := by
  obtain ⟨-, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m a h
theorem isWeight_inv {m : ℂ → ℝ} (h : IsWeight m) : IsWeight fun z => (m z)⁻¹ := by
  obtain ⟨-, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m h
theorem isScaledDerivBounded_of_isWeight_of_le {m : ℂ → ℝ} (p C : ℝ) (h : IsWeight m) (hb : ∀ z ∈ originComplement, m z ≤ C * slowWeight z ^ p) : IsScaledDerivBounded p m := by
  obtain ⟨-, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m p C h hb
theorem isWeight_cosh_re : IsWeight fun z : ℂ => Real.cosh z.re := by
  obtain ⟨-, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H
theorem isWeight_cosh_im : IsWeight fun z : ℂ => Real.cosh z.im := by
  obtain ⟨-, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H
theorem isWeight_doubledLengthScale : IsWeight doubledLengthScale := by
  obtain ⟨-, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H
theorem isWeightFamily_const {m : ℂ → ℝ} (h : IsWeight m) : IsWeightFamily fun _ => m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m h
theorem isWeightFamily_mul {m m' : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (h' : IsWeightFamily m') : IsWeightFamily fun t z => m t z * m' t z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m m' h h'
theorem isWeight_apply_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (t : ℝ) : IsWeight (m t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact H m h t
theorem isWeightFamily_lengthScale_rpow {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : IsWeightFamily fun t z => lengthScale z ^ a t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact (H a ha).1
theorem isWeightFamily_doubledLengthScale_rpow {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : IsWeightFamily fun t z => doubledLengthScale z ^ a t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, H, -⟩ := (Fact.out : WeightClassProperties); exact (H a ha).2

theorem isWeight_coshWeight : IsWeight coshWeight := isWeight_mul isWeight_cosh_re isWeight_cosh_im
theorem isWeight_sqrt_coshWeight : IsWeight fun z => √(coshWeight z) :=
  isWeight_congr (isWeight_rpow (1 / 2) isWeight_coshWeight) fun z => (Real.sqrt_eq_rpow _).symm
theorem isWeight_connectionWeight : IsWeight connectionWeight := isWeight_congr (isWeight_mul (isWeight_inv isWeight_sqrt_coshWeight) (isWeight_rpow (1 / 10) isWeight_doubledLengthScale)) fun _ => rfl
theorem isWeight_modelWeight [Fact ScaleFunctionsProperties] (a : ℝ) : IsWeight (modelWeight a) :=
  isWeight_congr (isWeight_mul (isWeight_rpow (1 / 2) (isWeight_mul isWeight_slowWeight (isWeight_inv isWeight_lengthScale))) (isWeight_rpow a isWeight_doubledLengthScale)) fun z => by
    simp only [modelWeight, div_eq_mul_inv, Real.sqrt_eq_rpow]
end

theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight
  have h1 := Real.one_le_cosh z.re
  have h2 := Real.one_le_cosh z.im
  nlinarith
theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := lt_of_lt_of_le one_pos (one_le_coshWeight z)
theorem coshWeight_neg (z : ℂ) : coshWeight (-z) = coshWeight z := by simp [coshWeight, Real.cosh_neg]

section
variable [Fact ScaleFunctionsProperties]
theorem doubledLengthScale_neg (z : ℂ) : doubledLengthScale (-z) = doubledLengthScale z := by
  unfold doubledLengthScale; rw [show 2 * -z = -(2 * z) by ring, lengthScale_neg]
theorem doubledLengthScale_pos (z : ℂ) : 0 < doubledLengthScale z := lengthScale_pos _
theorem doubledLengthScale_le_one (z : ℂ) : doubledLengthScale z ≤ 1 := lengthScale_le_one _
theorem doubledLengthScale_eq_one_of_le_norm {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : doubledLengthScale z = 1 := by
  unfold doubledLengthScale; apply lengthScale_eq_one_of_one_le_norm; rw [norm_mul]; simp; linarith
theorem doubledLengthScale_eq_two_mul_norm {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ 1 / 4) : doubledLengthScale z = 2 * ‖z‖ := by
  unfold doubledLengthScale
  have hm : (2 : ℂ) * z ∈ originComplement := Set.mem_compl_singleton_iff.2 (mul_ne_zero two_ne_zero hz)
  have hn : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by rw [norm_mul]; simp
  rw [lengthScale_eq_norm_of_norm_le_half hm (by rw [hn]; linarith), hn]
theorem connectionWeight_neg (z : ℂ) : connectionWeight (-z) = connectionWeight z := by unfold connectionWeight; rw [coshWeight_neg, doubledLengthScale_neg]
theorem modelWeight_neg (a : ℝ) (z : ℂ) : modelWeight a (-z) = modelWeight a z := by unfold modelWeight; rw [slowWeight_neg, lengthScale_neg, doubledLengthScale_neg]
theorem connectionWeight_le_one (z : ℂ) : connectionWeight z ≤ 1 := by
  unfold connectionWeight
  have h1 : 1 ≤ √(coshWeight z) := Real.one_le_sqrt.2 (one_le_coshWeight z)
  have h2 : (√(coshWeight z))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : doubledLengthScale z ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one (doubledLengthScale_pos z).le (doubledLengthScale_le_one z) (by norm_num)
  have h4 : 0 ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_nonneg (doubledLengthScale_pos z).le _
  have h5 : 0 ≤ (√(coshWeight z))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  nlinarith
theorem isScaledDerivBounded_zero_connectionWeight [Fact WeightClassProperties] : IsScaledDerivBounded 0 connectionWeight :=
  isScaledDerivBounded_of_isWeight_of_le 0 1 isWeight_connectionWeight fun z _ => by rw [Real.rpow_zero, one_mul]; exact connectionWeight_le_one z
end

end WarpedMetricWeights
end MonopoleEquations
