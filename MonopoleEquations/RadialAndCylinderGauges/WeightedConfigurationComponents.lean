import MonopoleEquations.RadialAndCylinderGauges.WeightedVariationComponentCriterion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedVariationComponents
open PlanarFieldEquations

section
variable (hM : InterpolatedMetricFamilyProperties) (hS : SeedReferenceProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ)
  {c v : ℂ → FieldSpace} (hcv : ∀ z, c z = v z + referenceConfiguration τ y z) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ ≤ 1 / 2)
include hM hS hτ hcv h0 h1

lemma radialCutoff_eq_one : radialCutoff z = 1 := (hM.2.1 z).2.2.1 h1

lemma potentialRe_eq_add_torusVector : potentialRe (warpedMetric τ) c z = potentialRe (warpedMetric τ) v z + (z.im / ‖z‖ ^ 2) • torusVector y := by
  have hA := ((hS.2.2.2.2.2.1 τ hτ y).2.2 z h0).2.2.1
  rw [radialCutoff_eq_one hM hS hτ y hcv h0 h1, one_mul] at hA
  show Real.exp _ • (c z).fst 0 = Real.exp _ • (v z).fst 0 + _
  rw [hcv z, fst_add, smul_add]
  congr 1

lemma potentialIm_eq_sub_torusVector : potentialIm (warpedMetric τ) c z = potentialIm (warpedMetric τ) v z + (-(z.re / ‖z‖ ^ 2)) • torusVector y := by
  have hA := ((hS.2.2.2.2.2.1 τ hτ y).2.2 z h0).2.2.2.1
  rw [radialCutoff_eq_one hM hS hτ y hcv h0 h1, one_mul] at hA
  show Real.exp _ • (c z).fst 2 = Real.exp _ • (v z).fst 2 + _
  rw [hcv z, fst_add, smul_add]
  congr 1

lemma firstFiberPotential_eq : firstFiberPotential c z = firstFiberPotential v z := by
  have hA := ((hS.2.2.2.2.2.1 τ hτ y).2.2 z h0).2.2.2.2.1
  rw [radialCutoff_eq_one hM hS hτ y hcv h0 h1] at hA
  show (c z).fst 1 = (v z).fst 1
  rw [hcv z, fst_add]
  have : (referenceConfiguration τ y z).fst 1 = 0 := by
    rw [show (referenceConfiguration τ y z).fst 1 = firstFiberPotential (referenceConfiguration τ y) z from rfl, hA]; simp
  rw [this, add_zero]

lemma secondFiberPotential_eq : secondFiberPotential c z = secondFiberPotential v z := by
  have hA := ((hS.2.2.2.2.2.1 τ hτ y).2.2 z h0).2.2.2.2.2.1
  rw [radialCutoff_eq_one hM hS hτ y hcv h0 h1] at hA
  show (c z).fst 3 = (v z).fst 3
  rw [hcv z, fst_add]
  have : (referenceConfiguration τ y z).fst 3 = 0 := by
    rw [show (referenceConfiguration τ y z).fst 3 = secondFiberPotential (referenceConfiguration τ y) z from rfl, hA]; simp
  rw [this, add_zero]

lemma spinorField_eq : spinorField c z = spinorField v z := by
  have hA := ((hS.2.2.2.2.2.1 τ hτ y).2.2 z h0).2.2.2.2.2.2
  rw [radialCutoff_eq_one hM hS hτ y hcv h0 h1] at hA
  show (c z).snd = (v z).snd
  rw [hcv z, snd_add]
  have : (referenceConfiguration τ y z).snd = 0 := by
    rw [show (referenceConfiguration τ y z).snd = spinorField (referenceConfiguration τ y) z from rfl, hA]; simp
  rw [this, add_zero]

lemma radial_potential_combination_eq : z.re • potentialRe (warpedMetric τ) c z + z.im • potentialIm (warpedMetric τ) c z =
    z.re • potentialRe (warpedMetric τ) v z + z.im • potentialIm (warpedMetric τ) v z := by
  rw [potentialRe_eq_add_torusVector hM hS hτ y hcv h0 h1, potentialIm_eq_sub_torusVector hM hS hτ y hcv h0 h1]
  module

lemma angular_potential_combination_add_torusVector_eq : -z.im • potentialRe (warpedMetric τ) c z + z.re • potentialIm (warpedMetric τ) c z + torusVector y =
    -z.im • potentialRe (warpedMetric τ) v z + z.re • potentialIm (warpedMetric τ) v z := by
  rw [potentialRe_eq_add_torusVector hM hS hτ y hcv h0 h1, potentialIm_eq_sub_torusVector hM hS hτ y hcv h0 h1]
  have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hn0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h0)
  have key : -z.im * (z.im / ‖z‖ ^ 2) + z.re * (-(z.re / ‖z‖ ^ 2)) + 1 = 0 := by
    field_simp
    linarith [hn]
  calc _ = -z.im • potentialRe (warpedMetric τ) v z + z.re • potentialIm (warpedMetric τ) v z +
        (-z.im * (z.im / ‖z‖ ^ 2) + z.re * (-(z.re / ‖z‖ ^ 2)) + 1) • torusVector y := by module
    _ = _ := by rw [key, zero_smul, add_zero]
end

end WeightedVariationComponents
end MonopoleEquations
