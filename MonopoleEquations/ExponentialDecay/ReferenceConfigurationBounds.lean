import MonopoleEquations.ExponentialDecay.ExpBoundedCompExp
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

theorem radialCutoff_eq_one_of_norm_le [h : Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : radialCutoff z = 1 := (h.out.2.1 z).2.2.1 hz

theorem warpedMetric_isSmoothPositiveOn [h : Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane :=
  (h.out.2.2.2.2.2.1 τ hτ).1

theorem contDiffOn_referenceConfiguration [h : Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) :
    ContDiffOn ℝ ∞ (referenceConfiguration τ y) puncturedPlane := (h.out.2.2.2.2.2.1 τ hτ y).1

theorem referenceConfiguration_symmetry_and_components [h : Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) {z : ℂ}
    (hz : z ∈ puncturedPlane) :
    referenceConfiguration τ y z = fieldSymmetryAction negationLift (referenceConfiguration τ y (-z)) ∧
    referenceConfiguration τ ![y 0, y 1, -y 2, -y 3] z = fieldSymmetryAction reflectionLift (referenceConfiguration τ y (negConj z)) ∧
    potentialRe (warpedMetric τ) (referenceConfiguration τ y) z = (radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y ∧
    potentialIm (warpedMetric τ) (referenceConfiguration τ y) z = -(radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector y ∧
    firstFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (referenceConfiguration τ y) z = (1 - radialCutoff z) • basePointSpinor :=
  (h.out.2.2.2.2.2.1 τ hτ y).2.2 z hz

theorem apply_eq_sub_apply_add (c c' : ℂ → FieldSpace) (z : ℂ) : c z = (c - c') z + c' z := by
  rw [Pi.sub_apply, sub_add_cancel]

theorem contDiffOn_of_weightedConfiguration [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (hc : WeightedConfiguration τ y c) : ContDiffOn ℝ ∞ c puncturedPlane :=
  (hc.contDiffOn.add (contDiffOn_referenceConfiguration hτ y)).congr fun z _ => apply_eq_sub_apply_add c (referenceConfiguration τ y) z

theorem smoothAndExpBounded_spinorField_comp_exp [Fact CylinderChartProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hc : WeightedConfiguration τ y c) {U : Set ℂ} :
    SmoothAndExpBounded U (-(coneExponent τ / 2)) 0 (fun w => spinorField c (Complex.exp w)) := by
  have hv : WeightedVariation τ (c - referenceConfiguration τ y) := hc
  have hF1 : ContDiffOn ℝ ∞ (fun z => spinorField (c - referenceConfiguration τ y) z) puncturedPlane := spinorCoord.contDiff.comp_contDiffOn hv.contDiffOn
  have hF2 : ContDiffOn ℝ ∞ (fun z => spinorField (referenceConfiguration τ y) z) puncturedPlane := spinorCoord.contDiff.comp_contDiffOn (contDiffOn_referenceConfiguration hτ y)
  have hT1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (-(coneExponent τ / 2)) j C (fun z => spinorField (c - referenceConfiguration τ y) z) := fun j => by
    obtain ⟨C, hC⟩ := hv.exists_weightedBounds j
    have := hC.spinor_bound_near_origin
    rw [zero_sub] at this
    exact ⟨C, this⟩
  have hT2 := fun j => PuncturedDiscDerivBound.exists_of_eq_zero_near_origin hF2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun z hz hz2 => by
      rw [(referenceConfiguration_symmetry_and_components hτ y (show z ∈ puncturedPlane from hz)).2.2.2.2.2.2, radialCutoff_eq_one_of_norm_le (le_of_lt hz2)]; simp)
    (-(coneExponent τ / 2)) j
  have hsp : ∀ z, spinorField c z = spinorField (c - referenceConfiguration τ y) z + spinorField (referenceConfiguration τ y) z := fun z => by
    simp only [spinorField]; rw [← snd_add, ← apply_eq_sub_apply_add]
  have hcO : ContDiffOn ℝ ∞ (spinorField c) puncturedPlane := (hF1.add hF2).congr fun z _ => hsp z
  exact smoothAndExpBounded_comp_exp_of_scaledDerivBound hcO (scaledDerivBoundNearOrigin_add hF1 hF2 hT1 hT2 hsp)

theorem smoothAndExpBounded_fiberPotentials_comp_exp [Fact CylinderChartProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hc : WeightedConfiguration τ y c) {U : Set ℂ} :
    SmoothAndExpBounded U (-(1 / 10)) 0 (fun w => fiberPotentials c (Complex.exp w)) := by
  have hv : WeightedVariation τ (c - referenceConfiguration τ y) := hc
  have hL := ((potentialCoord 1).prod (potentialCoord 3)).contDiff (n := ∞)
  have hF1 : ContDiffOn ℝ ∞ (fun z => fiberPotentials (c - referenceConfiguration τ y) z) puncturedPlane := hL.comp_contDiffOn hv.contDiffOn
  have hF2 : ContDiffOn ℝ ∞ (fun z => fiberPotentials (referenceConfiguration τ y) z) puncturedPlane := hL.comp_contDiffOn (contDiffOn_referenceConfiguration hτ y)
  have hT1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (-(1 / 10)) j C (fun z => fiberPotentials (c - referenceConfiguration τ y) z) := fun j => by
    obtain ⟨C, hC⟩ := hv.exists_weightedBounds j
    have := hC.fibre_bound_near_origin
    rw [add_zero] at this
    exact ⟨C, this⟩
  have hT2 := fun j => PuncturedDiscDerivBound.exists_of_eq_zero_near_origin hF2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun z hz hz2 => by
      have h := referenceConfiguration_symmetry_and_components hτ y (show z ∈ puncturedPlane from hz)
      simp only [fiberPotentials]
      rw [h.2.2.2.2.1, h.2.2.2.2.2.1, radialCutoff_eq_one_of_norm_le (le_of_lt hz2)]; simp)
    (-(1 / 10)) j
  have hsp : ∀ z, fiberPotentials c z = fiberPotentials (c - referenceConfiguration τ y) z + fiberPotentials (referenceConfiguration τ y) z := fun z => by
    simp only [fiberPotentials, firstFiberPotential, secondFiberPotential, Prod.mk_add_mk]; rw [← fst_add_apply, ← fst_add_apply, ← apply_eq_sub_apply_add]
  have hcO : ContDiffOn ℝ ∞ (fiberPotentials c) puncturedPlane := (hF1.add hF2).congr fun z _ => hsp z
  exact smoothAndExpBounded_comp_exp_of_scaledDerivBound hcO (scaledDerivBoundNearOrigin_add hF1 hF2 hT1 hT2 hsp)
end CylinderExpBoundedPotentials
end MonopoleEquations
