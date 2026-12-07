import MonopoleEquations.ExponentialDecay.GaugePatchingCompactness
import MonopoleEquations.ExponentialDecay.GaugePatchingInteriorGauge
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

def exteriorAnnulus (R : ℝ) : Set ℂ := openExterior R ∩ ball 0 (R + 2)
def overlapAnnulus (R : ℝ) : Set ℂ := {z | R + 1 / 2 < ‖z‖} ∩ ball 0 (R + 3 / 2)
def interpolatedTransition (R : ℝ) (H0 : ℂ → GaugeAmbientAlgebra 2 2) (p : ℂ × GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 :=
  1 + radialCutoff (R + 5 / 8) (R + 1) p.1 • (p.2 * star (H0 p.1) - 1)
def normalizedInterpolatedGauge (R : ℝ) (kN H0 : ℂ → GaugeAmbientAlgebra 2 2) (p : ℂ × GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := GaugeAmbientAlgebra.factorwiseNormalize (interpolatedTransition R H0 p) * kN p.1
def interpolatedGaugeOnExterior (R : ℝ) (kN H0 h : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 :=
  if ‖z‖ ≤ R + 1 / 2 then kN z else normalizedInterpolatedGauge R kN H0 (z, h z)
def interpolationDomain (R : ℝ) (H0 : ℂ → GaugeAmbientAlgebra 2 2) : Set (ℂ × GaugeAmbientAlgebra 2 2) := {p | p.1 ∈ exteriorAnnulus R} ∩ interpolatedTransition R H0 ⁻¹' GaugeAmbientAlgebra.unitaryThickening 2 2 1

theorem isOpen_exteriorAnnulus (R : ℝ) : IsOpen (exteriorAnnulus R) := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
theorem isOpen_overlapAnnulus (R : ℝ) : IsOpen (overlapAnnulus R) := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball

theorem mem_inter_of_mem_overlapAnnulus {R : ℝ} {z : ℂ} (hz : z ∈ overlapAnnulus R) : z ∈ exteriorAnnulus R ∧ z ∈ closedAnnulus R := by
  have h1 : R + 1 / 2 < ‖z‖ := hz.1
  have h2 : ‖z‖ < R + 3 / 2 := by simpa using hz.2
  refine ⟨⟨show R < ‖z‖ by linarith, by simp; linarith⟩, show R + 1 / 2 ≤ ‖z‖ by linarith,
    show ‖z‖ ≤ R + 3 / 2 by linarith⟩

theorem exteriorAnnulus_subset_puncturedPlane_inter_ball {R : ℝ} (hR : 0 ≤ R) : exteriorAnnulus R ⊆ puncturedPlane ∩ ball 0 (R + 2) := fun z hz =>
  ⟨mem_puncturedPlane_iff.2 (by rintro rfl; have := hz.1.out; simp at this; linarith), hz.2⟩

theorem neg_mem_exteriorAnnulus {R : ℝ} {z : ℂ} (hz : z ∈ exteriorAnnulus R) : -z ∈ exteriorAnnulus R := by
  simpa [exteriorAnnulus, openExterior] using hz

theorem one_add_smul_sub_one_intertwines_imaginaryUnitGauge (β : ℝ) (x x' : GaugeAmbientAlgebra 2 2) (h : x * imaginaryUnitGauge = imaginaryUnitGauge * x') :
    (1 + β • (x - 1)) * imaginaryUnitGauge = imaginaryUnitGauge * (1 + β • (x' - 1)) := by
  rw [add_mul, one_mul, smul_mul_assoc, sub_mul, one_mul, h, mul_add, mul_one, mul_smul_comm, mul_sub,
    mul_one]

section
variable [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem factorwiseNormalize_one : GaugeAmbientAlgebra.factorwiseNormalize (1 : GaugeAmbientAlgebra 2 2) = 1 :=
  (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 1 (one_mem _)).2.1

theorem norm_interpolatedTransition_sub_one_le (R : ℝ) (H0 : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} {a : GaugeAmbientAlgebra 2 2} (hu : H0 z ∈ unitary (GaugeAmbientAlgebra 2 2))
    (ha : ‖a - H0 z‖ ≤ 1 / 4) : ‖interpolatedTransition R H0 (z, a) - 1‖ ≤ 1 / 4 := by
  have hN := (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 (star (H0 z)) (Unitary.star_mem hu)).2.2
  have e : a * star (H0 z) - 1 = (a - H0 z) * star (H0 z) := by
    rw [sub_mul, Unitary.mul_star_self_of_mem hu]
  simp only [interpolatedTransition, add_sub_cancel_left, e, norm_smul, (hN _).2, Real.norm_eq_abs,
    abs_of_nonneg (radialCutoff_nonneg _ _ _)]
  calc radialCutoff (R + 5 / 8) (R + 1) z * ‖a - H0 z‖ ≤ 1 * (1 / 4) :=
        mul_le_mul (radialCutoff_le_one _ _ _) ha (norm_nonneg _) zero_le_one
    _ = 1 / 4 := by norm_num

theorem interpolatedTransition_mem_unitaryThickening (R : ℝ) (H0 : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} {a : GaugeAmbientAlgebra 2 2} (hu : H0 z ∈ unitary (GaugeAmbientAlgebra 2 2))
    (ha : ‖a - H0 z‖ ≤ 1 / 4) : interpolatedTransition R H0 (z, a) ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 :=
  ⟨1, one_mem _, by linarith [norm_interpolatedTransition_sub_one_le R H0 hu ha]⟩

theorem normalizedInterpolatedGauge_eq_of_norm_le {R : ℝ} (hR : 0 ≤ R) (kN H0 : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (a : GaugeAmbientAlgebra 2 2) (hz : ‖z‖ ≤ R + 5 / 8) :
    normalizedInterpolatedGauge R kN H0 (z, a) = kN z := by
  have hb : radialCutoff (R + 5 / 8) (R + 1) z = 0 := radialCutoff_eq_zero (by linarith) (by linarith) hz
  simp only [normalizedInterpolatedGauge, interpolatedTransition, hb, zero_smul, add_zero, factorwiseNormalize_one, one_mul]

theorem interpolatedTransition_eq_of_le_norm {R : ℝ} (hR : 0 ≤ R) (H0 : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (a : GaugeAmbientAlgebra 2 2) (hz : R + 1 ≤ ‖z‖) :
    interpolatedTransition R H0 (z, a) = a * star (H0 z) := by
  have hb : radialCutoff (R + 5 / 8) (R + 1) z = 1 := radialCutoff_eq_one (by linarith) (by linarith) hz
  simp only [interpolatedTransition, hb, one_smul, add_sub_cancel]

end

end AnnulusGaugePatching
end MonopoleEquations
