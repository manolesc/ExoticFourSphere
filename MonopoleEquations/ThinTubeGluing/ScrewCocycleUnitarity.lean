import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.ScrewCocycleAverage
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

theorem norm_mul_sub_mul_self_le [Fact FactorwiseNormalizeIsSmoothRetraction] {p q b : GaugeAmbientAlgebra 2 2} (hq : q ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ‖p * q - b * b‖ ≤ ‖p - b‖ + ‖q - b‖ := by
  have e : p * q - b * b = (p - b) * q + b * (q - b) := by noncomm_ring
  rw [e]; refine (norm_add_le _ _).trans ?_
  rw [(norm_unitary_mul_and_norm_mul_unitary hq _).2, (norm_unitary_mul_and_norm_mul_unitary hb _).1]

theorem norm_average_sub_one_le [Fact FactorwiseNormalizeIsSmoothRetraction] {p q b : GaugeAmbientAlgebra 2 2} (hq : q ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ‖(3 : ℝ)⁻¹ • (1 + p * star b + p * q * (star b * star b)) - 1‖ ≤ (2 * ‖p - b‖ + ‖q - b‖) / 3 := by
  have hbs : b * star b = 1 := Unitary.mul_star_self_of_mem hb
  have e : (3 : ℝ)⁻¹ • (1 + p * star b + p * q * (star b * star b)) - 1 =
      (3 : ℝ)⁻¹ • ((p - b) * star b + (p * q - b * b) * (star b * star b)) := by
    have e1 : (p - b) * star b = p * star b - 1 := by rw [sub_mul, hbs]
    have e2 : (p * q - b * b) * (star b * star b) = p * q * (star b * star b) - 1 := by
      rw [sub_mul]; congr 1
      rw [mul_assoc, ← mul_assoc b (star b), hbs, one_mul, hbs]
    rw [e1, e2]; module
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h1 := norm_add_le ((p - b) * star b) ((p * q - b * b) * (star b * star b))
  rw [(norm_unitary_mul_and_norm_mul_unitary (Unitary.star_mem hb) _).2, (norm_unitary_mul_and_norm_mul_unitary (mul_mem (Unitary.star_mem hb) (Unitary.star_mem hb)) _).2] at h1
  have := norm_mul_sub_mul_self_le (p := p) hq hb
  have h2 : ‖(p - b) * star b + (p * q - b * b) * (star b * star b)‖ ≤ 2 * ‖p - b‖ + ‖q - b‖ := by linarith
  calc (3 : ℝ)⁻¹ * ‖(p - b) * star b + (p * q - b * b) * (star b * star b)‖
      ≤ (3 : ℝ)⁻¹ * (2 * ‖p - b‖ + ‖q - b‖) := by gcongr
    _ = (2 * ‖p - b‖ + ‖q - b‖) / 3 := by ring

section
variable [Fact CoverCoordinateDeckProperties] [Fact FactorwiseNormalizeIsSmoothRetraction]
variable {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2}

theorem apply_mem_unitary_of_isPeriodicNormalForm (hN : IsPeriodicNormalForm L ρ h c G a) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    a x ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [hN.transition_eq_mul_mul_star_screwMotion x hx]
  exact mul_mem (mul_mem (hN.isSmoothUnitaryOn.mem_unitary x hx) hh) (Unitary.star_mem (hN.isSmoothUnitaryOn.mem_unitary _ (deckTransform_mem_tube L 1 0 hx)))

theorem mul_apply_screwMotion_eq_of_isPeriodicNormalForm (hN : IsPeriodicNormalForm L ρ h c G a) {x : RealFourSpace} (hx : x ∈ tube ρ) : a x * G (L.screwMotion x) = G x * h := by
  rw [hN.transition_eq_mul_mul_star_screwMotion x hx, mul_assoc, Unitary.star_mul_self_of_mem (hN.isSmoothUnitaryOn.mem_unitary (L.screwMotion x) (deckTransform_mem_tube L 1 0 hx)), mul_one]

theorem screwCocycle_mem_unitary (hk : IsSmoothUnitaryGauge univ k) (hN : IsPeriodicNormalForm L ρ h c G a) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {x : RealFourSpace}
    (hx : x ∈ tube ρ) : screwCocycle k a x ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  mul_mem (mul_mem (Unitary.star_mem (hk.mem_unitary _ (mem_univ _))) (apply_mem_unitary_of_isPeriodicNormalForm hN hh hx)) (hk.mem_unitary _ (mem_univ _))

theorem norm_screwCocycle_sub (hk : IsSmoothUnitaryGauge univ k) {h' b0 : GaugeAmbientAlgebra 2 2} (hb : ∀ u, star (k u) * h' * k (cubeRootOfUnity * u) = b0) (x : RealFourSpace) :
    ‖screwCocycle k a x - b0‖ = ‖a x - h'‖ := by
  rw [← hb (planeComplexCoord x), screwCocycle, ← sub_mul, ← mul_sub]
  exact norm_unitary_mul_mul_unitary (Unitary.star_mem (hk.mem_unitary _ (mem_univ _))) (hk.mem_unitary _ (mem_univ _)) _

theorem mul_star_mul_telescope {p q r s t u v : GaugeAmbientAlgebra 2 2} (hr : r ∈ unitary (GaugeAmbientAlgebra 2 2)) (ht : t ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    p * q * r * (star r * s * t) * (star t * u * v) = p * (q * s * u) * v := by
  have e1 : p * q * r * (star r * s * t) = p * q * s * t := by
    rw [show p * q * r * (star r * s * t) = p * q * (r * star r) * s * t by noncomm_ring,
      Unitary.mul_star_self_of_mem hr, mul_one]
  rw [e1, show p * q * s * t * (star t * u * v) = p * q * s * (t * star t) * u * v by noncomm_ring,
    Unitary.mul_star_self_of_mem ht, mul_one]; noncomm_ring

theorem screwCocycle_mul_mul_screwMotion_eq_conj (hk : IsSmoothUnitaryGauge univ k) {γ3 : GaugeAmbientAlgebra 2 2}
    (h3 : ∀ x ∈ tube ρ, a x * a (L.screwMotion x) * a (L.screwMotion (L.screwMotion x)) = γ3) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    screwCocycle k a x * screwCocycle k a (L.screwMotion x) * screwCocycle k a (L.screwMotion (L.screwMotion x)) = star (k (planeComplexCoord x)) * γ3 * k (planeComplexCoord x) := by
  simp only [screwCocycle, complexCoord_screwMotion, cubeRootOfUnity_mul_mul_mul]
  rw [mul_star_mul_telescope (hk.mem_unitary _ (mem_univ _)) (hk.mem_unitary _ (mem_univ _)), h3 x hx]
end

end ScrewMotionCocycle
end MonopoleEquations
