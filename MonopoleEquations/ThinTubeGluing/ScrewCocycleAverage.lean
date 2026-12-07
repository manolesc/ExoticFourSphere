import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.DeckTransformTubeConvergence
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

def screwCocycle (k : ℂ → GaugeAmbientAlgebra 2 2) (a : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := star (k (planeComplexCoord x)) * a x * k (cubeRootOfUnity * planeComplexCoord x)
def cocycleAverage (k : ℂ → GaugeAmbientAlgebra 2 2) (b0 : GaugeAmbientAlgebra 2 2) (L : DeckLattice) (a : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 :=
  (3 : ℝ)⁻¹ • (1 + screwCocycle k a x * star b0 + screwCocycle k a x * screwCocycle k a (L.screwMotion x) * (star b0 * star b0))
def normalizedCocycleAverage (k : ℂ → GaugeAmbientAlgebra 2 2) (b0 : GaugeAmbientAlgebra 2 2) (L : DeckLattice) (a : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 :=
  GaugeAmbientAlgebra.factorwiseNormalize (cocycleAverage k b0 L a x)
def intertwinedGauge (k : ℂ → GaugeAmbientAlgebra 2 2) (b0 : GaugeAmbientAlgebra 2 2) (L : DeckLattice) (a G : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 :=
  star (normalizedCocycleAverage k b0 L a x) * star (k (planeComplexCoord x)) * G x

section
variable [Fact CoverCoordinateDeckProperties] (L : DeckLattice)

theorem complexCoord_deckTransform (a b : ℤ) (x : RealFourSpace) : planeComplexCoord (L.deckTransform a b x) = cubeRootOfUnity ^ a * planeComplexCoord x := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h7 _ _ _).1

theorem complexCoord_screwMotion (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by rw [DeckLattice.screwMotion, complexCoord_deckTransform, zpow_one]
theorem complexCoord_translation (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by rw [DeckLattice.translation, complexCoord_deckTransform, zpow_zero, one_mul]

theorem deckTransform_deckTransform (a b a' b' : ℤ) (x : RealFourSpace) : L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h16 L).2.2.2.1 a b a' b' x

theorem screwMotion_translation_comm (x : RealFourSpace) : L.screwMotion (L.translation x) = L.translation (L.screwMotion x) := by
  simp only [DeckLattice.screwMotion, DeckLattice.translation, deckTransform_deckTransform]; norm_num

theorem deckTransform_mem_tube {ρ : ℝ} (a b : ℤ) {x : RealFourSpace} (hx : x ∈ tube ρ) : L.deckTransform a b x ∈ tube ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  change threeHalvesRadius _ < ρ; rw [((h16 L).2.2.2.2.1 a b x).1]; exact hx

theorem contDiff_deckTransform (a b : ℤ) : ContDiff ℝ ∞ (L.deckTransform a b) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ((h16 L).2.2.2.2.2.1 a b).1

theorem cubeRootOfUnity_mul_mul_mul (u : ℂ) : cubeRootOfUnity * (cubeRootOfUnity * (cubeRootOfUnity * u)) = u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hω, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  calc cubeRootOfUnity * (cubeRootOfUnity * (cubeRootOfUnity * u)) = cubeRootOfUnity ^ 3 * u := by ring
    _ = u := by rw [hω, one_mul]
end

theorem norm_unitary_mul_and_norm_mul_unitary [Fact FactorwiseNormalizeIsSmoothRetraction] {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (y : GaugeAmbientAlgebra 2 2) :
    ‖u * y‖ = ‖y‖ ∧ ‖y * u‖ = ‖y‖ := ((((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 u hu).2.2 y)

theorem norm_unitary_mul_mul_unitary [Fact FactorwiseNormalizeIsSmoothRetraction] {u v : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (hv : v ∈ unitary (GaugeAmbientAlgebra 2 2))
    (y : GaugeAmbientAlgebra 2 2) : ‖u * y * v‖ = ‖y‖ := by
  rw [(norm_unitary_mul_and_norm_mul_unitary hv _).2, (norm_unitary_mul_and_norm_mul_unitary hu _).1]

theorem norm_mul_mul_sub_cube_le [Fact FactorwiseNormalizeIsSmoothRetraction] {p q r b : GaugeAmbientAlgebra 2 2} (hp : p ∈ unitary (GaugeAmbientAlgebra 2 2)) (hq : q ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hr : r ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ‖p * q * r - b * b * b‖ ≤ ‖p - b‖ + ‖q - b‖ + ‖r - b‖ := by
  have e : p * q * r - b * b * b = (p - b) * (q * r) + b * (q - b) * r + b * b * (r - b) := by noncomm_ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [(norm_unitary_mul_and_norm_mul_unitary (mul_mem hq hr) _).2, norm_unitary_mul_mul_unitary hb hr, (norm_unitary_mul_and_norm_mul_unitary (mul_mem hb hb) _).1]

theorem eq_of_groupAction_eq_neg_one_of_norm_sub_lt_two [Fact CoverCoordinateDeckProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] {s s' : GaugeAmbientAlgebra 2 2} (hs : s ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hs' : s' ∈ unitary (GaugeAmbientAlgebra 2 2)) (ha : bifundamentalDoubletFirstRep.groupAction s = -1) (ha' : bifundamentalDoubletFirstRep.groupAction s' = -1) (h : ‖s - s'‖ < 2) :
    s = s' := by
  have V := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hst : bifundamentalDoubletFirstRep.groupAction (star s') = -1 := by
    have h1 : bifundamentalDoubletFirstRep.groupAction s' * bifundamentalDoubletFirstRep.groupAction (star s') = 1 := by
      rw [← V.groupAction_mul, Unitary.mul_star_self_of_mem hs', V.groupAction_one]
    rw [ha'] at h1
    calc bifundamentalDoubletFirstRep.groupAction (star s') = -(-1 * bifundamentalDoubletFirstRep.groupAction (star s')) := by rw [neg_one_mul, neg_neg]
      _ = -1 := by rw [h1]
  have hG : s * star s' ∈ ineffectiveKernel := ⟨mul_mem hs (Unitary.star_mem hs'), by rw [V.groupAction_mul, ha, hst, neg_one_mul, neg_neg]⟩
  have hn : ‖s * star s' - 1‖ < 2 := by
    have : s * star s' - 1 = (s - s') * star s' := by
      rw [sub_mul, Unitary.mul_star_self_of_mem hs']
    rw [this, (norm_unitary_mul_and_norm_mul_unitary (Unitary.star_mem hs') _).2]; exact h
  have e := eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two hG one_mem_ineffectiveKernel hn
  calc s = s * star s' * s' := by rw [mul_assoc, Unitary.star_mul_self_of_mem hs', mul_one]
    _ = s' := by rw [e, one_mul]

theorem groupAction_star_mul_mul_eq_neg_one {g γ : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ha : bifundamentalDoubletFirstRep.groupAction γ = -1) :
    bifundamentalDoubletFirstRep.groupAction (star g * γ * g) = -1 := by
  have V := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  rw [V.groupAction_mul, V.groupAction_mul, ha, mul_neg_one, neg_mul, ← V.groupAction_mul, Unitary.star_mul_self_of_mem hg, V.groupAction_one]

theorem mul_average_eq_average_mul_of_mul_mul_eq_cube {b0 p q r : GaugeAmbientAlgebra 2 2} (hb : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) (h3 : p * q * r = b0 * b0 * b0) :
    p * ((3 : ℝ)⁻¹ • (1 + q * star b0 + q * r * (star b0 * star b0))) =
      (3 : ℝ)⁻¹ • (1 + p * star b0 + p * q * (star b0 * star b0)) * b0 := by
  have hs : star b0 * b0 = 1 := Unitary.star_mul_self_of_mem hb
  have hpqr : p * (q * r * (star b0 * star b0)) = b0 := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h3]
    calc b0 * b0 * b0 * star b0 * star b0 = b0 * b0 * (b0 * star b0) * star b0 := by noncomm_ring
      _ = b0 := by rw [Unitary.mul_star_self_of_mem hb, mul_one, mul_assoc, Unitary.mul_star_self_of_mem hb, mul_one]
  rw [mul_smul_comm, smul_mul_assoc, mul_add, mul_add, hpqr, add_mul, add_mul, one_mul, mul_one]
  congr 1
  have e1 : p * star b0 * b0 = p := by rw [mul_assoc, hs, mul_one]
  have e2 : p * q * (star b0 * star b0) * b0 = p * (q * star b0) := by
    rw [mul_assoc, mul_assoc, mul_assoc, hs, mul_one, ← mul_assoc]
  rw [e1, e2]; abel

end ScrewMotionCocycle
end MonopoleEquations
