import MonopoleEquations.ThinTubeGluing.SeedOrbitSliceDecomposition
import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitaryDeviationRemoval
open PlanarFieldEquations DeckPeriodicTubeSolutions

def orbitProjectionInFrame (δ₀ : ℝ) (x : RealFourSpace) (v : MatterSpace) : MatterSpace :=
  bifundamentalDoubletFirstRep.positiveAction (spinFrameChange (planeComplexCoord x)) (orbitProjection δ₀ (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v))

theorem snd_snd_mem_unitary_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) hk.1, congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) hk.2⟩

theorem fst_mul_star_and_star_mul_fst_eq_one {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k.1 * star k.1 = 1 ∧ star k.1 * k.1 = 1 := by
  rw [Unitary.mem_iff] at hk
  exact ⟨congrArg (fun t : SpinGaugeMonoid 2 2 => t.1) hk.2, congrArg (fun t : SpinGaugeMonoid 2 2 => t.1) hk.1⟩

theorem positiveAction_eq_quaternionMul_groupAction (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

theorem spinFrameChange_mem_unitary [Fact FrameChangeActionProperties] (u : ℂ) : spinFrameChange u ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 _ _ (Submonoid.one_mem _)

theorem quaternionMul_quaternionMul (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) = bifundamentalDoubletFirstRep.quaternionMul (a * b) v := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl

theorem spinFrameChange_snd_snd (u : ℂ) : (spinFrameChange u).2.2 = 1 := rfl

variable {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2}

theorem orbitProjectionInFrame_positiveAction [Fact FrameChangeActionProperties] (hT : OrbitTubularNeighborhood δ₀ n) (x : RealFourSpace) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (hN : NormalizesImagI (star (spinFrameChange (planeComplexCoord x)).1 * k.1)) {v : MatterSpace} (hv : distSeedOrbit v < δ₀) :
    orbitProjectionInFrame δ₀ x (bifundamentalDoubletFirstRep.positiveAction k v) = bifundamentalDoubletFirstRep.positiveAction k (orbitProjection δ₀ v) := by
  have hs := spinFrameChange_mem_unitary (planeComplexCoord x)
  obtain ⟨s1, s2⟩ := fst_mul_star_and_star_mul_fst_eq_one hs
  have hku := snd_snd_mem_unitary_of_mem_unitary hk
  have hp : ‖star (spinFrameChange (planeComplexCoord x)).1 * k.1‖ = 1 := by
    rw [norm_mul, norm_star, norm_fst_eq_one_of_mem_unitary hs, norm_fst_eq_one_of_mem_unitary hk, one_mul]
  have hv' : distSeedOrbit (bifundamentalDoubletFirstRep.groupAction k.2.2 v) < δ₀ := by rw [distSeedOrbit_groupAction hT hku]; exact hv
  simp only [orbitProjectionInFrame, positiveAction_eq_quaternionMul_groupAction, Prod.snd_star, spinFrameChange_snd_snd, star_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, ContinuousLinearMap.one_apply, Prod.fst_star]
  rw [quaternionMul_quaternionMul, orbitProjection_quaternionMul hT hp hN hv', orbitProjection_groupAction hT hku hv, quaternionMul_quaternionMul, ← mul_assoc, s1, one_mul]

theorem orbitProjectionInFrame_groupAction [Fact FrameChangeActionProperties] (hT : OrbitTubularNeighborhood δ₀ n) (x : RealFourSpace) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {v : MatterSpace}
    (hv : distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v) < δ₀) :
    orbitProjectionInFrame δ₀ x (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (orbitProjectionInFrame δ₀ x v) := by
  simp only [orbitProjectionInFrame, positiveAction_eq_quaternionMul_groupAction, Prod.snd_star, spinFrameChange_snd_snd, star_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, ContinuousLinearMap.one_apply,
    Prod.fst_star] at hv ⊢
  rw [← groupAction_quaternionMul_comm, orbitProjection_groupAction hT hg hv, groupAction_quaternionMul_comm]

end UnitaryDeviationRemoval
end MonopoleEquations
