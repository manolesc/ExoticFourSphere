import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace BranchedLinearizationKernel

lemma quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ, quaternionMk]

lemma rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = ((1 : ℍ), (1 : ℍ), h) := by
  simp [rotationLift, quaternionExpJ_zero]

lemma rotationLift_zero_one : rotationLift 0 1 = 1 := by
  rw [rotationLift_zero]; rfl

lemma mk_one_one_mem_unitary [Fact FrameChangeActionProperties] {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ((1 : ℍ), (1 : ℍ), h) ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -⟩ := (Fact.out : FrameChangeActionProperties)
  simpa [rotationLift_zero] using hrot 0 h hh

lemma norm_fieldSymmetryAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    ‖fieldSymmetryAction k v‖ = ‖v‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.1 v

lemma norm_equationSymmetryAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (x : EquationSpace) :
    ‖equationSymmetryAction k x‖ = ‖x‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.1 x

lemma rotationLift_one_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) : rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hrot α 1 (one_mem _)

lemma fieldSymmetryAction_rotationLift_neg_self [Fact FrameChangeActionProperties] (α : ℝ) (v : FieldSpace) : fieldSymmetryAction (rotationLift (-α) 1) (fieldSymmetryAction (rotationLift α 1) v) = v := by
  obtain ⟨hc, hX1, -, -, hrot, hadd, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [← (hc _ _ (rotationLift_one_mem_unitary (-α)) (rotationLift_one_mem_unitary α)).1, ← hadd]
  simp [rotationLift_zero_one, hX1]

end BranchedLinearizationKernel
end MonopoleEquations
