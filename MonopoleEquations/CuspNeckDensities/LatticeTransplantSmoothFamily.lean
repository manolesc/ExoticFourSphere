import MonopoleEquations.CuspNeckDensities.LatticeTransplantSmoothness
import MonopoleEquations.CuspNeckDensities.SmoothDiffeoFamilyClosure
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LatticeTransplant

theorem latticeTransplantSmoothFamily [Fact TwoArtanhHalfProperties] : LatticeTransplantSmoothFamily := by
  intro E _ _ W l f g hW hl hl4 hD hfix
  have hA : TwoArtanhHalfProperties := Fact.out
  have hG : ∀ p ∈ W, FixesOutsideSmallDisc (f p) ∧ FixesOutsideSmallDisc (g p) := fun p hp =>
    fixesOutsideSmallDisc_of_inverse_of_eq_self (hfix p hp) (hD.left_inv p hp) (hD.right_inv p hp)
  refine ⟨⟨contDiffOn_latticeTransplant hA hW hl hl4 hD.contDiffOn_map (fun p hp => (hG p hp).1),
    contDiffOn_latticeTransplant hA hW hl hl4 hD.contDiffOn_inv (fun p hp => (hG p hp).2),
    fun p hp x => latticeTransplant_latticeTransplant_of_leftInverse hA (hl4 p hp) (hG p hp).1 (hG p hp).2 (hD.left_inv p hp) x,
    fun p hp x => latticeTransplant_latticeTransplant_of_leftInverse hA (hl4 p hp) (hG p hp).2 (hG p hp).1 (hD.right_inv p hp) x⟩,
    fun p hp z => ⟨fun j k => latticeTransplant_add_latticePoint hA (hl4 p hp) _ z j k,
      fun j k h => latticeTransplant_eq_of_norm_sub_latticePoint_lt hA (hl4 p hp) (hG p hp).1 h,
      fun h => latticeTransplant_eq_self_of_le_norm_latticeReduce hA (hl4 p hp) (hG p hp).1 h,
      fun h => norm_latticeReduce_latticeTransplant_lt hA (hl4 p hp) (hG p hp).1 h⟩⟩

instance instFactLatticeTransplantSmoothFamily [Fact TwoArtanhHalfProperties] : Fact LatticeTransplantSmoothFamily := ⟨latticeTransplantSmoothFamily⟩

theorem smoothDiffeoFamilyClosure_satisfied : SmoothDiffeoFamilyClosure := smoothDiffeoFamilyClosure

instance instFactSmoothDiffeoFamilyClosure : Fact SmoothDiffeoFamilyClosure := ⟨smoothDiffeoFamilyClosure_satisfied⟩

theorem smoothDiffeoFamilyOfRealCoord_satisfied : SmoothDiffeoFamilyOfRealCoord := smoothDiffeoFamilyOfRealCoord

instance instFactSmoothDiffeoFamilyOfRealCoord : Fact SmoothDiffeoFamilyOfRealCoord := ⟨smoothDiffeoFamilyOfRealCoord_satisfied⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
