import FourManifoldQuotient.CellHolonomy.FourSphereHomotopyTypeSecondHomology
import FourManifoldQuotient.CellHolonomy.FourSphereHomotopyEquiv

noncomputable section

open scoped Manifold
open CategoryTheory CategoryTheory.Limits Set

namespace FourManifoldQuotient

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

theorem homotopyEquivFourSphereOfAlternatingRankSumTwo [Fact ClosedFourManifoldTopHomology] [Fact ClosedFourManifoldSecondHomologyTorsionFree] : HomotopyEquivFourSphereOfAlternatingRankSumTwo := by
  intro M _ _ _ _ hchi
  obtain ⟨K, _, _, _, _, hMK, -⟩ := exists_homotopyEquiv_finite_cwComplex_of_dim (𝓡 4) (M := M)
  have hD : ClosedFourManifoldTopHomology := Fact.out
  have hT : ClosedFourManifoldSecondHomologyTorsionFree := Fact.out
  refine homotopyEquivFourSphereOfHomology M K hMK inferInstance (fun k h1 h3 => ?_) (hD M).2 (FourSphereHomotopyType.subsingleton_integralHomology_of_five_le M)
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact FourSphereHomotopyType.subsingleton_integralHomology_one M
  · exact FourSphereHomotopyType.subsingleton_integralHomology_two M hD hT hchi
  · exact (hD M).1

instance instFactHomotopyEquivFourSphereOfAlternatingRankSumTwo [Fact ClosedFourManifoldTopHomology] [Fact ClosedFourManifoldSecondHomologyTorsionFree] : Fact HomotopyEquivFourSphereOfAlternatingRankSumTwo :=
  ⟨homotopyEquivFourSphereOfAlternatingRankSumTwo⟩

end FourManifoldQuotient
