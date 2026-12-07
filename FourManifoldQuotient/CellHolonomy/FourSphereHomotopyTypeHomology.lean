import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.FiniteCWComplexIntegralHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.FundamentalGroupFirstHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex

noncomputable section

open scoped Manifold
open CategoryTheory CategoryTheory.Limits Set

namespace FourManifoldQuotient

namespace FourSphereHomotopyType

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M] [SimplyConnectedSpace M]

theorem finite_integralHomology (k : ℕ) : Module.Finite ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k) :=
  finite_singularHomology_int (𝓡 4) (M := M) k

theorem subsingleton_integralHomology_of_five_le (k : ℕ) (hk : 5 ≤ k) : Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M k) :=
  subsingleton_singularHomology_int_of_finrank_lt (𝓡 4) (M := M) k (by rw [finrank_euclideanSpace_fin]; omega)

theorem subsingleton_integralHomology_one : Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 1) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hs : Subsingleton (Abelianization (FundamentalGroup M x₀)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim a b]
  have := (ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.fundamentalGroupModCommutatorToFirstHomology_surjective M x₀).subsingleton
  exact (Multiplicative.ofAdd.subsingleton_congr).mpr this

theorem nonempty_integralHomology_zero_iso_int : Nonempty (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 0 ≅ ModuleCat.of ℤ ℤ) :=
  nonempty_singularHomologyZero_iso_int M

end FourSphereHomotopyType

end FourManifoldQuotient
