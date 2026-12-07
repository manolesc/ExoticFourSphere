import FourManifoldQuotient.CellHolonomy.FourSphereHomotopyTypeHomology

noncomputable section

open scoped Manifold
open CategoryTheory CategoryTheory.Limits Set

namespace FourManifoldQuotient

namespace FourSphereHomotopyType

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M] [SimplyConnectedSpace M]

theorem finrank_eq_one_of_iso_int {A : ModuleCat.{0} ℤ} (e : A ≅ ModuleCat.of ℤ ℤ) : Module.finrank ℤ A = 1 := by
  rw [e.toLinearEquiv.finrank_eq]; exact Module.finrank_self ℤ

theorem subsingleton_integralHomology_two (hD : ClosedFourManifoldTopHomology) (hT : ClosedFourManifoldSecondHomologyTorsionFree) (hchi : truncatedAlternatingRankSum M 5 = 2) :
    Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2) := by
  obtain ⟨h3, ⟨e4⟩⟩ := hD M
  obtain ⟨e0⟩ := nonempty_integralHomology_zero_iso_int M
  have := subsingleton_integralHomology_one M
  have := finite_integralHomology M 2
  have r0 := finrank_eq_one_of_iso_int e0
  have r4 := finrank_eq_one_of_iso_int e4
  have r1 : Module.finrank ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 1) = 0 := Module.finrank_zero_of_subsingleton
  have r3 : Module.finrank ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 3) = 0 := Module.finrank_zero_of_subsingleton
  have r2 : Module.finrank ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2) = 0 := by
    simp only [truncatedAlternatingRankSum, Finset.sum_range_succ, Finset.sum_range_zero] at hchi
    rw [r0, r1, r3, r4] at hchi
    norm_num at hchi
    have : (Module.finrank ℤ (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2) : ℤ) = 0 := by linarith
    exact_mod_cast this
  have htors := Module.finrank_eq_zero_iff.mp r2
  refine ⟨fun a b => ?_⟩
  have key : ∀ x : ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2, x = 0 := by
    intro x
    obtain ⟨n, hn, hx⟩ := htors x
    exact hT M n x hn ((int_smul_eq_zsmul _ n x).symm.trans hx)
  rw [key a, key b]

end FourSphereHomotopyType

end FourManifoldQuotient
