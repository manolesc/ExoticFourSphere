import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Topology Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

def HomotopyGroupHomologyIsoOfConnected : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] (m : ℕ), IsNConnected X (m + 1) →
    (∃ x : X, Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos _) :
        π_ (m + 2) X x → singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X) (m + 2))) ∧
    ∀ k, 1 ≤ k → k ≤ m + 1 → IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X) k)

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
