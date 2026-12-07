import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ChartwiseCellHomotopy
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyIsos
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section

open Set Metric Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

variable {N : Type*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance HomotopyGroup.instSubsingletonHomotopyGroupOfContractibleSpace [Fintype N] [ContractibleSpace Y] (y : Y) :
    Subsingleton (HomotopyGroup N Y y) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  have hbij := HomotopyGroup.bijective_map_of_homotopyEquiv (N := N) e y
  haveI : Subsingleton (HomotopyGroup N Unit (e.toFun y)) := by
    constructor
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound
    have : p = q := GenLoop.ext p q fun _ => Subsingleton.elim _ _
    rw [this]
  exact hbij.1.subsingleton

def _root_.ContinuousMap.HomotopyRel.restrictRelSet {f g : C(X, Y)} {S T : Set X} (H : f.HomotopyRel g S)
    (h : T ⊆ S) : f.HomotopyRel g T where
  toHomotopy := H.toHomotopy
  prop' t x hx := H.prop' t x (h hx)

def GenLoop.codRestrict {x : X} (p : Ω^ N X x) (A : Set X) (hx : x ∈ A) (hp : ∀ y, p y ∈ A) :
    Ω^ N A ⟨x, hx⟩ :=
  ⟨⟨fun y => ⟨p y, hp y⟩, by fun_prop⟩, fun y hy => Subtype.ext (p.2 y hy)⟩

lemma GenLoop.map_codRestrict {x : X} (p : Ω^ N X x) (A : Set X) (hx : x ∈ A) (hp : ∀ y, p y ∈ A) :
    GenLoop.map ⟨Subtype.val, continuous_subtype_val⟩ (GenLoop.codRestrict p A hx hp) = p := by
  ext; rfl

end

section

variable {n : ℕ}

def cubeCoordinateEmbedding (N : Type*) : C(I^N, N → ℝ) := ⟨fun y j => (y j : ℝ), by fun_prop⟩

lemma cubeCoordinateEmbedding_injective (N : Type*) : Function.Injective (cubeCoordinateEmbedding N) := by
  intro y y' h
  funext j
  exact Subtype.ext (congrFun h j)

def awayFromHomeomorphUnitBall (x : unitSphere n) :
    (unitSphere.awayFrom x) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (unitSphere.stereographicHomeomorph x).trans Homeomorph.unitBall

theorem subsingleton_homotopyGroup_unitSphere (i : ℕ) (hin : i + 1 < n) (x : unitSphere n) :
    Subsingleton (π_ (i + 1) (unitSphere n) x) := by
  constructor
  suffices h : ∀ a : π_ (i + 1) (unitSphere n) x, a = ⟦GenLoop.const⟧ from fun a b => (h a).trans (h b).symm
  rintro ⟨p⟩
  obtain ⟨f₁, H, -, q, hq, hmiss⟩ := exists_homotopyRel_forall_apply_ne (cubeCoordinateEmbedding (Fin (i + 1)))
    (cubeCoordinateEmbedding_injective _) (unitSphere.isOpen_awayFrom x) (awayFromHomeomorphUnitBall x) hin
    (p : C(I^(Fin (i + 1)), unitSphere n))
  have hbd : Cube.boundary (Fin (i + 1)) ⊆ {y | (p : C(I^(Fin (i + 1)), unitSphere n)) y ∉ unitSphere.awayFrom x} := by
    intro y hy
    simp only [Set.mem_setOf_eq, unitSphere.mem_awayFrom, not_not]
    exact p.2 y hy
  let p₁ : Ω^ (Fin (i + 1)) (unitSphere n) x := ⟨f₁, fun y hy => by
    have := H.prop' 1 y (hbd hy)
    rw [← p.2 y hy]
    have h1 : f₁ y = H (1, y) := (H.map_one_left y).symm
    rw [h1]; exact this⟩
  have hpp₁ : (⟦p⟧ : π_ (i + 1) (unitSphere n) x) = ⟦p₁⟧ :=
    Quotient.sound ⟨H.restrictRelSet hbd⟩
  change (⟦p⟧ : π_ (i + 1) (unitSphere n) x) = ⟦GenLoop.const⟧
  rw [hpp₁]
  have hval : ∀ y, p₁ y ∈ unitSphere.awayFrom q := fun y => by
    rw [unitSphere.mem_awayFrom]; exact hmiss y
  have hxq : x ∈ unitSphere.awayFrom q := by
    rw [unitSphere.mem_awayFrom]; rintro rfl; exact (unitSphere.mem_awayFrom.mp hq) rfl
  let g := GenLoop.codRestrict p₁ (unitSphere.awayFrom q) hxq hval
  have hg : (⟦g⟧ : HomotopyGroup (Fin (i + 1)) (unitSphere.awayFrom q) _) = ⟦GenLoop.const⟧ :=
    @Subsingleton.elim _ (HomotopyGroup.instSubsingletonHomotopyGroupOfContractibleSpace (N := Fin (i + 1)) _) _ _
  have := congrArg (HomotopyGroup.map ⟨Subtype.val, continuous_subtype_val⟩) hg
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, GenLoop.map_codRestrict, GenLoop.map_const] at this
  exact this

theorem isNConnected_unitSphere (n : ℕ) (hn : 1 ≤ n) : IsNConnected (unitSphere n) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨inferInstance, fun i hi x => ?_⟩
  exact subsingleton_homotopyGroup_unitSphere i (by omega) x

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
