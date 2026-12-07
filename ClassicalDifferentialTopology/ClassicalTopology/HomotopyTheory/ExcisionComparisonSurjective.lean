import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellLocalExcision
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyFiveLemma

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ExcisionComparison

variable {X : Type*} [TopologicalSpace X]

lemma mem_compl_singleton_of_ne {z p : X} (h : z ≠ p) : z ∈ ({p}ᶜ : Set X) := fun h' => h h'

lemma mapsTo_id_compl_singleton_of_not_mem {B : Set X} {p : X} (hpB : p ∉ B) :
    Set.MapsTo (ContinuousMap.id X) B ({p}ᶜ : Set X) :=
  fun z hz (h : z = p) => hpB (h ▸ hz)

def inclusionComplSingleton (K : Set X) {q : X} (hq : q ∉ K) : C(K, ({q}ᶜ : Set X)) :=
  ⟨fun z => ⟨z, fun (h : (z : X) = q) => hq (h ▸ z.2)⟩, by fun_prop⟩

@[simp] lemma coe_inclusionComplSingleton_apply (K : Set X) {q : X} (hq : q ∉ K) (z : K) : (inclusionComplSingleton K hq z : X) = z := rfl

lemma mapsTo_inclusionComplSingleton (K C : Set X) {p q : X} (hq : q ∉ K) (hpC : p ∉ C) :
    Set.MapsTo (inclusionComplSingleton K hq) (Subtype.val ⁻¹' C : Set K) (Subtype.val ⁻¹' ({p}ᶜ : Set X)) :=
  fun z (hz : (z : X) ∈ C) (h : (z : X) = p) => hpC (h ▸ hz)

lemma mapsTo_subtypeVal_of_subset (K C B : Set X) (hCB : C ⊆ B) :
    Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X)) (Subtype.val ⁻¹' C : Set K) B :=
  fun _ hz => hCB hz

lemma mapsTo_subtypeVal_compl_singleton (q p : X) :
    Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(({q}ᶜ : Set X), X))
      (Subtype.val ⁻¹' ({p}ᶜ : Set X)) ({p}ᶜ : Set X) :=
  fun _ hz => hz

variable [T2Space X] {m n i' : ℕ} (T : DisjointOpenCellPair X m n) {K C B : Set X} {x : X}
  (hxC : x ∈ C) (hxK : x ∈ K) (hxB : x ∈ B) (hCB : C ⊆ B)
  (hB₁ : Disjoint T.firstCell B) (hB₂ : T.secondCell ⊆ B) (hK₂ : Disjoint T.secondCell K) (hC₁ : Disjoint T.firstCell C)

def codRestrictComplSingleton {p q : X} (f₂ : RelativeGenLoop i' X ({p}ᶜ : Set X) x) (hq : ∀ y, f₂ y ≠ q) (hxq : x ≠ q) :
    RelativeGenLoop i' ({q}ᶜ : Set X) (Subtype.val ⁻¹' ({p}ᶜ : Set X)) ⟨x, mem_compl_singleton_of_ne hxq⟩ :=
  ⟨⟨fun y => ⟨f₂ y, mem_compl_singleton_of_ne (hq y)⟩,
      (f₂ : C(I^(Fin (i' + 1)), X)).continuous.subtype_mk _⟩,
    fun y hy => RelativeGenLoop.apply_mem_of_eq_zero f₂ hy,
    fun y hy => Subtype.ext (f₂.2.2 y hy)⟩

include hB₁ hB₂ hK₂ hC₁ in
theorem surjective_map_val_of_bijective_map_compl (hi : i' + 1 ≤ m + n)
    (hκ₁ : ∀ (p q : X) (hpC : p ∉ C) (hqK : q ∉ K), p ∈ T.firstCell → q ∈ T.secondCell →
      Function.Bijective (RelativeHomotopyGroup.map (n := i') (hx := hxC)
        (x := (⟨x, hxK⟩ : K)) (inclusionComplSingleton K hqK) (mapsTo_inclusionComplSingleton K C hqK hpC)))
    (hκ₂ : ∀ (p : X) (hpB : p ∉ B), p ∈ T.firstCell →
      Function.Bijective (RelativeHomotopyGroup.map (n := i') (hx := hxB) (x := x)
        (ContinuousMap.id X) (mapsTo_id_compl_singleton_of_not_mem hpB))) :
    Function.Surjective (RelativeHomotopyGroup.map (n := i') (hx := hxC) (x := (⟨x, hxK⟩ : K))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X)) (mapsTo_subtypeVal_of_subset K C B hCB)) := by
  intro b
  obtain ⟨f, rfl⟩ := RelativeHomotopyGroup.mk_surjective b
  have hx₁ : x ∉ T.firstCell := fun h => Set.disjoint_left.mp hB₁ h hxB
  have hx₂ : x ∉ T.secondCell := fun h => Set.disjoint_left.mp hK₂ h hxK
  obtain ⟨p, q, hpB, hp, hq, f₁, f₂, h01, h12, hf₂q, hf₂p⟩ :=
    CellLocalExcision.exists_homotopic_relativeGenLoop_avoiding_points T (piecewiseAffineApproximation X _ _) (piecewiseAffineApproximation X _ _) hi hB₁ hB₂ hx₁ hx₂ f
  have hqK : q ∉ K := fun h => Set.disjoint_left.mp hK₂ hq h
  have hpC : p ∉ C := fun h => Set.disjoint_left.mp hC₁ hp h
  have hxq : x ≠ q := fun h => hx₂ (h ▸ hq)
  let g := codRestrictComplSingleton f₂ hf₂q hxq
  obtain ⟨a, ha⟩ := (hκ₁ p q hpC hqK hp hq).2 (RelativeHomotopyGroup.mk g)
  refine ⟨a, ?_⟩
  apply (hκ₂ p hpB hp).1
  obtain ⟨a₀, rfl⟩ := RelativeHomotopyGroup.mk_surjective a
  rw [RelativeHomotopyGroup.map_mk] at ha
  rw [RelativeHomotopyGroup.map_mk, RelativeHomotopyGroup.map_mk, RelativeHomotopyGroup.map_mk]
  have h1 : RelativeHomotopyGroup.mk (hx := mapsTo_id_compl_singleton_of_not_mem hpB hxB)
      (RelativeGenLoop.map f (ContinuousMap.id X) (mapsTo_id_compl_singleton_of_not_mem hpB)) =
      RelativeHomotopyGroup.mk (GraphPush.toComplLoop f₁ hpB) := by
    have e1 : RelativeHomotopyGroup.mk (hx := mapsTo_id_compl_singleton_of_not_mem hpB hxB)
        (RelativeGenLoop.map f (ContinuousMap.id X) (mapsTo_id_compl_singleton_of_not_mem hpB)) =
        RelativeHomotopyGroup.map (ContinuousMap.id X) (mapsTo_id_compl_singleton_of_not_mem hpB) (RelativeHomotopyGroup.mk f) :=
      (RelativeHomotopyGroup.map_mk (hx := hxB) _ _ _).symm
    rw [e1, RelativeHomotopyGroup.sound h01, RelativeHomotopyGroup.map_mk]
    exact congrArg _ (RelativeGenLoop.ext _ _ fun _ => rfl)
  erw [h1, RelativeHomotopyGroup.sound h12]
  have hxmem : (⟨x, mem_compl_singleton_of_ne hxq⟩ : ({q}ᶜ : Set X)) ∈ Subtype.val ⁻¹' ({p}ᶜ : Set X) :=
    fun h => hpC ((Set.mem_singleton_iff.mp h) ▸ hxC)
  have h2 : RelativeHomotopyGroup.mk (hx := mem_compl_singleton_of_ne (fun h : x = p => hpC (h ▸ hxC))) f₂ =
      RelativeHomotopyGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({q}ᶜ : Set X), X))
        (mapsTo_subtypeVal_compl_singleton q p) (RelativeHomotopyGroup.mk (hx := hxmem) g) := by
    rw [RelativeHomotopyGroup.map_mk]
    exact congrArg _ (RelativeGenLoop.ext _ _ fun _ => rfl)
  erw [h2, ← ha, RelativeHomotopyGroup.map_mk]
  exact congrArg _ (RelativeGenLoop.ext _ _ fun _ => rfl)

end ExcisionComparison

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
