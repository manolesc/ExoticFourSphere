import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyFiveLemma
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.GraphPushHomotopy
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SphereConnectivity

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {X : Type u} [TopologicalSpace X]

namespace RelativeGenLoop

variable {n : ℕ} {A A' : Set X} {x : X}

def ofBottomFaceMem (f : RelativeGenLoop n X A x) (A' : Set X) (hA' : ∀ y, y (Fin.last n) = 0 → f y ∈ A') :
    RelativeGenLoop n X A' x :=
  ⟨f, hA', f.2.2⟩

@[simp] lemma ofBottomFaceMem_apply (f : RelativeGenLoop n X A x) (A' : Set X)
    (hA' : ∀ y, y (Fin.last n) = 0 → f y ∈ A') (y : I^(Fin (n + 1))) : ofBottomFaceMem f A' hA' y = f y :=
  rfl

@[simp] lemma coe_ofBottomFaceMem (f : RelativeGenLoop n X A x) (A' : Set X)
    (hA' : ∀ y, y (Fin.last n) = 0 → f y ∈ A') :
    ((ofBottomFaceMem f A' hA' : RelativeGenLoop n X A' x) : C(I^(Fin (n + 1)), X)) = f :=
  rfl

def mono (h : A ⊆ A') (f : RelativeGenLoop n X A x) : RelativeGenLoop n X A' x :=
  ofBottomFaceMem f A' fun _ hy => h (apply_mem_of_eq_zero f hy)

@[simp] lemma mono_apply (h : A ⊆ A') (f : RelativeGenLoop n X A x) (y : I^(Fin (n + 1))) :
    mono h f y = f y :=
  rfl

@[simp] lemma coe_mono (h : A ⊆ A') (f : RelativeGenLoop n X A x) :
    ((mono h f : RelativeGenLoop n X A' x) : C(I^(Fin (n + 1)), X)) = f :=
  rfl

def codRestrict (f : RelativeGenLoop n X A x) (Z : Set X) (hZ : ∀ y, f y ∈ Z) (hxZ : x ∈ Z)
    (A' : Set X) (hA' : ∀ y, y (Fin.last n) = 0 → f y ∈ A') :
    RelativeGenLoop n (↥Z) (Subtype.val ⁻¹' A') ⟨x, hxZ⟩ :=
  ⟨⟨fun y => ⟨f y, hZ y⟩, (f : C(I^(Fin (n + 1)), X)).continuous.subtype_mk _⟩,
    fun y hy => hA' y hy,
    fun y hy => Subtype.ext (f.2.2 y hy)⟩

@[simp] lemma codRestrict_apply_coe (f : RelativeGenLoop n X A x) (Z : Set X) (hZ : ∀ y, f y ∈ Z)
    (hxZ : x ∈ Z) (A' : Set X) (hA' : ∀ y, y (Fin.last n) = 0 → f y ∈ A') (y : I^(Fin (n + 1))) :
    (codRestrict f Z hZ hxZ A' hA' y : X) = f y :=
  rfl

end RelativeGenLoop

namespace RelativeHomotopyGroup

variable {n : ℕ} {A : Set X} {x : X} {hx : x ∈ A}

theorem bijective_boundaryMap_of_subsingleton [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    [Subsingleton (HomotopyGroup (Fin (n + 2)) X x)] :
    Function.Bijective (boundaryMap : RelativeHomotopyGroup (n + 1) X A x hx → HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩) := by
  constructor
  · change Function.Injective (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _)
    rw [injective_iff_map_eq_one]
    intro b hb
    have hb' : b ∈ (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _).ker := hb
    rw [ker_boundaryHom_eq_range_absoluteToRelativeHom] at hb'
    obtain ⟨a, rfl⟩ := hb'
    rw [Subsingleton.elim a 1, map_one]
  · intro c
    exact (inclusionMap_eq_const_iff_exists_boundaryMap_eq c).1 (Subsingleton.elim _ _)

theorem bijective_absoluteToRelative_of_subsingleton [Subsingleton (HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩)]
    [Subsingleton (HomotopyGroup (Fin (n + 2)) A ⟨x, hx⟩)] :
    Function.Bijective (absoluteToRelative hx : HomotopyGroup (Fin (n + 2)) X x → RelativeHomotopyGroup (n + 1) X A x hx) := by
  constructor
  · change Function.Injective (absoluteToRelativeHom hx : HomotopyGroup (Fin (n + 2)) X x →* RelativeHomotopyGroup (n + 1) X A x hx)
    rw [injective_iff_map_eq_one]
    intro a ha
    have ha' : a ∈ (absoluteToRelativeHom hx : HomotopyGroup (Fin (n + 2)) X x →* RelativeHomotopyGroup (n + 1) X A x hx).ker := ha
    rw [ker_absoluteToRelativeHom_eq_range_inclusionHom] at ha'
    obtain ⟨c, rfl⟩ := ha'
    rw [Subsingleton.elim c 1, map_one]
  · intro b
    exact (boundaryMap_eq_const_iff_exists_absoluteToRelative_eq b).1 (Subsingleton.elim _ _)

theorem bijective_boundaryMap_of_contractibleSpace [ContractibleSpace X] :
    Function.Bijective (boundaryMap : RelativeHomotopyGroup (n + 1) X A x hx → HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩) :=
  bijective_boundaryMap_of_subsingleton

theorem bijective_absoluteToRelative_of_contractibleSpace [ContractibleSpace A] :
    Function.Bijective (absoluteToRelative hx : HomotopyGroup (Fin (n + 2)) X x → RelativeHomotopyGroup (n + 1) X A x hx) :=
  bijective_absoluteToRelative_of_subsingleton

end RelativeHomotopyGroup

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
