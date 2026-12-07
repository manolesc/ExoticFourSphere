import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

namespace RelativeHomotopyGroup

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {x : X} {hx : x ∈ A} (φ : C(X, Y)) (hφ : Set.MapsTo φ A B)

theorem map_injective_of_homotopyGroup_map {n : ℕ}
    (h1 : Function.Surjective
      (HomotopyGroup.map (N := Fin (n + 2)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ)))
    (h2 : Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) (x := x) φ))
    (h4 : Function.Injective
      (HomotopyGroup.map (N := Fin (n + 1)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ))) :
    Function.Injective (map φ hφ : RelativeHomotopyGroup (n + 1) X A x hx → _) := by
  change Function.Injective (mapHom φ hφ : RelativeHomotopyGroup (n + 1) X A x hx →* _)
  rw [injective_iff_map_eq_one]
  intro b hb
  have h4' := (injective_iff_map_eq_one
    (HomotopyGroup.mapHom (N := Fin (n + 1)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ))).1 h4
  have e1 : (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _) b = 1 := by
    apply h4'
    change HomotopyGroup.map (restrictPair φ hφ) (boundaryMap b) = 1
    rw [← boundaryMap_map φ hφ b, show map φ hφ b = 1 from hb]
    exact map_one (boundaryHom : RelativeHomotopyGroup (n + 1) Y B (φ x) (hφ hx) →* _)
  obtain ⟨c, hc⟩ : b ∈ (absoluteToRelativeHom hx).range := by rw [← ker_boundaryHom_eq_range_absoluteToRelativeHom]; exact e1
  have e3 : absoluteToRelativeHom (hφ hx) (HomotopyGroup.mapHom φ c) = 1 := by
    change absoluteToRelative (hφ hx) (HomotopyGroup.map φ c) = 1
    rw [absoluteToRelative_map φ hφ c, ← hb]; exact congrArg _ hc
  obtain ⟨d', hd'⟩ : HomotopyGroup.mapHom φ c ∈ (inclusionHom (hφ hx)).range := by
    rw [← ker_absoluteToRelativeHom_eq_range_inclusionHom]; exact e3
  obtain ⟨d, rfl⟩ := h1 d'
  have e4 : HomotopyGroup.map φ c = HomotopyGroup.map φ (inclusionMap hx d) := by
    rw [← inclusionMap_map φ hφ d]; exact hd'.symm
  rw [← hc, h2 e4]
  change absoluteToRelative hx (inclusionMap hx d) = 1
  rw [absoluteToRelative_inclusionMap, one_def, mk_const]

theorem map_surjective_of_homotopyGroup_map {n : ℕ}
    (h2 : Function.Surjective (HomotopyGroup.map (N := Fin (n + 2)) (x := x) φ))
    (h4 : Function.Surjective
      (HomotopyGroup.map (N := Fin (n + 1)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ)))
    (h5 : Function.Injective (HomotopyGroup.map (N := Fin (n + 1)) (x := x) φ)) :
    Function.Surjective (map φ hφ : RelativeHomotopyGroup (n + 1) X A x hx → _) := by
  intro b'
  let M : RelativeHomotopyGroup (n + 1) X A x hx →* RelativeHomotopyGroup (n + 1) Y B (φ x) (hφ hx) :=
    mapHom φ hφ
  have h5' := (injective_iff_map_eq_one
    (HomotopyGroup.mapHom (N := Fin (n + 1)) (x := x) φ)).1 h5
  obtain ⟨a, ha⟩ := h4 (boundaryMap b')
  have e1 : (inclusionHom hx : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩ →* _) a = 1 := by
    apply h5'
    change HomotopyGroup.map φ (inclusionMap hx a) = 1
    rw [← inclusionMap_map φ hφ a, ha, inclusionMap_boundaryMap, HomotopyGroup.one_def]
  obtain ⟨b, hb⟩ : a ∈ (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _).range := by
    rw [← ker_inclusionHom_eq_range_boundaryHom]; exact e1
  have e2 : (boundaryHom : RelativeHomotopyGroup (n + 1) Y B (φ x) (hφ hx) →* _) (M b) = boundaryMap b' := by
    change boundaryMap (map φ hφ b) = boundaryMap b'
    rw [boundaryMap_map φ hφ b, show boundaryMap b = a from hb, ha]
  have e3 : (boundaryHom : RelativeHomotopyGroup (n + 1) Y B (φ x) (hφ hx) →* _) (b' * (M b)⁻¹) = 1 := by
    rw [map_mul, map_inv, e2]; exact mul_inv_cancel _
  obtain ⟨c', hc'⟩ : b' * (M b)⁻¹ ∈ (absoluteToRelativeHom (hφ hx)).range := by
    rw [← ker_boundaryHom_eq_range_absoluteToRelativeHom]; exact e3
  obtain ⟨c, rfl⟩ := h2 c'
  refine ⟨absoluteToRelative hx c * b, ?_⟩
  change M (absoluteToRelative hx c * b) = b'
  rw [map_mul, show M (absoluteToRelative hx c) = absoluteToRelative (hφ hx) (HomotopyGroup.map φ c) from
    (absoluteToRelative_map φ hφ c).symm]
  change absoluteToRelativeHom (hφ hx) (HomotopyGroup.map φ c) * M b = b'
  rw [hc', inv_mul_cancel_right]

theorem bijective_map_of_bijective_homotopyGroup_map {n : ℕ}
    (hX₂ : Function.Bijective (HomotopyGroup.map (N := Fin (n + 2)) (x := x) φ))
    (hX₁ : Function.Injective (HomotopyGroup.map (N := Fin (n + 1)) (x := x) φ))
    (hA₂ : Function.Surjective
      (HomotopyGroup.map (N := Fin (n + 2)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ)))
    (hA₁ : Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 1)) (x := (⟨x, hx⟩ : A)) (restrictPair φ hφ))) :
    Function.Bijective (map φ hφ : RelativeHomotopyGroup (n + 1) X A x hx → _) :=
  ⟨map_injective_of_homotopyGroup_map φ hφ hA₂ hX₂.1 hA₁.1, map_surjective_of_homotopyGroup_map φ hφ hX₂.2 hA₁.2 hX₁⟩

theorem bijective_map_of_isWeakHomotopyEquiv {n : ℕ} (hφw : IsWeakHomotopyEquiv φ)
    (hAw : IsWeakHomotopyEquiv (restrictPair φ hφ)) :
    Function.Bijective (map φ hφ : RelativeHomotopyGroup (n + 1) X A x hx → _) :=
  bijective_map_of_bijective_homotopyGroup_map φ hφ (hφw.2 (n + 1) x) (hφw.2 n x).1 (hAw.2 (n + 1) ⟨x, hx⟩).2 (hAw.2 n ⟨x, hx⟩)

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}

lemma heq_map_of_basepoint_eq (φ : C(X, Y)) (hφ : Set.MapsTo φ A B) {x x' : X} (e : x = x')
    {hx : x ∈ A} {hx' : x' ∈ A} {n : ℕ} (a : RelativeHomotopyGroup n X A x hx)
    (a' : RelativeHomotopyGroup n X A x' hx') (h : HEq a a') : HEq (map φ hφ a) (map φ hφ a') := by
  subst e
  have := eq_of_heq h
  subst this
  rfl

lemma type_eq_of_basepoint_eq {x x' : X} (e : x = x') (hx : x ∈ A) (hx' : x' ∈ A) (n : ℕ) :
    RelativeHomotopyGroup n X A x hx = RelativeHomotopyGroup n X A x' hx' := by
  subst e; rfl

lemma bijective_map_of_eq_id (χ : C(X, X)) (e : χ = ContinuousMap.id X) (hχ : Set.MapsTo χ A A)
    {x : X} {hx : x ∈ A} {n : ℕ} :
    Function.Bijective (map χ hχ : RelativeHomotopyGroup n X A x hx → _) := by
  subst e
  exact ⟨fun a b h => by rwa [map_id, map_id] at h, fun b => ⟨b, map_id b⟩⟩

theorem bijective_map_of_leftInverse_of_homotopic_id (φ : C(X, Y)) (hφ : Set.MapsTo φ A B) (ψ : C(Y, X))
    (hψ : Set.MapsTo ψ B A) (hψφ : ∀ x, ψ (φ x) = x) (F : (φ.comp ψ).Homotopy (ContinuousMap.id Y))
    (hF : ∀ s, Set.MapsTo (fun y => F (s, y)) B B) {x : X} (hx : x ∈ A)
    (hFx : ∀ s, F (s, φ x) = φ x) (n : ℕ) :
    Function.Bijective
      (map φ hφ : RelativeHomotopyGroup n X A x hx → RelativeHomotopyGroup n Y B (φ x) (hφ hx)) := by
  have e : ψ.comp φ = ContinuousMap.id X := ContinuousMap.ext hψφ
  constructor
  · intro a a' h
    have h' := congrArg (map ψ hψ) h
    rw [← map_comp, ← map_comp] at h'
    exact (bijective_map_of_eq_id (ψ.comp φ) e (hψ.comp hφ)).1 h'
  · intro b
    have ex : ψ (φ x) = x := hψφ x
    let a₀ : RelativeHomotopyGroup n X A (ψ (φ x)) (hψ (hφ hx)) := map ψ hψ b
    let a : RelativeHomotopyGroup n X A x hx := cast (type_eq_of_basepoint_eq ex _ _ n) a₀
    refine ⟨a, ?_⟩
    have h1 : HEq (map φ hφ a) (map φ hφ a₀) :=
      heq_map_of_basepoint_eq φ hφ ex.symm a a₀ (cast_heq _ _)
    have h2 : map φ hφ a₀ = map (φ.comp ψ) (hφ.comp hψ) b := (map_comp φ hφ ψ hψ b).symm
    have h3 : HEq (map (φ.comp ψ) (hφ.comp hψ) b) (map (ContinuousMap.id Y) (Set.mapsTo_id B) b) :=
      map_heq_map_of_homotopy _ _ F hF (fun s => by rw [hFx s]; exact (congrArg φ ex).symm) b
    have h4 : map (ContinuousMap.id Y) (Set.mapsTo_id B) b = b := map_id b
    exact eq_of_heq ((h1.trans (heq_of_eq h2)).trans (h3.trans (heq_of_eq h4)))

end

end RelativeHomotopyGroup

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
