import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularExtension
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SubspaceCollapse
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CWAdjunctionSpace
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology Topology.Homotopy
open Set Metric Topology

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex ContinuousMap

def IsCellularOnSubcomplex {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L]
    [T2Space K] [T2Space L] [CWComplex (univ : Set K)] [CWComplex (univ : Set L)]
    (S : Subcomplex (univ : Set L))
    (f : C(↥(S : Set L), K)) : Prop :=
  ∀ (m : ℕ) (s : ↥(S : Set L)), (s : L) ∈ (skeletonLT (univ : Set L) (m : ℕ∞) : Set L) →
    f s ∈ (skeletonLT (univ : Set K) (m : ℕ∞) : Set K)

structure AdjunctionSpaceCWStructure {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L]
    [T2Space K] [T2Space L] [CWComplex (univ : Set K)] [CWComplex (univ : Set L)]
    (S : Subcomplex (univ : Set L)) (f : C(↥(S : Set L), K)) where
  cwComplex : CWComplex (univ : Set (AdjunctionSpace (S : Set L) f))
  finite : letI := cwComplex; RelCWComplex.Finite (univ : Set (AdjunctionSpace (S : Set L) f))
  t2Space : T2Space (AdjunctionSpace (S : Set L) f)
  cellEquiv (m : ℕ) : (letI := cwComplex; cell (univ : Set (AdjunctionSpace (S : Set L) f)) m) ≃
    (cell (univ : Set K) m ⊕ {c : cell (univ : Set L) m // c ∉ S.I m})
  openCell_inl (m : ℕ) (c : cell (univ : Set K) m) :
    (letI := cwComplex; openCell (C := (univ : Set (AdjunctionSpace (S : Set L) f))) m
      ((cellEquiv m).symm (Sum.inl c))) = AdjunctionSpace.inl (S : Set L) f '' openCell m c
  openCell_inr (m : ℕ) (c : {c : cell (univ : Set L) m // c ∉ S.I m}) :
    (letI := cwComplex; openCell (C := (univ : Set (AdjunctionSpace (S : Set L) f))) m
      ((cellEquiv m).symm (Sum.inr c))) = AdjunctionSpace.inr (S : Set L) f '' openCell m c.1

namespace Cube

variable {k : ℕ}

lemma snd_mem_skeletonLT {m n : ℕ} {z : I × (Fin m → I)}
    (hz : z ∈ (skeletonLT (univ : Set (I × (Fin m → I))) (n : ℕ∞) : Set _)) :
    z.2 ∈ (skeletonLT (univ : Set (Fin m → I)) (n : ℕ∞) : Set _) := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hz ⊢
  simp only [mem_iUnion, exists_prop] at hz ⊢
  obtain ⟨l, hl, c, hc⟩ := hz
  rw [openCell_univ_prod] at hc
  refine ⟨c.1.2.1, ?_, c.1.2.2, hc.2⟩
  have hle : c.1.2.1 ≤ l := by have := c.2; omega
  have : (c.1.2.1 : ℕ∞) ≤ l := by exact_mod_cast hle
  exact lt_of_le_of_lt this hl

lemma exists_openCell_eq_of_not_mem_cylinderBase {m : ℕ} (c : cell (univ : Set (I × (Fin (k + 1) → I))) m)
    (hc : c ∉ (cylinderBaseSubcomplex (k + 1)).I m) :
    ∃ κ : UnitIntervalCell, κ ≠ UnitIntervalCell.zero ∧
      openCell m c = κ.toSet ×ˢ box (fun _ : Fin (k + 1) => UnitIntervalCell.openInterval) ∧
      m = (if κ = UnitIntervalCell.openInterval then 1 else 0) + (k + 1) := by
  change ¬ openCell m c ⊆ cylinderBase (k + 1) at hc
  rw [openCell_univ_prod] at hc ⊢
  obtain ⟨κ, hκ⟩ := UnitIntervalCell.exists_openCell_unitInterval_eq_toSet _ c.1.1.2
  obtain ⟨τ, hτ, hdim⟩ := exists_openCell_cube_eq_box_and_dim_eq (k + 1) _ c.1.2.2
  have ha := UnitIntervalCell.openCell_dim_eq_of_eq_toSet _ c.1.1.2 κ hκ
  rw [hκ, hτ] at hc ⊢
  have hκ0 : κ ≠ UnitIntervalCell.zero := by
    rintro rfl; exact hc fun z ⟨hz, _⟩ => Or.inl hz
  have hτo : ∀ i, τ i = UnitIntervalCell.openInterval := by
    intro i
    by_contra hne
    have hend : (τ i).IsEndpoint := by cases h : τ i <;> simp_all [UnitIntervalCell.IsEndpoint]
    exact hc fun z ⟨_, hz⟩ => Or.inr ⟨i, UnitIntervalCell.eq_zero_or_eq_one_of_isEndpoint hend (hz i)⟩
  have hτ' : τ = fun _ => UnitIntervalCell.openInterval := funext hτo
  refine ⟨κ, hκ0, by rw [hτ'], ?_⟩
  have hb : boxDim τ = k + 1 := by
    rw [boxDim]; simp [hτo]
  rw [← c.2, ha, hdim, hb]

lemma dim_eq_of_not_mem_cylinderBase {m : ℕ} (c : cell (univ : Set (I × (Fin (k + 1) → I))) m)
    (hc : c ∉ (cylinderBaseSubcomplex (k + 1)).I m) : m = k + 1 ∨ m = k + 2 := by
  obtain ⟨κ, -, -, hm⟩ := exists_openCell_eq_of_not_mem_cylinderBase c hc
  by_cases h : κ = UnitIntervalCell.openInterval <;> simp [h] at hm <;> omega

lemma isEmpty_not_mem_cylinderBase_of_le {m : ℕ} (hm : m ≤ k) :
    IsEmpty {c : cell (univ : Set (I × (Fin (k + 1) → I))) m // c ∉ (cylinderBaseSubcomplex (k + 1)).I m} :=
  ⟨fun c => by rcases dim_eq_of_not_mem_cylinderBase c.1 c.2 with h | h <;> omega⟩

lemma openCell_eq_topFace_of_not_mem_cylinderBase (c : cell (univ : Set (I × (Fin (k + 1) → I))) (k + 1))
    (hc : c ∉ (cylinderBaseSubcomplex (k + 1)).I (k + 1)) :
    openCell (k + 1) c = UnitIntervalCell.one.toSet ×ˢ box (fun _ : Fin (k + 1) => UnitIntervalCell.openInterval) := by
  obtain ⟨κ, hκ0, h, hm⟩ := exists_openCell_eq_of_not_mem_cylinderBase c hc
  have : κ = UnitIntervalCell.one := by
    cases κ
    · exact (hκ0 rfl).elim
    · rfl
    · simp at hm
  rwa [this] at h

lemma openCell_eq_interior_of_not_mem_cylinderBase (c : cell (univ : Set (I × (Fin (k + 1) → I))) (k + 2))
    (hc : c ∉ (cylinderBaseSubcomplex (k + 1)).I (k + 2)) :
    openCell (k + 2) c = UnitIntervalCell.openInterval.toSet ×ˢ box (fun _ : Fin (k + 1) => UnitIntervalCell.openInterval) := by
  obtain ⟨κ, hκ0, h, hm⟩ := exists_openCell_eq_of_not_mem_cylinderBase c hc
  have : κ = UnitIntervalCell.openInterval := by
    cases κ
    · exact (hκ0 rfl).elim
    · simp at hm
    · rfl
  rwa [this] at h

lemma disjoint_box_openInterval_boundary (n : ℕ) :
    Disjoint (box (fun _ : Fin n => UnitIntervalCell.openInterval)) (Cube.boundary (Fin n)) := by
  rcases box_subset_boundary_or_disjoint (fun _ : Fin n => UnitIntervalCell.openInterval) with h | h
  · exfalso
    have := h (point_mem_box _)
    obtain ⟨i, hi⟩ := this
    rcases hi with hi | hi <;> simp [UnitIntervalCell.point] at hi <;>
      exact absurd (congrArg Subtype.val hi) (by norm_num)
  · exact h

end Cube

section

variable {α : Type*} [Finite α]

lemma Nat.card_subtype_ne_add_one (a : α) : Nat.card {x // x ≠ a} + 1 = Nat.card α := by
  classical
  haveI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun x => x ≠ a) = Finset.univ.erase a := by ext x; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  omega

lemma Nat.card_subtype_ne_and_ne_add_two {a b : α} (hab : a ≠ b) :
    Nat.card {x // x ≠ a ∧ x ≠ b} + 2 = Nat.card α := by
  classical
  haveI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun x => x ≠ a ∧ x ≠ b) = (Finset.univ.erase a).erase b := by
    ext x; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]
  have : 2 ≤ Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.one_lt_card.2 ⟨a, Finset.mem_univ a, b, Finset.mem_univ b, hab⟩
  omega

end

section

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {k : ℕ} {x₀ : X}

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
lemma openCell_subset_union_iff {m : ℕ} (c : cell (univ : Set X) m) {m₁ m₂ : ℕ}
    (c₁ : cell (univ : Set X) m₁) (c₂ : cell (univ : Set X) m₂) :
    openCell m c ⊆ openCell m₁ c₁ ∪ openCell m₂ c₂ ↔
      (⟨m, c⟩ : Σ m, cell (univ : Set X) m) = ⟨m₁, c₁⟩ ∨ (⟨m, c⟩ : Σ m, cell (univ : Set X) m) = ⟨m₂, c₂⟩ := by
  constructor
  · intro h
    have hx := h (map_zero_mem_openCell m c)
    rcases hx with hx | hx
    · exact Or.inl (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨_, map_zero_mem_openCell m c, hx⟩))
    · exact Or.inr (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨_, map_zero_mem_openCell m c, hx⟩))
  · rintro (h | h)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      rw [heq_eq_eq] at h; subst h; exact subset_union_left
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      rw [heq_eq_eq] at h; subst h; exact subset_union_right

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
lemma disjoint_openCell_union_of_ne {m : ℕ} (c : cell (univ : Set X) m) {m₁ m₂ : ℕ}
    (c₁ : cell (univ : Set X) m₁) (c₂ : cell (univ : Set X) m₂)
    (h₁ : (⟨m, c⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨m₁, c₁⟩)
    (h₂ : (⟨m, c⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨m₂, c₂⟩) :
    Disjoint (openCell m c) (openCell m₁ c₁ ∪ openCell m₂ c₂) :=
  Disjoint.union_right (disjoint_openCell_of_ne h₁) (disjoint_openCell_of_ne h₂)

theorem exists_homotopyEquiv_one_fewer_cell (c₀ : cell (univ : Set X) 0) (hc₀ : openCell 0 c₀ = {x₀})
    (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) (hx₀e : x₀ ∉ openCell k e)
    (hπ : ∀ p : Ω^ (Fin k) X x₀, GenLoop.Homotopic p GenLoop.const)
    (attach₁ : ∀ (f : C(↥((Cube.cylinderBaseSubcomplex (k + 1) : Subcomplex (univ : Set (I × (Fin (k + 1) → I)))) :
        Set (I × (Fin (k + 1) → I))), X)),
      IsCellularOnSubcomplex (Cube.cylinderBaseSubcomplex (k + 1)) f → AdjunctionSpaceCWStructure (Cube.cylinderBaseSubcomplex (k + 1)) f)
    (attach₂ : ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      [RelCWComplex.Finite (univ : Set Y)] (A : Subcomplex (univ : Set Y)),
      AdjunctionSpaceCWStructure A (ContinuousMap.const (↥(A : Set Y)) ())) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CWComplex (univ : Set Z))
      (_ : RelCWComplex.Finite (univ : Set Z)),
      Nonempty (X ≃ₕ Z) ∧
      (∀ m, 1 ≤ m → m < k → IsEmpty (cell (univ : Set X) m) → IsEmpty (cell (univ : Set Z) m)) ∧
      (0 < k → (∀ c : cell (univ : Set X) 0, c = c₀) → Nonempty (Unique (cell (univ : Set Z) 0))) ∧
      (0 < k → Nat.card (cell (univ : Set Z) k) + 1 = Nat.card (cell (univ : Set X) k)) ∧
      (k = 0 → Nat.card (cell (univ : Set Z) 0) + 1 = Nat.card (cell (univ : Set X) 0)) := by
  classical
  have hx₀1 : x₀ ∈ (skeletonLT (univ : Set X) ((1 : ℕ) : ℕ∞) : Set X) := by
    have : x₀ ∈ openCell 0 c₀ := hc₀ ▸ mem_singleton x₀
    exact_mod_cast openCell_subset_skeletonLT 0 c₀ this
  obtain ⟨Ψ, hΨ0, hΨJ, -, hΨcell⟩ :=
    exists_cellular_extension_of_forall_homotopic_const hπ hx₀1 (characteristicLoop e he) (range_characteristicLoop_subset_skeletonLT e he)
  have hΨb : Ψ '' Cube.boundary (Fin (k + 1)) = openCell 0 c₀ ∪ openCell k e := by
    apply subset_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases extension_mem_insert_range_of_mem_boundary hΨ0 hΨJ hy with h | ⟨u, hu⟩
      · left; rw [h, hc₀]; exact mem_singleton x₀
      · rw [← hu]
        rcases range_characteristicLoop_subset_closedCell e he ⟨u, rfl⟩ |>
          (cellFrontier_union_openCell_eq_closedCell k e).symm.subset with h | h
        · left; rw [hc₀]; exact he h
        · exact Or.inr h
    · rintro x (hx | ⟨v, hv, rfl⟩)
      · rw [hc₀] at hx; subst hx
        exact ⟨Cube.corner k, Cube.topSideFaces_subset_boundary Cube.corner_mem_topSideFaces, hΨJ _ Cube.corner_mem_topSideFaces⟩
      · refine ⟨Cube.snoc (Cube.ofClosedBall k v) 0, Cube.snoc_zero_mem_boundary _, ?_⟩
        rw [hΨ0, characteristicLoop_apply, Cube.toClosedBall_ofClosedBall (ball_subset_closedBall hv)]
  let L := I × (Fin (k + 1) → I)
  let S : Subcomplex (univ : Set L) := Cube.cylinderBaseSubcomplex (k + 1)
  let ψ : C(↥(S : Set L), X) := ⟨fun z => Ψ z.1.2, Ψ.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  have hψ : ∀ z : ↥(S : Set L), ψ z = Ψ z.1.2 := fun _ => rfl
  have hψcell : IsCellularOnSubcomplex S ψ := fun m z hz => hΨcell m ⟨z.1.2, Cube.snd_mem_skeletonLT hz, rfl⟩
  obtain D₁ := attach₁ ψ hψcell
  letI := D₁.cwComplex; haveI := D₁.finite; haveI := D₁.t2Space
  let Y := AdjunctionSpace (S : Set L) ψ
  obtain ⟨e₁, -⟩ := Cube.exists_homotopyEquiv_inl_cylinderBase (m := k + 1) ψ
  have hmem_top_inl : ∀ x : X, AdjunctionSpace.inl (S : Set L) ψ x ∈ Cube.adjunctionTopFace ψ ↔
      x ∈ Ψ '' Cube.boundary (Fin (k + 1)) := by
    intro x
    constructor
    · rintro ⟨u, -, hu⟩
      obtain ⟨hb, hψu⟩ := (AdjunctionSpace.inr_eq_inl_iff (S : Set L) ψ).1 hu
      exact ⟨u, hb.resolve_left one_ne_zero, hψu⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, mem_univ _, AdjunctionSpace.inr_of_mem (S : Set L) ψ (Or.inr hu : ((1 : I), u) ∈ Cube.cylinderBase (k + 1))⟩
  have hclosed : IsClosed (Cube.adjunctionTopFace ψ) := by
    have : Cube.adjunctionTopFace ψ = (fun p : I × (Fin (k + 1) → I) => AdjunctionSpace.inr (S : Set L) ψ p) ''
        ({1} ×ˢ univ) := by
      ext q
      simp only [Cube.adjunctionTopFace, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨(1, u), ⟨rfl, mem_univ _⟩, hu⟩
      · rintro ⟨⟨t, u⟩, ⟨ht, -⟩, hq⟩
        have ht' : t = 1 := ht
        subst ht'; exact ⟨u, hq⟩
    rw [this]
    exact ((isCompact_singleton.prod isCompact_univ).image
      (AdjunctionSpace.inr (S : Set L) ψ).continuous).isClosed
  have hsat : ∀ (m : ℕ) (c : cell (univ : Set Y) m),
      openCell m c ⊆ Cube.adjunctionTopFace ψ ∨ Disjoint (openCell m c) (Cube.adjunctionTopFace ψ) := by
    intro m c
    obtain ⟨c', hc'⟩ : ∃ c', (D₁.cellEquiv m).symm c' = c := ⟨D₁.cellEquiv m c, Equiv.symm_apply_apply _ _⟩
    subst hc'
    rcases c' with c' | c''
    · rw [D₁.openCell_inl]
      by_cases h : openCell m c' ⊆ openCell 0 c₀ ∪ openCell k e
      · left
        rintro _ ⟨x, hx, rfl⟩
        exact (hmem_top_inl x).2 (hΨb ▸ h hx)
      · right
        rw [openCell_subset_union_iff] at h
        push Not at h
        have hd := disjoint_openCell_union_of_ne c' c₀ e h.1 h.2
        rw [← hΨb] at hd
        exact Set.disjoint_left.2 fun q ⟨x, hx, hq⟩ hq' => by
          subst hq; exact Set.disjoint_left.1 hd hx ((hmem_top_inl x).1 hq')
    · rw [D₁.openCell_inr]
      rcases Cube.dim_eq_of_not_mem_cylinderBase c''.1 c''.2 with hm | hm
      · subst hm
        left
        rw [Cube.openCell_eq_topFace_of_not_mem_cylinderBase c''.1 c''.2]
        rintro _ ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩
        rw [UnitIntervalCell.mem_toSet_one] at ht
        subst ht
        exact ⟨u, mem_univ _, rfl⟩
      · subst hm
        right
        rw [Cube.openCell_eq_interior_of_not_mem_cylinderBase c''.1 c''.2]
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ ⟨u', -, h⟩
        rcases (AdjunctionSpace.inr_eq_inr_iff (S : Set L) ψ).1 h with h | ⟨-, h2, -⟩
        · have := congrArg Prod.fst h
          simp only at this
          subst this
          simp [UnitIntervalCell.toSet] at ht
        · rcases h2 with h2 | h2
          · change t = 0 at h2; subst h2; simp [UnitIntervalCell.toSet] at ht
          · exact Set.disjoint_left.1 (Cube.disjoint_box_openInterval_boundary (k + 1)) hu h2
  let A : Subcomplex (univ : Set Y) := Subcomplex.ofSaturated (Cube.adjunctionTopFace ψ) hclosed hsat
  haveI : T2Space (AdjunctionSpace (Cube.cylinderBase (k + 1)) ψ) := D₁.t2Space
  have hA : ContractibleSpace ↥(A : Set Y) :=
    Cube.contractibleSpace_adjunctionTopFace Ψ x₀ hΨJ (extension_eq_or_mem_topSideFaces_of_apply_eq e he hx₀e hΨ0 hΨJ) ψ hψ
  obtain D₂ := attach₂ Y A
  obtain ⟨e₂, -⟩ := Collapse.exists_homotopyEquiv_proj_of_subcomplex A hA
  letI := D₂.cwComplex; haveI := D₂.finite; haveI := D₂.t2Space
  have hmem_inl : ∀ (m : ℕ) (c' : cell (univ : Set X) m), (D₁.cellEquiv m).symm (Sum.inl c') ∈ A.I m ↔
      (⟨m, c'⟩ : Σ m, cell (univ : Set X) m) = ⟨0, c₀⟩ ∨ (⟨m, c'⟩ : Σ m, cell (univ : Set X) m) = ⟨k, e⟩ := by
    intro m c'
    rw [Subcomplex.mem_ofSaturated_I, D₁.openCell_inl, ← openCell_subset_union_iff, ← hΨb]
    constructor
    · intro h x hx; exact (hmem_top_inl x).1 (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩; exact (hmem_top_inl x).2 (h hx)
  refine ⟨Collapse (A : Set Y), inferInstance, D₂.t2Space, D₂.cwComplex, D₂.finite, ⟨e₁.trans e₂⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hmk hX
    haveI := hX
    haveI : IsEmpty {c : cell (univ : Set L) m // c ∉ S.I m} := Cube.isEmpty_not_mem_cylinderBase_of_le hmk.le
    haveI : IsEmpty (cell (univ : Set Y) m) := (D₁.cellEquiv m).isEmpty
    haveI : IsEmpty (cell (univ : Set Unit) m) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact inferInstanceAs (IsEmpty Empty)
    exact (D₂.cellEquiv m).isEmpty
  · intro hk hc
    haveI : IsEmpty {c : cell (univ : Set L) 0 // c ∉ S.I 0} := Cube.isEmpty_not_mem_cylinderBase_of_le (Nat.zero_le _)
    have hYA : ∀ c : cell (univ : Set Y) 0, c ∈ A.I 0 := by
      intro c
      obtain ⟨c', hc'⟩ : ∃ c', (D₁.cellEquiv 0).symm c' = c := ⟨_, Equiv.symm_apply_apply _ _⟩
      subst hc'
      rcases c' with c' | c''
      · rw [hmem_inl, hc c']; exact Or.inl rfl
      · exact (IsEmpty.false c'').elim
    haveI : IsEmpty {c : cell (univ : Set Y) 0 // c ∉ A.I 0} := ⟨fun c => c.2 (hYA c.1)⟩
    let uU : Unique (cell (univ : Set Unit) 0 ⊕ {c : cell (univ : Set Y) 0 // c ∉ A.I 0}) :=
      { default := Sum.inl (show cell (univ : Set Unit) 0 from (show PointCWComplex.cell 0 from ()))
        uniq := fun x => by
          rcases x with x | x
          · exact congrArg Sum.inl (Subsingleton.elim (α := PointCWComplex.cell 0) _ _)
          · exact isEmptyElim x }
    exact ⟨@Equiv.unique _ _ uU (D₂.cellEquiv 0)⟩
  · intro hk
    haveI : IsEmpty {c : cell (univ : Set L) k // c ∉ S.I k} := Cube.isEmpty_not_mem_cylinderBase_of_le le_rfl
    haveI : IsEmpty (cell (univ : Set Unit) k) := by
      obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
      exact inferInstanceAs (IsEmpty Empty)
    let eXY : cell (univ : Set X) k ≃ cell (univ : Set Y) k :=
      (Equiv.sumEmpty (cell (univ : Set X) k) {c : cell (univ : Set L) k // c ∉ S.I k}).symm.trans
        (D₁.cellEquiv k).symm
    have heXY : ∀ c', eXY c' = (D₁.cellEquiv k).symm (Sum.inl c') := fun _ => rfl
    have e3 : {c' : cell (univ : Set X) k // c' ≠ e} ≃ {c : cell (univ : Set Y) k // c ∉ A.I k} := by
      refine eXY.subtypeEquiv fun c' => ?_
      rw [heXY, hmem_inl, not_or]
      constructor
      · intro h
        exact ⟨fun h' => (Nat.pos_iff_ne_zero.1 hk) (congrArg Sigma.fst h'), fun h' => h (by
          obtain ⟨-, h''⟩ := Sigma.mk.inj_iff.1 h'; exact eq_of_heq h'')⟩
      · rintro ⟨-, h⟩ rfl; exact h rfl
    have : Nat.card (cell (univ : Set (Collapse (A : Set Y))) k) =
        Nat.card {c : cell (univ : Set Y) k // c ∉ A.I k} := by
      rw [Nat.card_congr (D₂.cellEquiv k), Nat.card_sum, Nat.card_of_isEmpty, zero_add]
    rw [this, ← Nat.card_congr e3]
    exact Nat.card_subtype_ne_add_one e
  · intro hk
    subst hk
    haveI : IsEmpty {c : cell (univ : Set L) 0 // c ∉ S.I 0} := Cube.isEmpty_not_mem_cylinderBase_of_le le_rfl
    have hce : c₀ ≠ e := fun h => hx₀e (by rw [← h, hc₀]; exact mem_singleton x₀)
    let eXY : cell (univ : Set X) 0 ≃ cell (univ : Set Y) 0 :=
      (Equiv.sumEmpty (cell (univ : Set X) 0) {c : cell (univ : Set L) 0 // c ∉ S.I 0}).symm.trans
        (D₁.cellEquiv 0).symm
    have heXY : ∀ c', eXY c' = (D₁.cellEquiv 0).symm (Sum.inl c') := fun _ => rfl
    have e3 : {c' : cell (univ : Set X) 0 // c' ≠ c₀ ∧ c' ≠ e} ≃
        {c : cell (univ : Set Y) 0 // c ∉ A.I 0} := by
      refine eXY.subtypeEquiv fun c' => ?_
      rw [heXY, hmem_inl, not_or]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    haveI : Unique (cell (univ : Set Unit) 0) := inferInstanceAs (Unique (PointCWComplex.cell 0))
    have : Nat.card (cell (univ : Set (Collapse (A : Set Y))) 0) =
        1 + Nat.card {c : cell (univ : Set Y) 0 // c ∉ A.I 0} := by
      rw [Nat.card_congr (D₂.cellEquiv 0), Nat.card_sum, Nat.card_unique]
    rw [this, ← Nat.card_congr e3, ← Nat.card_subtype_ne_and_ne_add_two hce]
    omega

end

structure FiniteCWSpace : Type (u + 1) where
  carrier : Type u
  [instTopologicalSpaceCarrier : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [instCWComplexUnivCarrier : CWComplex (univ : Set carrier)]
  [finite : RelCWComplex.Finite (univ : Set carrier)]

attribute [instance] FiniteCWSpace.instTopologicalSpaceCarrier FiniteCWSpace.t2Space FiniteCWSpace.instCWComplexUnivCarrier FiniteCWSpace.finite

def CylinderAdjunctionCWData : Type (u + 1) :=
  ∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)]
    [RelCWComplex.Finite (univ : Set K)] (k : ℕ)
    (f : C(↥((Cube.cylinderBaseSubcomplex (k + 1) : Subcomplex (univ : Set (I × (Fin (k + 1) → I)))) :
      Set (I × (Fin (k + 1) → I))), K)),
    IsCellularOnSubcomplex (Cube.cylinderBaseSubcomplex (k + 1)) f → AdjunctionSpaceCWStructure (Cube.cylinderBaseSubcomplex (k + 1)) f

def SubcomplexQuotientCWData : Type (u + 1) :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    [RelCWComplex.Finite (univ : Set Y)] (A : Subcomplex (univ : Set Y)),
    AdjunctionSpaceCWStructure A (ContinuousMap.const (↥(A : Set Y)) ())

section

variable (P₁ : CylinderAdjunctionCWData.{u}) (P₂ : SubcomplexQuotientCWData.{u})

lemma FiniteCWSpace.nonempty_cell_zero (W : FiniteCWSpace.{u}) [Nonempty W.carrier] : Nonempty (cell (univ : Set W.carrier) 0) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hex : ∃ n, Nonempty (cell (univ : Set W.carrier) n) := by
    obtain ⟨x⟩ := ‹Nonempty W.carrier›
    obtain ⟨n, j, -⟩ := exists_mem_openCell (X := W.carrier) x
    exact ⟨n, ⟨j⟩⟩
  classical
  let n := Nat.find hex
  obtain ⟨j⟩ : Nonempty (cell (univ : Set W.carrier) n) := Nat.find_spec hex
  have hn : n ≠ 0 := fun h0 => by rw [h0] at j; exact h.false j
  have hlow : ∀ m < n, IsEmpty (cell (univ : Set W.carrier) m) := fun m hm =>
    not_nonempty_iff.1 (Nat.find_min hex hm)
  have hfr : (cellFrontier n j).Nonempty := by
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let v : Fin n → ℝ := fun i => if i = i₀ then 1 else 0
    refine ⟨map n j v, v, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; simp only [v]; split_ifs <;> simp
    · have h1 : ‖v i₀‖ = 1 := by simp [v]
      rw [← h1]; exact norm_le_pi_norm v i₀
  obtain ⟨y, hy⟩ := hfr
  have hys := cellFrontier_subset_skeletonLT n j hy
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hys
  simp only [mem_iUnion, exists_prop] at hys
  obtain ⟨m, hm, c, -⟩ := hys
  exact (hlow m (by exact_mod_cast hm)).false c

lemma skeletonLT_eq_openCell_of_unique_zero_cell (W : FiniteCWSpace.{u}) (k : ℕ) (hk : 1 ≤ k) (c₀ : cell (univ : Set W.carrier) 0)
    (h0 : ∀ c : cell (univ : Set W.carrier) 0, c = c₀)
    (hlow : ∀ m, 1 ≤ m → m < k → IsEmpty (cell (univ : Set W.carrier) m)) :
    (skeletonLT (univ : Set W.carrier) (k : ℕ∞) : Set W.carrier) = openCell 0 c₀ := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  apply subset_antisymm
  · intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨m, hm, c, hc⟩ := hx
    have hm' : m < k := by exact_mod_cast hm
    by_cases hm0 : m = 0
    · subst hm0; rwa [h0 c] at hc
    · exact ((hlow m (Nat.one_le_iff_ne_zero.2 hm0) hm').false c).elim
  · intro x hx
    simp only [mem_iUnion, exists_prop]
    exact ⟨0, by exact_mod_cast hk, c₀, hx⟩

include P₁ P₂ in
theorem exists_homotopyEquiv_unique_zero_cell (N : ℕ) : ∀ (W : FiniteCWSpace.{u}), PathConnectedSpace W.carrier →
    Nat.card (cell (univ : Set W.carrier) 0) ≤ N →
    ∃ Z : FiniteCWSpace.{u}, Nonempty (W.carrier ≃ₕ Z.carrier) ∧ Nat.card (cell (univ : Set Z.carrier) 0) = 1 := by
  induction N with
  | zero =>
    intro W hW hN
    haveI := W.nonempty_cell_zero
    haveI : Finite (cell (univ : Set W.carrier) 0) := inferInstance
    have : 0 < Nat.card (cell (univ : Set W.carrier) 0) := Nat.card_pos
    omega
  | succ N ih =>
    intro W hW hN
    haveI := W.nonempty_cell_zero
    by_cases h1 : Nat.card (cell (univ : Set W.carrier) 0) = 1
    · exact ⟨W, ⟨ContinuousMap.HomotopyEquiv.refl _⟩, h1⟩
    have h2 : 1 < Nat.card (cell (univ : Set W.carrier) 0) := by
      have : 0 < Nat.card (cell (univ : Set W.carrier) 0) := Nat.card_pos; omega
    haveI : Nontrivial (cell (univ : Set W.carrier) 0) := Finite.one_lt_card_iff_nontrivial.1 h2
    obtain ⟨c₀, e, hce⟩ := exists_pair_ne (cell (univ : Set W.carrier) 0)
    let x₀ : W.carrier := map 0 c₀ ![]
    have hc₀ : openCell 0 c₀ = {x₀} := openCell_zero_eq_singleton
    have he : cellFrontier 0 e ⊆ {x₀} := by rw [cellFrontier_zero_eq_empty]; exact empty_subset _
    have hx₀e : x₀ ∉ openCell 0 e := by
      intro hx
      have := eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x₀, hc₀ ▸ mem_singleton x₀, hx⟩)
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
      exact hce this
    have hπ : ∀ p : Ω^ (Fin 0) W.carrier x₀, GenLoop.Homotopic p GenLoop.const := fun p =>
      (GenLoop.homotopic_iff_joined_of_isEmpty p _).2 (hW.joined _ _)
    obtain ⟨Z, tZ, t2Z, cwZ, finZ, ⟨eWZ⟩, -, -, -, hcard⟩ :=
      exists_homotopyEquiv_one_fewer_cell c₀ hc₀ e he hx₀e hπ (P₁ W.carrier 0) P₂
    let Z' : FiniteCWSpace.{u} := @FiniteCWSpace.mk Z tZ t2Z cwZ finZ
    have hZpc : PathConnectedSpace Z := by
      have := (eWZ.isWeakHomotopyEquiv.isNConnected_iff 0).1 (isNConnected_zero_iff.2 hW)
      exact isNConnected_zero_iff.1 this
    obtain ⟨Z'', ⟨eZ⟩, h⟩ := ih Z' hZpc (by have := hcard rfl; change Nat.card (cell (univ : Set Z) 0) + 1 = _ at this; omega)
    exact ⟨Z'', ⟨eWZ.trans eZ⟩, h⟩

include P₁ P₂ in
theorem exists_homotopyEquiv_no_cells_of_subsingleton_homotopyGroup (k : ℕ) (hk : 1 ≤ k) (N : ℕ) : ∀ (W : FiniteCWSpace.{u}),
    Nat.card (cell (univ : Set W.carrier) 0) = 1 →
    (∀ m, 1 ≤ m → m < k → IsEmpty (cell (univ : Set W.carrier) m)) →
    (∀ x : W.carrier, Subsingleton (HomotopyGroup (Fin k) W.carrier x)) →
    Nat.card (cell (univ : Set W.carrier) k) ≤ N →
    ∃ Z : FiniteCWSpace.{u}, Nonempty (W.carrier ≃ₕ Z.carrier) ∧ Nat.card (cell (univ : Set Z.carrier) 0) = 1 ∧
      ∀ m, 1 ≤ m → m < k + 1 → IsEmpty (cell (univ : Set Z.carrier) m) := by
  induction N with
  | zero =>
    intro W h0 hlow hπ hN
    refine ⟨W, ⟨ContinuousMap.HomotopyEquiv.refl _⟩, h0, fun m hm1 hmk => ?_⟩
    by_cases hm : m < k
    · exact hlow m hm1 hm
    · obtain rfl : m = k := by omega
      haveI := Fintype.ofFinite (cell (univ : Set W.carrier) m)
      exact Fintype.card_eq_zero_iff.1 (by rw [← Nat.card_eq_fintype_card]; omega)
  | succ N ih =>
    intro W h0 hlow hπ hN
    by_cases hZ : Nat.card (cell (univ : Set W.carrier) k) = 0
    · exact ih W h0 hlow hπ (by omega)
    haveI := Fintype.ofFinite (cell (univ : Set W.carrier) k)
    obtain ⟨e⟩ : Nonempty (cell (univ : Set W.carrier) k) := by
      rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]; omega
    haveI := Fintype.ofFinite (cell (univ : Set W.carrier) 0)
    obtain ⟨c₀, hc₀u⟩ : ∃ c₀ : cell (univ : Set W.carrier) 0, ∀ c, c = c₀ := by
      have := (Nat.card_eq_one_iff_unique.1 h0)
      obtain ⟨c₀⟩ := this.2
      exact ⟨c₀, fun c => this.1.elim c c₀⟩
    let x₀ : W.carrier := map 0 c₀ ![]
    have hc₀ : openCell 0 c₀ = {x₀} := openCell_zero_eq_singleton
    have hskel := skeletonLT_eq_openCell_of_unique_zero_cell W k hk c₀ hc₀u hlow
    have he : cellFrontier k e ⊆ {x₀} := by
      rw [← hc₀, ← hskel]; exact cellFrontier_subset_skeletonLT k e
    have hx₀1 : x₀ ∈ (skeletonLT (univ : Set W.carrier) ((1 : ℕ) : ℕ∞) : Set W.carrier) := by
      have : x₀ ∈ openCell 0 c₀ := hc₀ ▸ mem_singleton x₀
      exact_mod_cast openCell_subset_skeletonLT 0 c₀ this
    have hx₀e : x₀ ∉ openCell k e := fun hx =>
      Set.disjoint_left.1 (disjoint_skeletonLT_openCell (by exact_mod_cast hk)) hx₀1 hx
    have hπ' : ∀ p : Ω^ (Fin k) W.carrier x₀, GenLoop.Homotopic p GenLoop.const := fun p =>
      Quotient.exact ((hπ x₀).elim (⟦p⟧ : HomotopyGroup (Fin k) W.carrier x₀) ⟦GenLoop.const⟧)
    obtain ⟨Z, tZ, t2Z, cwZ, finZ, ⟨eWZ⟩, hlowZ, h0Z, hcardZ, -⟩ :=
      exists_homotopyEquiv_one_fewer_cell c₀ hc₀ e he hx₀e hπ' (P₁ W.carrier k) P₂
    let Z' : FiniteCWSpace.{u} := @FiniteCWSpace.mk Z tZ t2Z cwZ finZ
    obtain ⟨uZ⟩ := h0Z hk hc₀u
    have h0Z' : Nat.card (cell (univ : Set Z'.carrier) 0) = 1 := by haveI := uZ; exact Nat.card_unique
    have hlowZ' : ∀ m, 1 ≤ m → m < k → IsEmpty (cell (univ : Set Z'.carrier) m) := fun m h1 h2 =>
      hlowZ m h1 h2 (hlow m h1 h2)
    have hπZ : ∀ z : Z'.carrier, Subsingleton (HomotopyGroup (Fin k) Z'.carrier z) := fun z =>
      (HomotopyGroup.bijective_map_of_homotopyEquiv (N := Fin k) eWZ.symm z).1.subsingleton
    have hcardZ' : Nat.card (cell (univ : Set Z'.carrier) k) ≤ N := by have := hcardZ hk; omega
    obtain ⟨Z'', ⟨eZ⟩, h1, h2⟩ := ih Z' h0Z' hlowZ' hπZ hcardZ'
    exact ⟨Z'', ⟨eWZ.trans eZ⟩, h1, h2⟩

include P₁ P₂ in
theorem exists_homotopyEquiv_no_cells_le_of_isNConnected (n : ℕ) (W : FiniteCWSpace.{u}) (hW : IsNConnected W.carrier n) :
    ∃ Z : FiniteCWSpace.{u}, Nonempty (W.carrier ≃ₕ Z.carrier) ∧ Nat.card (cell (univ : Set Z.carrier) 0) = 1 ∧
      ∀ m, 1 ≤ m → m ≤ n → IsEmpty (cell (univ : Set Z.carrier) m) := by
  obtain ⟨Z₀, ⟨e₀⟩, h0⟩ := exists_homotopyEquiv_unique_zero_cell P₁ P₂ _ W hW.1 le_rfl
  have step : ∀ k, 1 ≤ k → k ≤ n + 1 → ∃ Z : FiniteCWSpace.{u}, Nonempty (W.carrier ≃ₕ Z.carrier) ∧
      Nat.card (cell (univ : Set Z.carrier) 0) = 1 ∧ ∀ m, 1 ≤ m → m < k → IsEmpty (cell (univ : Set Z.carrier) m) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkn
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨Z₀, ⟨e₀⟩, h0, fun m h1 h2 => by omega⟩
      obtain ⟨Z, ⟨eZ⟩, hZ0, hZlow⟩ := ih (Nat.one_le_iff_ne_zero.2 hk0) (by omega)
      have hZconn : IsNConnected Z.carrier n := (eZ.isWeakHomotopyEquiv.isNConnected_iff n).1 hW
      have hπ : ∀ z : Z.carrier, Subsingleton (HomotopyGroup (Fin k) Z.carrier z) := by
        intro z
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact hZconn.2 k' (by omega) z
      obtain ⟨Z', ⟨eZ'⟩, h1, h2⟩ :=
        exists_homotopyEquiv_no_cells_of_subsingleton_homotopyGroup P₁ P₂ k (Nat.one_le_iff_ne_zero.2 hk0) _ Z hZ0 hZlow hπ le_rfl
      exact ⟨Z', ⟨eZ.trans eZ'⟩, h1, h2⟩
  obtain ⟨Z, hZ, h1, h2⟩ := step (n + 1) (by omega) le_rfl
  exact ⟨Z, hZ, h1, fun m hm1 hmn => h2 m hm1 (by omega)⟩

end

section

def cellularAdjunctionCWData {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L] [T2Space K]
    [T2Space L] [CWComplex (univ : Set K)] [CWComplex (univ : Set L)]
    [RelCWComplex.Finite (univ : Set K)] [RelCWComplex.Finite (univ : Set L)]
    (S : Subcomplex (univ : Set L)) (f : C(↥(S : Set L), K)) (hf : IsCellularAttachingMap S f) :
    AdjunctionSpaceCWStructure S f where
  cwComplex := CWAdjunctionSpace.cwComplex S f hf
  finite := CWAdjunctionSpace.finite S f hf
  t2Space := inferInstance
  cellEquiv m := Equiv.refl _
  openCell_inl m c := CWAdjunctionSpace.openCell_inl S f hf m c
  openCell_inr m c := CWAdjunctionSpace.openCell_inr S f hf m c

def cylinderAdjunctionCWData : CylinderAdjunctionCWData.{u} := fun K _ _ _ _ k f hf =>
  cellularAdjunctionCWData (Cube.cylinderBaseSubcomplex (k + 1)) f hf

def subcomplexQuotientCWData : SubcomplexQuotientCWData.{u} := fun Y _ _ _ _ A =>
  cellularAdjunctionCWData A (ContinuousMap.const (↥(A : Set Y)) ()) (by
    intro m x hx
    cases m with
    | zero =>
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hx; exact hx.elim
    | succ m =>
      let c : cell (univ : Set Unit) 0 := show PointCWComplex.cell 0 from ()
      obtain ⟨y, hy⟩ : (openCell (C := (univ : Set Unit)) 0 c).Nonempty :=
        ⟨_, map_zero_mem_openCell (C := (univ : Set Unit)) 0 c⟩
      obtain rfl : y = ContinuousMap.const (↥(A : Set Y)) () x := Subsingleton.elim _ _
      have h1 := openCell_subset_skeletonLT (C := (univ : Set Unit)) 0 c hy
      have hle : ((0 : ℕ) : ℕ∞) + 1 ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_add_left 1 m
      exact skeletonLT_mono hle h1)

end

theorem exists_homotopyEquiv_unique_zero_cell_of_isNConnected (n : ℕ) (W : FiniteCWSpace.{u}) (hW : IsNConnected W.carrier n) :
    ∃ Z : FiniteCWSpace.{u}, Nonempty (W.carrier ≃ₕ Z.carrier) ∧ Nat.card (cell (univ : Set Z.carrier) 0) = 1 ∧
      ∀ m, 1 ≤ m → m ≤ n → IsEmpty (cell (univ : Set Z.carrier) m) :=
  exists_homotopyEquiv_no_cells_le_of_isNConnected cylinderAdjunctionCWData subcomplexQuotientCWData n W hW

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
