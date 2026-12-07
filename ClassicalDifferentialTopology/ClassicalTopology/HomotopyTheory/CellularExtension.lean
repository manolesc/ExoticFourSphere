import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeCWStructure
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToCellularMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.WeakEquivalenceHomotopyEquivalence

open scoped unitInterval Topology Topology.Homotopy
open Set Metric Topology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex ContinuousMap

section

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {k : ℕ}

theorem exists_extension_of_homotopic_const (φ : Ω^ (Fin k) X x₀)
    (hφ : GenLoop.Homotopic φ GenLoop.const) :
    ∃ Ψ : C(I^(Fin (k + 1)), X), (∀ u, Ψ (Cube.snoc u 0) = φ u) ∧ ∀ y ∈ Cube.topSideFaces k, Ψ y = x₀ := by
  obtain ⟨H⟩ := hφ
  refine ⟨⟨fun y => H (y (Fin.last k), Cube.init y), H.continuous.comp
    ((continuous_apply _).prodMk Cube.continuous_init)⟩, fun u => ?_, fun y hy => ?_⟩
  · simp
  · rcases hy with h | h
    · simp only [ContinuousMap.coe_mk, h, H.apply_one]; rfl
    · simp only [ContinuousMap.coe_mk]
      rw [H.eq_fst _ h, GenLoop.coe_coe, GenLoop.boundary φ _ h]

lemma extension_mem_insert_range_of_mem_boundary {Ψ : C(I^(Fin (k + 1)), X)} {φ : Ω^ (Fin k) X x₀}
    (h0 : ∀ u, Ψ (Cube.snoc u 0) = φ u) (hJ : ∀ y ∈ Cube.topSideFaces k, Ψ y = x₀) {y : I^(Fin (k + 1))}
    (hy : y ∈ Cube.boundary (Fin (k + 1))) : Ψ y ∈ insert x₀ (range φ) := by
  rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
  · right; refine ⟨Cube.init y, ?_⟩; rw [← h0, ← h, Cube.snoc_init_self]
  · left; exact hJ y (Or.inl h)
  · left; exact hJ y (Or.inr h)

end

section

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x₀ : X} {k : ℕ}

lemma Cube.univ_subset_skeletonLT (n : ℕ) :
    (univ : Set (Fin n → I)) ⊆ (skeletonLT (univ : Set (Fin n → I)) ((n + 1 : ℕ) : ℕ∞) : Set _) := by
  intro y _
  have hy : y ∈ ⋃ (m : ℕ) (j : cell (univ : Set (Fin n → I)) m), openCell m j := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ y
  obtain ⟨m, j, hj⟩ := mem_iUnion₂.1 hy
  obtain ⟨τ, -, hdim⟩ := exists_openCell_cube_eq_box_and_dim_eq n m j
  have hm : m ≤ n := by
    rw [hdim, boxDim]
    calc ∑ i, (if τ i = UnitIntervalCell.openInterval then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = n := by simp
  exact openCell_subset_skeletonLT m j hj |> fun h =>
    skeletonLT_mono (by exact_mod_cast Nat.succ_le_succ hm) h

theorem exists_cellular_extension_of_forall_homotopic_const (hπ : ∀ p : Ω^ (Fin k) X x₀, GenLoop.Homotopic p GenLoop.const)
    (hx₀ : x₀ ∈ (skeletonLT (univ : Set X) ((1 : ℕ) : ℕ∞) : Set X))
    (φ : Ω^ (Fin k) X x₀) (hφ : range φ ⊆ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)) :
    ∃ Ψ : C(I^(Fin (k + 1)), X), (∀ u, Ψ (Cube.snoc u 0) = φ u) ∧ (∀ y ∈ Cube.topSideFaces k, Ψ y = x₀) ∧
      range Ψ ⊆ (skeletonLT (univ : Set X) ((k + 2 : ℕ) : ℕ∞) : Set X) ∧ IsCellular Ψ := by
  obtain ⟨Ψ₀, h0, hJ⟩ := exists_extension_of_homotopic_const φ (hπ φ)
  have hcell : IsCellularOn Ψ₀ (Cube.boundarySubcomplex (k + 1) : Set (Fin (k + 1) → I)) := by
    intro n
    rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    rw [Cube.coe_boundarySubcomplex] at hy
    by_cases hn : n ≤ k
    · have hyJ := Cube.mem_topSideFaces_of_mem_skeletonLT hn hys
      rw [hJ y hyJ]
      cases n with
      | zero =>
        rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hys; exact hys.elim
      | succ n => exact skeletonLT_mono (by exact_mod_cast Nat.le_add_left 1 n) hx₀
    · push Not at hn
      have := extension_mem_insert_range_of_mem_boundary h0 hJ hy
      rcases this with h | ⟨u, hu⟩
      · rw [h]; exact skeletonLT_mono (by exact_mod_cast (by omega : 1 ≤ n)) hx₀
      · rw [← hu]; exact skeletonLT_mono (by exact_mod_cast (by omega : k + 1 ≤ n)) (hφ ⟨u, rfl⟩)
  obtain ⟨Ψ, H, hΨ⟩ := exists_homotopyRel_isCellular (Cube.boundarySubcomplex (k + 1)) Ψ₀ hcell
  have hagree : ∀ y ∈ Cube.boundary (Fin (k + 1)), Ψ y = Ψ₀ y := fun y hy =>
    (H.eq_snd 0 hy).symm.trans (H.eq_fst 0 hy)
  refine ⟨Ψ, fun u => ?_, fun y hy => ?_, ?_, hΨ⟩
  · rw [hagree _ (Cube.snoc_zero_mem_boundary u), h0]
  · rw [hagree _ (Cube.topSideFaces_subset_boundary hy), hJ y hy]
  · rintro _ ⟨y, rfl⟩
    exact hΨ (k + 2) ⟨y, Cube.univ_subset_skeletonLT (k + 1) (mem_univ y), rfl⟩

end

section

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x₀ : X} {k : ℕ}

lemma Cube.toClosedBall_mem_ball_of_not_mem_boundary {u : I^(Fin k)} (hu : u ∉ Cube.boundary (Fin k)) :
    Cube.toClosedBall k u ∈ ball (0 : Fin k → ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  intro j
  rw [Real.norm_eq_abs, Cube.toClosedBall_apply, abs_lt]
  have h0 : u j ≠ 0 := fun h => hu ⟨j, Or.inl h⟩
  have h1 : u j ≠ 1 := fun h => hu ⟨j, Or.inr h⟩
  have := (u j).2.1; have := (u j).2.2
  have h0' : (u j : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have h1' : (u j : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  constructor
  · have : (0 : ℝ) < u j := lt_of_le_of_ne (u j).2.1 (Ne.symm h0'); linarith
  · have : (u j : ℝ) < 1 := lt_of_le_of_ne (u j).2.2 h1'; linarith

def characteristicLoop (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) : Ω^ (Fin k) X x₀ :=
  ⟨⟨fun u => map k e (Cube.toClosedBall k u), (RelCWComplex.continuousOn k e).comp_continuous
      (Cube.toClosedBall k).continuous Cube.toClosedBall_mem_closedBall⟩,
    fun u hu => he ⟨_, Cube.toClosedBall_mem_sphere_of_mem_boundary hu, rfl⟩⟩

@[simp] lemma characteristicLoop_apply (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) (u : I^(Fin k)) :
    characteristicLoop e he u = map k e (Cube.toClosedBall k u) := rfl

lemma range_characteristicLoop_subset_closedCell (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) :
    range (characteristicLoop e he) ⊆ closedCell k e := by
  rintro _ ⟨u, rfl⟩; exact ⟨_, Cube.toClosedBall_mem_closedBall u, rfl⟩

lemma range_characteristicLoop_subset_skeletonLT (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) :
    range (characteristicLoop e he) ⊆ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X) :=
  (range_characteristicLoop_subset_closedCell e he).trans (by exact_mod_cast closedCell_subset_skeletonLT k e)

lemma characteristicLoop_mem_openCell (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) {u : I^(Fin k)}
    (hu : u ∉ Cube.boundary (Fin k)) : characteristicLoop e he u ∈ openCell k e :=
  ⟨_, Cube.toClosedBall_mem_ball_of_not_mem_boundary hu, rfl⟩

lemma characteristicLoop_injective_of_not_mem_boundary (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) {u u' : I^(Fin k)}
    (hu : u ∉ Cube.boundary (Fin k)) (hu' : u' ∉ Cube.boundary (Fin k))
    (h : characteristicLoop e he u = characteristicLoop e he u') : u = u' := by
  have hs : ∀ v, v ∉ Cube.boundary (Fin k) → Cube.toClosedBall k v ∈ (map k e).source := fun v hv => by
    rw [source_eq]; exact Cube.toClosedBall_mem_ball_of_not_mem_boundary hv
  have := (map k e).injOn (hs u hu) (hs u' hu') h
  rw [← Cube.ofClosedBall_toClosedBall u, ← Cube.ofClosedBall_toClosedBall u', this]

lemma extension_eq_or_mem_topSideFaces_of_apply_eq (e : cell (univ : Set X) k) (he : cellFrontier k e ⊆ {x₀}) (hx₀ : x₀ ∉ openCell k e)
    {Ψ : C(I^(Fin (k + 1)), X)} (h0 : ∀ u, Ψ (Cube.snoc u 0) = characteristicLoop e he u)
    (hJ : ∀ y ∈ Cube.topSideFaces k, Ψ y = x₀) :
    ∀ u ∈ Cube.boundary (Fin (k + 1)), ∀ u' ∈ Cube.boundary (Fin (k + 1)),
      Ψ u = Ψ u' → u = u' ∨ (u ∈ Cube.topSideFaces k ∧ u' ∈ Cube.topSideFaces k) := by
  have hbot : ∀ u ∈ Cube.boundary (Fin (k + 1)), u ∉ Cube.topSideFaces k →
      u (Fin.last k) = 0 ∧ Cube.init u ∉ Cube.boundary (Fin k) := by
    intro u hu hJu
    rcases (Cube.mem_boundary_succ_iff u).1 hu with (h | h) | h
    · exact ⟨h, fun h' => hJu (Or.inr h')⟩
    · exact (hJu (Or.inl h)).elim
    · exact (hJu (Or.inr h)).elim
  have hval : ∀ u ∈ Cube.boundary (Fin (k + 1)), u ∉ Cube.topSideFaces k →
      Ψ u = characteristicLoop e he (Cube.init u) ∧ Ψ u ∈ openCell k e := by
    intro u hu hJu
    obtain ⟨h0u, hi⟩ := hbot u hu hJu
    have : Ψ u = characteristicLoop e he (Cube.init u) := by rw [← h0, ← h0u, Cube.snoc_init_self]
    exact ⟨this, this ▸ characteristicLoop_mem_openCell e he hi⟩
  intro u hu u' hu' hΨ
  by_cases hJu : u ∈ Cube.topSideFaces k <;> by_cases hJu' : u' ∈ Cube.topSideFaces k
  · exact Or.inr ⟨hJu, hJu'⟩
  · exact absurd ((hJ u hJu).symm.trans hΨ ▸ (hval u' hu' hJu').2) hx₀
  · exact absurd ((hJ u' hJu').symm.trans hΨ.symm ▸ (hval u hu hJu).2) hx₀
  · left
    obtain ⟨h0u, hi⟩ := hbot u hu hJu
    obtain ⟨h0u', hi'⟩ := hbot u' hu' hJu'
    have heq : Cube.init u = Cube.init u' :=
      characteristicLoop_injective_of_not_mem_boundary e he hi hi' (((hval u hu hJu).1.symm.trans hΨ).trans (hval u' hu' hJu').1)
    rw [← Cube.snoc_init_self u, ← Cube.snoc_init_self u', heq, h0u, h0u']

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
