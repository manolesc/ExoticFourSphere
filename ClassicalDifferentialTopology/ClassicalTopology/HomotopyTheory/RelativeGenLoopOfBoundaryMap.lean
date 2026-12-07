import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {Y : Type u} [TopologicalSpace Y] {A : Set Y} {z₀ : Y} {n : ℕ}

theorem exists_relativeGenLoop_homotopicWith_of_mapsTo_boundary (hA : IsPathConnected A) (hz₀ : z₀ ∈ A)
    (Φ : C(I^(Fin (n + 1)), Y)) (hΦ : MapsTo Φ (Cube.boundary (Fin (n + 1))) A) :
    ∃ Φ' : C(I^(Fin (n + 1)), Y), Φ' ∈ RelativeGenLoop n Y A z₀ ∧
      Φ.HomotopicWith Φ' (fun g => MapsTo g (Cube.boundary (Fin (n + 1))) A) := by
  classical
  let Φ₁ : C(I^(Fin (n + 1)), Y) := ⟨fun y => Φ (Cube.collapseTopSideFaces n (1, y)), Φ.continuous.comp (by fun_prop)⟩
  have hΦ₁J : ∀ y ∈ Cube.topSideFaces n, Φ₁ y = Φ (Cube.corner n) := fun y hy => by
    change Φ (Cube.collapseTopSideFaces n (1, y)) = _; rw [Cube.collapseTopSideFaces_one_of_mem_topSideFaces hy]
  have hΦ₁b : ∀ y ∈ Cube.boundary (Fin (n + 1)), Φ₁ y ∈ A := fun y hy =>
    hΦ (Cube.collapseTopSideFaces_mem_boundary hy 1)
  let H₁ : Φ.HomotopyWith Φ₁ (fun g => MapsTo g (Cube.boundary (Fin (n + 1))) A) :=
    { toFun := fun p => Φ (Cube.collapseTopSideFaces n p)
      continuous_toFun := Φ.continuous.comp (Cube.collapseTopSideFaces n).continuous
      map_zero_left := fun y => by simp
      map_one_left := fun y => rfl
      prop' := fun s y hy => hΦ (Cube.collapseTopSideFaces_mem_boundary hy s) }
  have ha : Φ (Cube.corner n) ∈ A := hΦ (Cube.topSideFaces_subset_boundary Cube.corner_mem_topSideFaces)
  obtain ⟨γ, hγ⟩ := hA.joinedIn _ ha _ hz₀
  let ρ := Cube.homotopyExtensionRetraction (Fin n)
  let f₀ : C(I^(Fin n), Y) := ⟨fun u => Φ₁ (Cube.snoc u 0), Φ₁.continuous.comp
    (Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const))⟩
  have hcompat : ∀ u ∈ Cube.boundary (Fin n), (fun z : I × (I^(Fin n)) => γ z.1) (0, u) = f₀ u := by
    intro u hu
    change γ 0 = Φ₁ (Cube.snoc u 0)
    rw [γ.source, hΦ₁J _ (Or.inr (by simpa using hu))]
  let G : C(I × (I^(Fin n)), Y) := ρ.homotopyExtension Cube.isClosed_boundary f₀ (fun z => γ z.1)
    (by fun_prop : Continuous fun z : I × (I^(Fin n)) => γ z.1).continuousOn hcompat
  have hG0 : ∀ u, G (0, u) = Φ₁ (Cube.snoc u 0) := ρ.homotopyExtension_apply_zero _ _ _ _ hcompat
  have hGb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), G (s, u) = γ s := fun s u hu =>
    ρ.homotopyExtension_apply_of_mem _ _ _ _ hcompat s hu
  have hGA : ∀ z, G z ∈ A :=
    ρ.homotopyExtension_induction (P := (· ∈ A)) _ _ _ _ hcompat (fun u => hΦ₁b _ (Cube.snoc_zero_mem_boundary u))
      (fun t _ _ => hγ t)
  let β : I × (I^(Fin (n + 1))) → Y := fun z =>
    if z.2 (Fin.last n) = 0 then G (z.1, Cube.init z.2) else γ z.1
  have hβJ : ∀ s, ∀ y ∈ Cube.topSideFaces n, β (s, y) = γ s := by
    intro s y hy
    by_cases h0 : y (Fin.last n) = 0
    · simp only [β, h0, if_true]
      exact hGb s _ (hy.resolve_left (by rw [h0]; exact zero_ne_one))
    · simp only [β, h0, if_false]
  have hβc : ContinuousOn β {z | z.2 ∈ Cube.boundary (Fin (n + 1))} := by
    have hF : ContinuousOn β {z | z.2 (Fin.last n) = 0} :=
      (G.continuous.comp (continuous_fst.prodMk (Cube.continuous_init.comp continuous_snd))).continuousOn.congr
        fun z hz => by simp only [mem_setOf_eq] at hz; simp [β, hz]
    have hJ : ContinuousOn β {z | z.2 ∈ Cube.topSideFaces n} :=
      (γ.continuous.comp continuous_fst).continuousOn.congr fun z hz => hβJ z.1 z.2 hz
    refine (hF.union_of_isClosed hJ (isClosed_eq ((continuous_apply _).comp continuous_snd)
      continuous_const) (Cube.isClosed_topSideFaces.preimage continuous_snd)).mono fun z hz => ?_
    rcases (Cube.mem_boundary_succ_iff z.2).1 hz with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hβ0 : ∀ y ∈ Cube.boundary (Fin (n + 1)), β (0, y) = Φ₁ y := by
    intro y hy
    by_cases h0 : y (Fin.last n) = 0
    · simp only [β, h0, if_true]; rw [hG0, ← h0, Cube.snoc_init_self]
    · simp only [β, h0, if_false]
      rw [γ.source, hΦ₁J _ ((((Cube.mem_boundary_succ_iff y).1 hy).elim
        (fun h => Or.inl (h.resolve_left h0)) Or.inr))]
  have hβA : ∀ s, ∀ y ∈ Cube.boundary (Fin (n + 1)), β (s, y) ∈ A := by
    intro s y _
    by_cases h0 : y (Fin.last n) = 0
    · simp only [β, h0, if_true]; exact hGA _
    · simp only [β, h0, if_false]; exact hγ s
  let ρ' := Cube.homotopyExtensionRetraction (Fin (n + 1))
  let Θ : C(I × (I^(Fin (n + 1))), Y) := ρ'.homotopyExtension Cube.isClosed_boundary Φ₁ β hβc hβ0
  have hΘ0 : ∀ y, Θ (0, y) = Φ₁ y := ρ'.homotopyExtension_apply_zero _ _ _ _ hβ0
  have hΘb : ∀ s, ∀ y ∈ Cube.boundary (Fin (n + 1)), Θ (s, y) = β (s, y) := fun s y hy =>
    ρ'.homotopyExtension_apply_of_mem _ _ _ _ hβ0 s hy
  let Φ' : C(I^(Fin (n + 1)), Y) := ⟨fun y => Θ (1, y), Θ.continuous.comp (by fun_prop)⟩
  have hΦ' : Φ' ∈ RelativeGenLoop n Y A z₀ := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · change Θ (1, y) ∈ A
      rw [hΘb 1 y ⟨_, Or.inl hy⟩]; exact hβA 1 y ⟨_, Or.inl hy⟩
    · change Θ (1, y) = z₀
      rw [hΘb 1 y (Cube.topSideFaces_subset_boundary hy), hβJ 1 y hy, γ.target]
  let H₂ : Φ₁.HomotopyWith Φ' (fun g => MapsTo g (Cube.boundary (Fin (n + 1))) A) :=
    { toFun := Θ
      continuous_toFun := Θ.continuous
      map_zero_left := hΘ0
      map_one_left := fun y => rfl
      prop' := fun s y hy => by
        change Θ (s, y) ∈ A
        rw [hΘb s y hy]; exact hβA s y hy }
  exact ⟨Φ', hΦ', ⟨H₁.trans H₂⟩⟩

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
