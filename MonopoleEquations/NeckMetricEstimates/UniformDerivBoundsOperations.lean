import MonopoleEquations.NeckMetricEstimates.IsSmoothNearCalculus
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

open IsSmoothNearCalculus

variable {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem HasUniformDerivBounds.mono {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (w' : ι → ℝ) {g : ι → E → A} (k' : ℕ)
    (S' : ι → Set E) (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (hS : ∀ i, S' i ⊆ S i)
    (hw : ∃ C, 0 ≤ C ∧ ∀ i, (S' i).Nonempty → w i ≤ C * w' i) : HasUniformDerivBounds k' S' w' g := by
  obtain ⟨h1, C0, hC0, h2⟩ := h
  obtain ⟨C, hC, hw⟩ := hw
  refine ⟨fun i x hx => h1 i x (hS i hx), C0 * C, mul_nonneg hC0 hC, fun i x hx j hj => ?_⟩
  calc _ ≤ C0 * w i := h2 i x (hS i hx) j (hj.trans hk)
    _ ≤ C0 * (C * w' i) := mul_le_mul_of_nonneg_left (hw i ⟨x, hx⟩) hC0
    _ = C0 * C * w' i := by ring

theorem HasUniformDerivBounds.congr_eventuallyEq {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (hgg : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' := by
  obtain ⟨h1, C, hC, h2⟩ := h
  refine ⟨fun i x hx => isSmoothNear_congr_eventuallyEq (h1 i x hx) (hgg i x hx), C, hC, fun i x hx j hj => ?_⟩
  rw [((hgg i x hx).iteratedFDeriv ℝ j).eq_of_nhds]
  exact h2 i x hx j hj

theorem HasUniformDerivBounds.reindex {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {κ : Type} (p : κ → ι)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p) := by
  obtain ⟨h1, C, hC, h2⟩ := h
  exact ⟨fun i x hx => h1 (p i) x hx, C, hC, fun i x hx j hj => h2 (p i) x hx j hj⟩

theorem HasUniformDerivBounds.union {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (S' : ι → Set E)
    (hw : ∀ i, 0 ≤ w i) (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S' w g) : HasUniformDerivBounds k (fun i => S i ∪ S' i) w g := by
  obtain ⟨h1, C, hC, h2⟩ := h
  obtain ⟨h1', C', hC', h2'⟩ := h'
  refine ⟨fun i x hx => hx.elim (h1 i x) (h1' i x), max C C', le_max_of_le_left hC,
    fun i x hx j hj => ?_⟩
  rcases hx with hx | hx
  · exact (h2 i x hx j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i))
  · exact (h2' i x hx j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i))

theorem HasUniformDerivBounds.of_subtype_of_subtype_not {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (p : ι → Prop)
    (hw : ∀ i, 0 ≤ w i) (h : HasUniformDerivBounds k (fun i : {i // p i} => S i) (fun i => w i) (fun i => g i))
    (h' : HasUniformDerivBounds k (fun i : {i // ¬ p i} => S i) (fun i => w i) (fun i => g i)) : HasUniformDerivBounds k S w g := by
  obtain ⟨h1, C, hC, h2⟩ := h
  obtain ⟨h1', C', hC', h2'⟩ := h'
  refine ⟨fun i x hx => ?_, max C C', le_max_of_le_left hC, fun i x hx j hj => ?_⟩
  · by_cases hp : p i
    · exact h1 ⟨i, hp⟩ x hx
    · exact h1' ⟨i, hp⟩ x hx
  · by_cases hp : p i
    · exact (h2 ⟨i, hp⟩ x hx j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i))
    · exact (h2' ⟨i, hp⟩ x hx j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i))

theorem HasUniformDerivBounds.add {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  obtain ⟨h1, C, hC, h2⟩ := h
  obtain ⟨h1', C', hC', h2'⟩ := h'
  refine ⟨fun i x hx => isSmoothNear_add (h1 i x hx) (h1' i x hx), C + C', add_nonneg hC hC',
    fun i x hx j hj => ?_⟩
  have e := iteratedFDeriv_add_apply (contDiffAt_nat_of_isSmoothNear (h1 i x hx) j) (contDiffAt_nat_of_isSmoothNear (h1' i x hx) j)
  show ‖iteratedFDeriv ℝ j (g i + g' i) x‖ ≤ (C + C') * w i
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h2 i x hx j hj) (h2' i x hx j hj))

theorem HasUniformDerivBounds.sub {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g)
    (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x - g' i x) := by
  obtain ⟨h1, C, hC, h2⟩ := h
  obtain ⟨h1', C', hC', h2'⟩ := h'
  refine ⟨fun i x hx => isSmoothNear_sub (h1 i x hx) (h1' i x hx), C + C', add_nonneg hC hC',
    fun i x hx j hj => ?_⟩
  have e := iteratedFDeriv_sub_apply (contDiffAt_nat_of_isSmoothNear (h1 i x hx) j) (contDiffAt_nat_of_isSmoothNear (h1' i x hx) j)
  show ‖iteratedFDeriv ℝ j (g i - g' i) x‖ ≤ (C + C') * w i
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h2 i x hx j hj) (h2' i x hx j hj))

theorem HasUniformDerivBounds.sum {k : ℕ} {S : ι → Set E} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ (n : ℕ) (g : Fin n → ι → E → A), (∀ a, HasUniformDerivBounds k S w (g a)) → HasUniformDerivBounds k S w fun i x => ∑ a, g a i x
  | 0, g, _ => by
    have e : (fun i x => ∑ a : Fin 0, g a i x) = fun i (_ : E) => (0 : A) := by
      funext i x; simp
    rw [e]; exact HasUniformDerivBounds.const k S w (fun _ => (0 : A)) ⟨0, by simp⟩ hw
  | n + 1, g, h => by
    have e : (fun i x => ∑ a : Fin (n + 1), g a i x) =
        fun i x => g 0 i x + ∑ a : Fin n, g a.succ i x := by
      funext i x; rw [Fin.sum_univ_succ]
    rw [e]; exact (h 0).add (HasUniformDerivBounds.sum hw n (fun a => g a.succ) fun a => h a.succ)

theorem HasUniformDerivBounds.continuousLinearMap_comp {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (L : A →L[ℝ] B)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w fun i x => L (g i x) := by
  obtain ⟨h1, C, hC, h2⟩ := h
  refine ⟨fun i x hx => isSmoothNear_continuousLinearMap_comp (h1 i x hx) L, ‖L‖ * C, mul_nonneg (norm_nonneg _) hC,
    fun i x hx j hj => ?_⟩
  have e := L.norm_iteratedFDeriv_comp_left (contDiffAt_of_isSmoothNear (h1 i x hx)) (natCast_le_infty j)
  refine e.trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 i x hx j hj) (norm_nonneg _)

theorem HasUniformDerivBounds.smul {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (c : ι → ℝ)
    (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S (fun i => |c i| * w i) fun i x => c i • g i x := by
  obtain ⟨h1, C, hC, h2⟩ := h
  refine ⟨fun i x hx => isSmoothNear_const_smul (h1 i x hx) (c i), C, hC, fun i x hx j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (contDiffAt_nat_of_isSmoothNear (h1 i x hx) j), norm_smul, Real.norm_eq_abs]
  calc _ ≤ |c i| * (C * w i) := mul_le_mul_of_nonneg_left (h2 i x hx j hj) (abs_nonneg _)
    _ = C * (|c i| * w i) := by ring

theorem HasUniformDerivBounds.prodMk {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w h) : HasUniformDerivBounds k S w fun i x => (g i x, h i x) := by
  have e : (fun i x => (g i x, h i x)) = fun i x =>
      ContinuousLinearMap.inl ℝ A B (g i x) + ContinuousLinearMap.inr ℝ A B (h i x) := by
    funext i x; simp
  rw [e]; exact (hg.continuousLinearMap_comp _).add (hh.continuousLinearMap_comp _)

end MonopoleEquations
