import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Basic

noncomputable section

open Set Finset

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace CubeTriangulation

variable {ι : Type*} [Fintype ι]

def maxWithZero (d : ι → ℝ) : ℝ := (univ : Finset ι).fold max 0 d

lemma maxWithZero_nonneg (d : ι → ℝ) : 0 ≤ maxWithZero d := by
  unfold maxWithZero
  exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

lemma le_maxWithZero (d : ι → ℝ) (l : ι) : d l ≤ maxWithZero d := by
  unfold maxWithZero
  exact (Finset.le_fold_max (d l)).mpr (Or.inr ⟨l, mem_univ l, le_rfl⟩)

lemma maxWithZero_le {d : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ l, d l ≤ r) : maxWithZero d ≤ r := by
  unfold maxWithZero
  exact (Finset.fold_max_le r).mpr ⟨hr, fun l _ => h l⟩

omit [Fintype ι] in
lemma continuous_fold_max_zero (s : Finset ι) : Continuous fun d : ι → ℝ => s.fold max 0 d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have : (fun d : ι → ℝ => (insert a s).fold max 0 d) = fun d => max (d a) (s.fold max 0 d) := by
      funext d; rw [Finset.fold_insert ha]
    rw [this]
    exact (continuous_apply a).max ih

lemma continuous_maxWithZero : Continuous (maxWithZero : (ι → ℝ) → ℝ) := continuous_fold_max_zero _

def vertexWeight (v : ι → ℤ) (z : ι → ℝ) : ℝ :=
  max 0 (1 - maxWithZero (fun l => z l - v l) - maxWithZero (fun l => (v l : ℝ) - z l))

lemma vertexWeight_nonneg (v : ι → ℤ) (z : ι → ℝ) : 0 ≤ vertexWeight v z := le_max_left _ _

lemma continuous_vertexWeight (v : ι → ℤ) : Continuous (vertexWeight (ι := ι) v) := by
  unfold vertexWeight
  refine continuous_const.max ((continuous_const.sub ?_).sub ?_)
  · exact continuous_maxWithZero.comp (by fun_prop)
  · exact continuous_maxWithZero.comp (by fun_prop)

lemma vertexWeight_eq_zero_of_one_le_abs {v : ι → ℤ} {z : ι → ℝ} {l : ι} (h : 1 ≤ |z l - v l|) : vertexWeight v z = 0 := by
  unfold vertexWeight
  apply max_eq_left
  rcases le_abs.mp h with h | h
  · have := le_maxWithZero (fun l => z l - v l) l
    linarith [maxWithZero_nonneg (fun l => (v l : ℝ) - z l)]
  · have := le_maxWithZero (fun l => (v l : ℝ) - z l) l
    have : 1 ≤ maxWithZero (fun l => (v l : ℝ) - z l) := by linarith
    linarith [maxWithZero_nonneg (fun l => z l - v l)]

lemma abs_sub_lt_one_of_vertexWeight_ne_zero {v : ι → ℤ} {z : ι → ℝ} (h : vertexWeight v z ≠ 0) (l : ι) :
    |z l - v l| < 1 := by
  by_contra h'; exact h (vertexWeight_eq_zero_of_one_le_abs (not_lt.mp h'))

def cubeletSimplex (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) : Set (ι → ℝ) :=
  {z | (∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) ∧
    ∀ j j' : Fin (Fintype.card ι), j ≤ j' → z (σ j') - c (σ j') ≤ z (σ j) - c (σ j)}

theorem exists_mem_cubeletSimplex (z : ι → ℝ) : ∃ (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι), z ∈ cubeletSimplex c σ := by
  classical
  let c : ι → ℤ := fun l => ⌊z l⌋
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let u : Fin (Fintype.card ι) → ℝ := fun j => -(z (e.symm j) - c (e.symm j))
  let τ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort u
  refine ⟨c, τ.trans e.symm, ?_, ?_⟩
  · intro l
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one (z l)).le⟩
  · intro j j' hjj'
    have hmono := Tuple.monotone_sort u hjj'
    simp only [u, Function.comp_apply, Equiv.trans_apply, neg_le_neg_iff] at hmono ⊢
    exact hmono

section

def minOnWithOne (S : Finset ι) (u : ι → ℝ) : ℝ := S.fold min 1 u
def maxOnWithZero (T : Finset ι) (u : ι → ℝ) : ℝ := T.fold max 0 u

omit [Fintype ι] in
@[simp] lemma minOnWithOne_empty (u : ι → ℝ) : minOnWithOne ∅ u = 1 := by simp [minOnWithOne]
omit [Fintype ι] in
@[simp] lemma maxOnWithZero_empty (u : ι → ℝ) : maxOnWithZero ∅ u = 0 := by simp [maxOnWithZero]
omit [Fintype ι] in
lemma minOnWithOne_insert [DecidableEq ι] {a : ι} {S : Finset ι} (h : a ∉ S) (u : ι → ℝ) :
    minOnWithOne (insert a S) u = min (u a) (minOnWithOne S u) := by simp [minOnWithOne, Finset.fold_insert h]
omit [Fintype ι] in
lemma maxOnWithZero_insert [DecidableEq ι] {a : ι} {S : Finset ι} (h : a ∉ S) (u : ι → ℝ) :
    maxOnWithZero (insert a S) u = max (u a) (maxOnWithZero S u) := by simp [maxOnWithZero, Finset.fold_insert h]
omit [Fintype ι] in
lemma minOnWithOne_le {S : Finset ι} {l : ι} (h : l ∈ S) (u : ι → ℝ) : minOnWithOne S u ≤ u l := by
  unfold minOnWithOne; exact (Finset.fold_min_le (u l)).mpr (Or.inr ⟨l, h, le_rfl⟩)
omit [Fintype ι] in
lemma minOnWithOne_le_one (S : Finset ι) (u : ι → ℝ) : minOnWithOne S u ≤ 1 := by
  unfold minOnWithOne; exact (Finset.fold_min_le 1).mpr (Or.inl le_rfl)
omit [Fintype ι] in
lemma maxOnWithZero_nonneg (T : Finset ι) (u : ι → ℝ) : 0 ≤ maxOnWithZero T u := by
  unfold maxOnWithZero; exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
omit [Fintype ι] in
lemma le_maxOnWithZero {T : Finset ι} {l : ι} (h : l ∈ T) (u : ι → ℝ) : u l ≤ maxOnWithZero T u := by
  unfold maxOnWithZero; exact (Finset.le_fold_max (u l)).mpr (Or.inr ⟨l, h, le_rfl⟩)
omit [Fintype ι] in
lemma maxOnWithZero_le {T : Finset ι} {u : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ l ∈ T, u l ≤ r) : maxOnWithZero T u ≤ r := by
  unfold maxOnWithZero; exact (Finset.fold_max_le r).mpr ⟨hr, h⟩

def cubeletVertexWeight [DecidableEq ι] (s S : Finset ι) (u : ι → ℝ) : ℝ := max 0 (minOnWithOne S u - maxOnWithZero (s \ S) u)

omit [Fintype ι] in
theorem sum_powerset_cubeletVertexWeight_eq_one [DecidableEq ι] (u : ι → ℝ) (s : Finset ι) (hu : ∀ l ∈ s, 0 ≤ u l ∧ u l ≤ 1) :
    ∑ S ∈ s.powerset, cubeletVertexWeight s S u = 1 := by
  induction s using Finset.induction_on_max_value u with
  | empty => simp [cubeletVertexWeight]
  | insert a s ha hmax ih =>
    have hu' : ∀ l ∈ s, 0 ≤ u l ∧ u l ≤ 1 := fun l hl => hu l (Finset.mem_insert_of_mem hl)
    have hM0 : 0 ≤ u a := (hu a (Finset.mem_insert_self a s)).1
    have hM1 : u a ≤ 1 := (hu a (Finset.mem_insert_self a s)).2
    have hMs : maxOnWithZero s u ≤ u a := maxOnWithZero_le hM0 hmax
    rw [Finset.sum_powerset_insert ha]
    · have h1 : ∑ S ∈ s.powerset, cubeletVertexWeight (insert a s) S u = 1 - u a := by
        rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset s)]
        have hrest : ∑ S ∈ s.powerset.erase ∅, cubeletVertexWeight (insert a s) S u = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          obtain ⟨hS0, hSs⟩ := Finset.mem_erase.mp hS
          rw [Finset.mem_powerset] at hSs
          obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          unfold cubeletVertexWeight
          apply max_eq_left
          have h2 : a ∈ insert a s \ S := by
            rw [Finset.mem_sdiff]; exact ⟨Finset.mem_insert_self a s, fun h => ha (hSs h)⟩
          have := minOnWithOne_le hl u
          have := le_maxOnWithZero h2 u
          have := hmax l (hSs hl)
          linarith
        rw [hrest, zero_add]
        unfold cubeletVertexWeight
        rw [minOnWithOne_empty, Finset.sdiff_empty, maxOnWithZero_insert ha, max_eq_left hMs,
          max_eq_right (by linarith)]
      have h2 : ∑ S ∈ s.powerset, cubeletVertexWeight (insert a s) (insert a S) u = u a := by
        have key : ∀ S ∈ s.powerset, cubeletVertexWeight (insert a s) (insert a S) u =
            cubeletVertexWeight s S u + (if S = ∅ then u a - 1 else 0) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          have haS : a ∉ S := fun h => ha (hS h)
          have hsd : insert a s \ insert a S = s \ S := by
            ext l
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h | h, h'⟩
              · exact absurd (Or.inl h) h'
              · exact ⟨h, fun h'' => h' (Or.inr h'')⟩
            · rintro ⟨h, h'⟩
              exact ⟨Or.inr h, fun h'' => h''.elim (fun e => ha (e ▸ h)) h'⟩
          unfold cubeletVertexWeight
          rw [hsd, minOnWithOne_insert haS]
          by_cases hS0 : S = ∅
          · subst hS0
            rw [if_pos rfl, minOnWithOne_empty, Finset.sdiff_empty, min_eq_left hM1,
              max_eq_right (by linarith [hMs]), max_eq_right (by linarith [maxOnWithZero_le zero_le_one fun l hl => (hu' l hl).2 ])]
            ring
          · rw [if_neg hS0, add_zero]
            obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
            rw [min_eq_right ((minOnWithOne_le hl u).trans (hmax l (hS hl)))]
        rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih hu', Finset.sum_ite_eq']
        simp
      rw [h1, h2]; ring

end

section

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma le_minOnWithOne {S : Finset ι} {u : ι → ℝ} {r : ℝ} (hr : r ≤ 1) (h : ∀ l ∈ S, r ≤ u l) :
    r ≤ minOnWithOne S u := by
  unfold minOnWithOne; exact (Finset.le_fold_min r).mpr ⟨hr, h⟩

def cubeletCorner (c : ι → ℤ) (S : Finset ι) : ι → ℤ := fun l => c l + if l ∈ S then 1 else 0

omit [Fintype ι] in
lemma cubeletCorner_apply_of_mem {c : ι → ℤ} {S : Finset ι} {l : ι} (h : l ∈ S) : cubeletCorner c S l = c l + 1 := by
  simp [cubeletCorner, h]

omit [Fintype ι] in
lemma cubeletCorner_apply_of_not_mem {c : ι → ℤ} {S : Finset ι} {l : ι} (h : l ∉ S) : cubeletCorner c S l = c l := by
  simp [cubeletCorner, h]

omit [Fintype ι] in
lemma cubeletCorner_injective (c : ι → ℤ) : Function.Injective (cubeletCorner c) := by
  intro S T h
  ext l
  have hl := congrFun h l
  by_cases hS : l ∈ S <;> by_cases hT : l ∈ T <;>
    simp [cubeletCorner_apply_of_mem, cubeletCorner_apply_of_not_mem, hS, hT] at hl ⊢

lemma maxWithZero_sub_cubeletCorner (c : ι → ℤ) (S : Finset ι) (z : ι → ℝ)
    (hz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) :
    maxWithZero (fun l => z l - cubeletCorner c S l) = maxOnWithZero (univ \ S) (fun l => z l - c l) := by
  apply le_antisymm
  · refine maxWithZero_le (maxOnWithZero_nonneg _ _) fun l => ?_
    by_cases hl : l ∈ S
    · rw [cubeletCorner_apply_of_mem hl]; push_cast
      linarith [(hz l).2, maxOnWithZero_nonneg (univ \ S) (fun l => z l - c l)]
    · rw [cubeletCorner_apply_of_not_mem hl]
      exact le_maxOnWithZero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩) (fun l => z l - c l)
  · refine maxOnWithZero_le (maxWithZero_nonneg _) fun l hl => ?_
    have hl' : l ∉ S := (Finset.mem_sdiff.mp hl).2
    have := le_maxWithZero (fun l => z l - cubeletCorner c S l) l
    simp only [cubeletCorner_apply_of_not_mem hl'] at this
    exact this

lemma maxWithZero_cubeletCorner_sub (c : ι → ℤ) (S : Finset ι) (z : ι → ℝ)
    (hz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) :
    maxWithZero (fun l => (cubeletCorner c S l : ℝ) - z l) = 1 - minOnWithOne S (fun l => z l - c l) := by
  apply le_antisymm
  · refine maxWithZero_le (by linarith [minOnWithOne_le_one S (fun l => z l - c l)]) fun l => ?_
    by_cases hl : l ∈ S
    · rw [cubeletCorner_apply_of_mem hl]; push_cast
      linarith [minOnWithOne_le hl (fun l => z l - c l)]
    · rw [cubeletCorner_apply_of_not_mem hl]
      linarith [(hz l).1, minOnWithOne_le_one S (fun l => z l - c l)]
  · have key : 1 - maxWithZero (fun l => (cubeletCorner c S l : ℝ) - z l) ≤ minOnWithOne S (fun l => z l - c l) := by
      refine le_minOnWithOne (by linarith [maxWithZero_nonneg (fun l => (cubeletCorner c S l : ℝ) - z l)]) fun l hl => ?_
      have := le_maxWithZero (fun l => (cubeletCorner c S l : ℝ) - z l) l
      simp only [cubeletCorner_apply_of_mem hl, Int.cast_add, Int.cast_one] at this
      linarith
    linarith

theorem vertexWeight_cubeletCorner (c : ι → ℤ) (S : Finset ι) (z : ι → ℝ)
    (hz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) :
    vertexWeight (cubeletCorner c S) z = cubeletVertexWeight univ S (fun l => z l - c l) := by
  unfold vertexWeight cubeletVertexWeight
  rw [maxWithZero_sub_cubeletCorner c S z hz, maxWithZero_cubeletCorner_sub c S z hz]
  congr 1; ring

lemma exists_eq_cubeletCorner_or_exists_apply_far (v c : ι → ℤ) :
    (∃ S : Finset ι, v = cubeletCorner c S) ∨ ∃ l, v l ≤ c l - 1 ∨ c l + 2 ≤ v l := by
  by_cases h : ∀ l, c l ≤ v l ∧ v l ≤ c l + 1
  · left
    refine ⟨(Finset.univ : Finset ι).filter (fun l => v l = c l + 1), funext fun l => ?_⟩
    by_cases hl : v l = c l + 1
    · rw [cubeletCorner_apply_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩), hl]
    · have hl' : l ∉ (Finset.univ : Finset ι).filter (fun l => v l = c l + 1) :=
        fun h' => hl (Finset.mem_filter.mp h').2
      rw [cubeletCorner_apply_of_not_mem hl']
      have := h l; omega
  · right
    push Not at h
    obtain ⟨l, hl⟩ := h
    refine ⟨l, ?_⟩
    by_cases h' : c l ≤ v l
    · have := hl h'; omega
    · omega

omit [DecidableEq ι] in
theorem vertexWeight_eq_zero_of_apply_far {v c : ι → ℤ} {l : ι} (hv : v l ≤ c l - 1 ∨ c l + 2 ≤ v l)
    {z : ι → ℝ} (hz : (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) : vertexWeight v z = 0 := by
  apply vertexWeight_eq_zero_of_one_le_abs (l := l)
  rcases hv with hv | hv
  · have hv' : (v l : ℝ) ≤ c l - 1 := by exact_mod_cast hv
    rw [le_abs]; left; linarith [hz.1]
  · have hv' : (c l : ℝ) + 2 ≤ v l := by exact_mod_cast hv
    rw [le_abs]; right; linarith [hz.2]

theorem vertexWeight_eq_zero_of_ne_cubeletCorner {v c : ι → ℤ} (hv : ∀ S : Finset ι, v ≠ cubeletCorner c S)
    {z : ι → ℝ} (hz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) : vertexWeight v z = 0 := by
  rcases exists_eq_cubeletCorner_or_exists_apply_far v c with ⟨S, hS⟩ | ⟨l, hl⟩
  · exact absurd hS (hv S)
  · exact vertexWeight_eq_zero_of_apply_far hl (hz l)

def latticeBox (N : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) (N + 1)

lemma cubeletCorner_mem_latticeBox {N : ℕ} {c : ι → ℤ} (hc : ∀ l, 0 ≤ c l ∧ c l ≤ N) (S : Finset ι) :
    cubeletCorner c S ∈ latticeBox N := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro l
  rw [Finset.mem_Icc]
  have := hc l
  by_cases hl : l ∈ S
  · rw [cubeletCorner_apply_of_mem hl]; omega
  · rw [cubeletCorner_apply_of_not_mem hl]; omega

theorem sum_vertexWeight_cubeletCorner (c : ι → ℤ) (z : ι → ℝ) (hz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1) :
    ∑ S ∈ (univ : Finset ι).powerset, vertexWeight (cubeletCorner c S) z = 1 := by
  rw [Finset.sum_congr rfl fun S _ => vertexWeight_cubeletCorner c S z hz]
  exact sum_powerset_cubeletVertexWeight_eq_one _ _ fun l _ => ⟨by linarith [(hz l).1], by linarith [(hz l).2]⟩

theorem sum_vertexWeight_latticeBox (N : ℕ) (z : ι → ℝ) (hz : ∀ l, 0 ≤ z l ∧ z l ≤ N) :
    ∑ v ∈ latticeBox N, vertexWeight v z = 1 := by
  let c : ι → ℤ := fun l => ⌊z l⌋
  have hcz : ∀ l, (c l : ℝ) ≤ z l ∧ z l ≤ c l + 1 := fun l =>
    ⟨Int.floor_le _, (Int.lt_floor_add_one (z l)).le⟩
  have hc : ∀ l, 0 ≤ c l ∧ c l ≤ N := fun l =>
    ⟨Int.floor_nonneg.mpr (hz l).1, Int.floor_le_iff.mpr (by push_cast; linarith [(hz l).2])⟩
  have himg : (univ : Finset ι).powerset.image (cubeletCorner c) ⊆ latticeBox N := by
    intro v hv
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hv
    exact cubeletCorner_mem_latticeBox hc S
  rw [← Finset.sum_subset himg, Finset.sum_image fun S _ T _ h => cubeletCorner_injective c h,
    sum_vertexWeight_cubeletCorner c z hcz]
  intro v _ hv
  refine vertexWeight_eq_zero_of_ne_cubeletCorner (fun S hS => hv ?_) hcz
  exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr (Finset.subset_univ S), hS.symm⟩

end

section

variable [DecidableEq ι]

lemma exists_linear_eq_minOnWithOne (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) (S : Finset ι) :
    ∃ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), ∀ z ∈ cubeletSimplex c σ, minOnWithOne S (fun l => z l - c l) = L z + r := by
  let S' : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun j => σ j ∈ S
  have hmem : ∀ l, l ∈ S → σ.symm l ∈ S' := fun l hl =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hl⟩
  by_cases hS : S'.Nonempty
  · let jM := S'.max' hS
    have hjM : σ jM ∈ S := (Finset.mem_filter.mp (S'.max'_mem hS)).2
    refine ⟨LinearMap.proj (σ jM), -c (σ jM), fun z hz => ?_⟩
    rw [LinearMap.proj_apply]
    apply le_antisymm
    · have := minOnWithOne_le hjM (fun l => z l - c l)
      linarith
    · refine le_minOnWithOne (by linarith [(hz.1 (σ jM)).2]) fun l hl => ?_
      have := hz.2 (σ.symm l) jM (S'.le_max' _ (hmem l hl))
      simp only [Equiv.apply_symm_apply] at this
      linarith
  · refine ⟨0, 1, fun z hz => ?_⟩
    have hS0 : S = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
      have := hmem l hl
      rw [hS] at this
      simp at this
    subst hS0
    simp

lemma exists_linear_eq_maxOnWithZero (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) (T : Finset ι) :
    ∃ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), ∀ z ∈ cubeletSimplex c σ, maxOnWithZero T (fun l => z l - c l) = L z + r := by
  let T' : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun j => σ j ∈ T
  have hmem : ∀ l, l ∈ T → σ.symm l ∈ T' := fun l hl =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hl⟩
  by_cases hT : T'.Nonempty
  · let jm := T'.min' hT
    have hjm : σ jm ∈ T := (Finset.mem_filter.mp (T'.min'_mem hT)).2
    refine ⟨LinearMap.proj (σ jm), -c (σ jm), fun z hz => ?_⟩
    rw [LinearMap.proj_apply]
    apply le_antisymm
    · refine maxOnWithZero_le (by linarith [(hz.1 (σ jm)).1]) fun l hl => ?_
      have := hz.2 jm (σ.symm l) (T'.min'_le _ (hmem l hl))
      simp only [Equiv.apply_symm_apply] at this
      linarith
    · have := le_maxOnWithZero hjm (fun l => z l - c l)
      linarith
  · refine ⟨0, 0, fun z hz => ?_⟩
    have hT0 : T = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
      have := hmem l hl
      rw [hT] at this
      simp at this
    subst hT0
    simp

lemma maxOnWithZero_le_minOnWithOne_of_downClosed (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) (S : Finset ι)
    (hS : ∀ j j', j ≤ j' → σ j' ∈ S → σ j ∈ S) (z : ι → ℝ) (hz : z ∈ cubeletSimplex c σ) :
    maxOnWithZero (univ \ S) (fun l => z l - c l) ≤ minOnWithOne S (fun l => z l - c l) := by
  refine le_minOnWithOne (maxOnWithZero_le zero_le_one fun l _ => by linarith [(hz.1 l).2]) fun l hl => ?_
  refine maxOnWithZero_le (by linarith [(hz.1 l).1]) fun l' hl' => ?_
  have hl'S : l' ∉ S := (Finset.mem_sdiff.mp hl').2
  have hle : σ.symm l ≤ σ.symm l' := by
    by_contra h
    refine hl'S ?_
    have := hS (σ.symm l') (σ.symm l) (not_le.mp h).le (by simpa using hl)
    simpa using this
  have := hz.2 _ _ hle
  simpa using this

lemma cubeletVertexWeight_eq_zero_of_not_downClosed (c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) (S : Finset ι)
    {j j' : Fin (Fintype.card ι)} (hjj' : j ≤ j') (hj' : σ j' ∈ S) (hj : σ j ∉ S)
    (z : ι → ℝ) (hz : z ∈ cubeletSimplex c σ) : cubeletVertexWeight univ S (fun l => z l - c l) = 0 := by
  unfold cubeletVertexWeight
  apply max_eq_left
  have h1 := minOnWithOne_le hj' (fun l => z l - c l)
  have h2 := le_maxOnWithZero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩) (fun l => z l - c l)
  have h3 := hz.2 j j' hjj'
  linarith

theorem exists_affine_eq_vertexWeight (v c : ι → ℤ) (σ : Fin (Fintype.card ι) ≃ ι) :
    ∃ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), ∀ z ∈ cubeletSimplex c σ, vertexWeight v z = L z + r := by
  rcases exists_eq_cubeletCorner_or_exists_apply_far v c with ⟨S, rfl⟩ | ⟨l, hl⟩
  · by_cases hS : ∀ j j' : Fin (Fintype.card ι), j ≤ j' → σ j' ∈ S → σ j ∈ S
    · obtain ⟨L₁, r₁, h₁⟩ := exists_linear_eq_minOnWithOne c σ S
      obtain ⟨L₂, r₂, h₂⟩ := exists_linear_eq_maxOnWithZero c σ (univ \ S)
      refine ⟨L₁ - L₂, r₁ - r₂, fun z hz => ?_⟩
      rw [vertexWeight_cubeletCorner c S z hz.1, cubeletVertexWeight,
        max_eq_right (sub_nonneg.mpr (maxOnWithZero_le_minOnWithOne_of_downClosed c σ S hS z hz)),
        h₁ z hz, h₂ z hz, LinearMap.sub_apply]
      ring
    · push Not at hS
      obtain ⟨j, j', hjj', hj', hj⟩ := hS
      refine ⟨0, 0, fun z hz => ?_⟩
      rw [vertexWeight_cubeletCorner c S z hz.1, cubeletVertexWeight_eq_zero_of_not_downClosed c σ S hjj' hj' hj z hz]
      simp
  · refine ⟨0, 0, fun z hz => ?_⟩
    rw [vertexWeight_eq_zero_of_apply_far hl (hz.1 l)]
    simp

end

section

variable [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def piecewiseLinearInterpolant (N : ℕ) (F : (ι → ℤ) → E) (x : ι → ℝ) : E :=
  ∑ v ∈ latticeBox N, vertexWeight v ((N : ℝ) • x) • F v

omit [Fintype ι] [DecidableEq ι] in
lemma natCast_smul_apply (N : ℕ) (x : ι → ℝ) (l : ι) : ((N : ℝ) • x) l = N * x l := rfl

lemma continuous_piecewiseLinearInterpolant (N : ℕ) (F : (ι → ℤ) → E) : Continuous (piecewiseLinearInterpolant N F) := by
  unfold piecewiseLinearInterpolant
  refine continuous_finset_sum _ fun v _ => ?_
  have h1 : Continuous fun x : ι → ℝ => (N : ℝ) • x := by fun_prop
  have h2 : Continuous fun x : ι → ℝ => vertexWeight v ((N : ℝ) • x) :=
    (continuous_vertexWeight v).comp h1
  have h3 : Continuous fun _ : ι → ℝ => F v := continuous_const
  exact h2.smul h3

theorem piecewiseLinearInterpolant_affine_on_cubeletSimplex (N : ℕ) (F : (ι → ℤ) → E) (c : ι → ℤ)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    ∃ (L : (ι → ℝ) →ₗ[ℝ] E) (e₀ : E), ∀ x : ι → ℝ, (N : ℝ) • x ∈ cubeletSimplex c σ →
      piecewiseLinearInterpolant N F x = L x + e₀ := by
  choose L r hLr using fun v : ι → ℤ => exists_affine_eq_vertexWeight v c σ
  refine ⟨∑ v ∈ latticeBox N, ((N : ℝ) • L v).smulRight (F v), ∑ v ∈ latticeBox N, r v • F v,
    fun x hx => ?_⟩
  rw [piecewiseLinearInterpolant, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hLr v _ hx, map_smul, LinearMap.smulRight_apply, LinearMap.smul_apply, add_smul]

theorem norm_piecewiseLinearInterpolant_sub_le (N : ℕ) (F : (ι → ℤ) → E) {x : ι → ℝ} (hx : ∀ l, 0 ≤ x l ∧ x l ≤ 1)
    (y₀ : E) {ε : ℝ}
    (hF : ∀ v ∈ latticeBox N, vertexWeight v ((N : ℝ) • x) ≠ 0 → ‖F v - y₀‖ ≤ ε) :
    ‖piecewiseLinearInterpolant N F x - y₀‖ ≤ ε := by
  have hNx : ∀ l, 0 ≤ ((N : ℝ) • x) l ∧ ((N : ℝ) • x) l ≤ N := fun l => by
    rw [natCast_smul_apply]
    exact ⟨mul_nonneg N.cast_nonneg (hx l).1, mul_le_of_le_one_right N.cast_nonneg (hx l).2⟩
  have hsum := sum_vertexWeight_latticeBox N ((N : ℝ) • x) hNx
  have hy₀ : y₀ = ∑ v ∈ latticeBox N, vertexWeight v ((N : ℝ) • x) • y₀ := by
    rw [← Finset.sum_smul, hsum, one_smul]
  rw [hy₀, piecewiseLinearInterpolant, ← Finset.sum_sub_distrib]
  calc ‖∑ v ∈ latticeBox N, (vertexWeight v ((N : ℝ) • x) • F v - vertexWeight v ((N : ℝ) • x) • y₀)‖
      ≤ ∑ v ∈ latticeBox N, ‖vertexWeight v ((N : ℝ) • x) • F v - vertexWeight v ((N : ℝ) • x) • y₀‖ :=
        norm_sum_le _ _
    _ ≤ ∑ v ∈ latticeBox N, vertexWeight v ((N : ℝ) • x) * ε := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (vertexWeight_nonneg _ _)]
        by_cases h0 : vertexWeight v ((N : ℝ) • x) = 0
        · rw [h0]; simp
        · exact mul_le_mul_of_nonneg_left (hF v hv h0) (vertexWeight_nonneg _ _)
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

omit [DecidableEq ι] in
theorem abs_sub_div_lt_of_vertexWeight_ne_zero {N : ℕ} (hN : 0 < N) {v : ι → ℤ} {x : ι → ℝ}
    (h : vertexWeight v ((N : ℝ) • x) ≠ 0) (l : ι) : |x l - v l / N| < 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := abs_sub_lt_one_of_vertexWeight_ne_zero h l
  rw [natCast_smul_apply] at h1
  have : x l - v l / N = (N * x l - v l) / N := by field_simp
  rw [this, abs_div, abs_of_pos hN']
  exact (div_lt_div_iff_of_pos_right hN').mpr h1

end

end CubeTriangulation

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
