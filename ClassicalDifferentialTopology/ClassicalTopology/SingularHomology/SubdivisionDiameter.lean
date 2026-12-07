import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSubdivision
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Metric

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex AffineSingularSimplices LinearChain
open scoped Simplicial

section

variable {α β M N : Type*} [AddCommGroup M] [AddCommGroup N]

def ForallMemSupport (P : α → Prop) (c : α →₀ M) : Prop := ∀ a ∈ c.support, P a

variable {P P' : α → Prop} {Q : β → Prop}

lemma ForallMemSupport.mono (h : ∀ a, P a → P' a) {c : α →₀ M} (hc : ForallMemSupport P c) : ForallMemSupport P' c :=
  fun a ha => h a (hc a ha)

@[simp] lemma forallMemSupport_zero : ForallMemSupport P (0 : α →₀ M) := by simp [ForallMemSupport]

lemma forallMemSupport_single {a : α} {m : M} (h : P a) : ForallMemSupport P (Finsupp.single a m) := by
  classical
  intro b hb
  rw [Finsupp.mem_support_single] at hb
  exact hb.1 ▸ h

lemma ForallMemSupport.add {c d : α →₀ M} (hc : ForallMemSupport P c) (hd : ForallMemSupport P d) : ForallMemSupport P (c + d) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
  exacts [hc a h, hd a h]

lemma ForallMemSupport.zsmul {c : α →₀ M} (hc : ForallMemSupport P c) (k : ℤ) : ForallMemSupport P (k • c) :=
  fun a ha => hc a (Finsupp.support_smul ha)

lemma ForallMemSupport.sum {ι : Type*} (s : Finset ι) {c : ι → α →₀ M} (hc : ∀ i ∈ s, ForallMemSupport P (c i)) :
    ForallMemSupport P (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i (Finset.mem_insert_self i s)).add (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

lemma ForallMemSupport.mapDomain {c : α →₀ M} (hc : ForallMemSupport P c) (g : α → β)
    (hg : ∀ a, P a → Q (g a)) : ForallMemSupport Q (Finsupp.mapDomain g c) := by
  classical
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  exact hg a (hc a ha)

lemma ForallMemSupport.of_linearMap (φ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (hφ : ∀ a, P a → ForallMemSupport Q (φ (Finsupp.single a 1)))
    {c : α →₀ ℤ} (hc : ForallMemSupport P c) : ForallMemSupport Q (φ c) := by
  classical
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine ForallMemSupport.sum _ fun a ha => ?_
  rw [← Finsupp.smul_single_one a (c a), map_zsmul]
  exact (hφ a (hc a ha)).zsmul _

lemma ForallMemSupport.map_single_of_map_single_one (φ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) {a : α}
    (hφ : ForallMemSupport Q (φ (Finsupp.single a 1))) (k : ℤ) : ForallMemSupport Q (φ (Finsupp.single a k)) := by
  rw [← Finsupp.smul_single_one a k, map_zsmul]
  exact hφ.zsmul _

end

namespace LinearChain

variable {m n : ℕ}

def subdivisionTuples (m : ℕ) : (n : ℕ) → VertexTuple m n → Set (VertexTuple m n) := fun n =>
  Nat.rec (motive := fun n => VertexTuple m n → Set (VertexTuple m n)) (fun w => {w})
    (fun n Subn w => ⋃ i : Fin (n + 2),
      (fun u : VertexTuple m n => (Fin.cons (barycenter w) u : VertexTuple m (n + 1))) '' Subn (w ∘ Fin.succAbove i)) n

@[simp] lemma subdivisionTuples_zero (w : VertexTuple m 0) : subdivisionTuples m 0 w = {w} := rfl

lemma subdivisionTuples_succ (w : VertexTuple m (n + 1)) : subdivisionTuples m (n + 1) w = ⋃ i : Fin (n + 2),
    (fun u : VertexTuple m n => (Fin.cons (barycenter w) u : VertexTuple m (n + 1))) '' subdivisionTuples m n (w ∘ Fin.succAbove i) :=
  rfl

lemma mem_subdivisionTuples_succ {w : VertexTuple m (n + 1)} {u : VertexTuple m (n + 1)} :
    u ∈ subdivisionTuples m (n + 1) w ↔ ∃ i : Fin (n + 2), ∃ u' ∈ subdivisionTuples m n (w ∘ Fin.succAbove i),
      u = Fin.cons (barycenter w) u' := by
  rw [subdivisionTuples_succ, Set.mem_iUnion]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨i, u', h, rfl⟩; exact ⟨i, u', h, rfl⟩
  · rintro ⟨i, u', h, rfl⟩; exact ⟨i, u', h, rfl⟩

def iteratedSubdivisionTuples (m n : ℕ) : ℕ → VertexTuple m n → Set (VertexTuple m n) := fun k =>
  Nat.rec (fun w => {w}) (fun _ S w => ⋃ u ∈ S w, subdivisionTuples m n u) k

@[simp] lemma iteratedSubdivisionTuples_zero (w : VertexTuple m n) : iteratedSubdivisionTuples m n 0 w = {w} := rfl

lemma iteratedSubdivisionTuples_succ (k : ℕ) (w : VertexTuple m n) : iteratedSubdivisionTuples m n (k + 1) w = ⋃ u ∈ iteratedSubdivisionTuples m n k w, subdivisionTuples m n u :=
  rfl

lemma mem_iteratedSubdivisionTuples_succ {k : ℕ} {w u : VertexTuple m n} :
    u ∈ iteratedSubdivisionTuples m n (k + 1) w ↔ ∃ u' ∈ iteratedSubdivisionTuples m n k w, u ∈ subdivisionTuples m n u' := by
  rw [iteratedSubdivisionTuples_succ]; simp

theorem forallMemSupport_mem_subdivisionTuples (n : ℕ) : ∀ (w : VertexTuple m n) (k : ℤ),
    ForallMemSupport (· ∈ subdivisionTuples m n w) (subdivision m n (Finsupp.single w k)) := by
  induction n with
  | zero => intro w k; rw [subdivision_zero, LinearMap.id_apply]; exact forallMemSupport_single rfl
  | succ n ih =>
    intro w k
    refine ForallMemSupport.map_single_of_map_single_one (subdivision m (n + 1)) ?_ k
    rw [subdivision_succ_single, linearBoundary_single, map_sum, map_sum]
    refine ForallMemSupport.sum _ fun i _ => ?_
    rw [map_zsmul, map_zsmul]
    refine ForallMemSupport.zsmul ?_ _
    rw [cone]
    exact (ih (w ∘ Fin.succAbove i) 1).mapDomain _ fun u hu => mem_subdivisionTuples_succ.mpr ⟨i, u, hu, rfl⟩

theorem ForallSupport.subdivision_mem_iteratedSubdivisionTuples_succ {k : ℕ} {w : VertexTuple m n} {c : LinearChain m n}
    (hc : ForallMemSupport (· ∈ iteratedSubdivisionTuples m n k w) c) : ForallMemSupport (· ∈ iteratedSubdivisionTuples m n (k + 1) w) (subdivision m n c) := by
  refine ForallMemSupport.of_linearMap (subdivision m n) (fun u hu => ?_) hc
  exact (forallMemSupport_mem_subdivisionTuples n u 1).mono fun u' hu' => mem_iteratedSubdivisionTuples_succ.mpr ⟨u, hu, hu'⟩

theorem forallMemSupport_mem_iteratedSubdivisionTuples (k : ℕ) (w : VertexTuple m n) :
    ForallMemSupport (· ∈ iteratedSubdivisionTuples m n k w) (((subdivision m n) ^ k) (Finsupp.single w 1)) := by
  induction k with
  | zero => exact forallMemSupport_single rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact ForallSupport.subdivision_mem_iteratedSubdivisionTuples_succ ih

def InHullWithDiamLE {n' : ℕ} (w : VertexTuple m n') (r : ℝ) (u : VertexTuple m n) : Prop :=
  (∀ j, (u j : Fin (m + 1) → ℝ) ∈ convexHull ℝ (vertexSet w)) ∧ diam (vertexSet u) ≤ r

lemma InHullWithDiamLE.mono {n' : ℕ} {w : VertexTuple m n'} {r r' : ℝ} (h : r ≤ r') {u : VertexTuple m n}
    (hw : InHullWithDiamLE w r u) : InHullWithDiamLE w r' u := ⟨hw.1, hw.2.trans h⟩

lemma InHullWithDiamLE.convexHull_subset {n' : ℕ} {w : VertexTuple m n'} {r : ℝ} {u : VertexTuple m n}
    (hw : InHullWithDiamLE w r u) : convexHull ℝ (vertexSet u) ⊆ convexHull ℝ (vertexSet w) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨j, rfl⟩
  exact hw.1 j

lemma InHullWithDiamLE.inHullWithDiamLE_trans {n' n'' : ℕ} {w : VertexTuple m n''} {w₁ : VertexTuple m n'} {r r₁ : ℝ} {u : VertexTuple m n}
    (h₁ : InHullWithDiamLE w r w₁) (h : InHullWithDiamLE w₁ r₁ u) : InHullWithDiamLE w r₁ u :=
  ⟨fun j => h₁.convexHull_subset (h.1 j), h.2⟩

lemma inHullWithDiamLE_self (w : VertexTuple m n) : InHullWithDiamLE w (diam (vertexSet w)) w :=
  ⟨fun j => coe_mem_convexHull_vertexSet w j, le_rfl⟩

lemma dist_cons_barycenter_le (w : VertexTuple m (n + 1)) (i : Fin (n + 2)) (u : VertexTuple m n)
    (hu : InHullWithDiamLE (w ∘ Fin.succAbove i) ((n : ℝ) / (n + 1) * diam (vertexSet (w ∘ Fin.succAbove i))) u)
    (a b : Fin (n + 2)) :
    dist ((Fin.cons (barycenter w) u : VertexTuple m (n + 1)) a : Fin (m + 1) → ℝ)
        ((Fin.cons (barycenter w) u : VertexTuple m (n + 1)) b) ≤
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w) := by
  have hsub := hu.convexHull_subset
  have hD : 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w) :=
    mul_nonneg (div_add_one_nonneg _) diam_nonneg
  have hbu : ∀ j : Fin (n + 1), dist (barycenter w : Fin (m + 1) → ℝ) (u j) ≤
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w) :=
    fun j => dist_barycenter_le_of_mem_convexHull_face w i (hsub (coe_mem_convexHull_vertexSet u j))
  have huu : ∀ j j' : Fin (n + 1), dist (u j : Fin (m + 1) → ℝ) (u j') ≤
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w) := fun j j' =>
    calc dist (u j : Fin (m + 1) → ℝ) (u j') ≤ diam (vertexSet u) := dist_coe_le_diam_vertexSet u j j'
      _ ≤ (n : ℝ) / (n + 1) * diam (vertexSet (w ∘ Fin.succAbove i)) := hu.2
      _ ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w) :=
          mul_le_mul (by simpa using div_add_one_le_div_add_one (Nat.le_succ n)) (diam_vertexSet_succAbove_le w i)
            diam_nonneg (div_add_one_nonneg _)
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rw [dist_self]; exact hD
    | succ b => rw [Fin.cons_zero, Fin.cons_succ]; exact hbu b
  | succ a =>
    induction b using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_succ, dist_comm]; exact hbu a
    | succ b => rw [Fin.cons_succ, Fin.cons_succ]; exact huu a b

lemma inHullWithDiamLE_cons (w : VertexTuple m (n + 1)) (i : Fin (n + 2)) (u : VertexTuple m n)
    (hu : InHullWithDiamLE (w ∘ Fin.succAbove i) ((n : ℝ) / (n + 1) * diam (vertexSet (w ∘ Fin.succAbove i))) u) :
    InHullWithDiamLE w (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet w))
      (Fin.cons (barycenter w) u : VertexTuple m (n + 1)) := by
  have hsub := hu.convexHull_subset
  refine ⟨fun j => ?_, ?_⟩
  · induction j using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact barycenter_mem_convexHull w
    | succ j =>
      rw [Fin.cons_succ]
      exact convexHull_vertexSet_comp_subset w _ (hsub (coe_mem_convexHull_vertexSet u j))
  · exact diam_vertexSet_le _ (mul_nonneg (div_add_one_nonneg _) diam_nonneg)
      (dist_cons_barycenter_le w i u hu)

theorem inHullWithDiamLE_of_mem_subdivisionTuples (n : ℕ) : ∀ (w u : VertexTuple m n), u ∈ subdivisionTuples m n w →
    InHullWithDiamLE w ((n : ℝ) / (n + 1) * diam (vertexSet w)) u := by
  induction n with
  | zero =>
    intro w u hu
    rw [subdivisionTuples_zero, Set.mem_singleton_iff] at hu
    subst hu
    refine ⟨fun j => coe_mem_convexHull_vertexSet u j, ?_⟩
    have : vertexSet u = {(u 0 : Fin (m + 1) → ℝ)} := by
      ext x
      simp only [vertexSet, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩; rw [Fin.eq_zero j]
      · rintro rfl; exact ⟨0, rfl⟩
    rw [this, diam_singleton]
    simp
  | succ n ih =>
    intro w u hu
    obtain ⟨i, u', hu', rfl⟩ := mem_subdivisionTuples_succ.mp hu
    exact inHullWithDiamLE_cons w i u' (ih _ _ hu')

theorem inHullWithDiamLE_of_mem_iteratedSubdivisionTuples (w : VertexTuple m n) (k : ℕ) : ∀ u ∈ iteratedSubdivisionTuples m n k w,
    InHullWithDiamLE w (((n : ℝ) / (n + 1)) ^ k * diam (vertexSet w)) u := by
  induction k with
  | zero => intro u hu; rw [iteratedSubdivisionTuples_zero, Set.mem_singleton_iff] at hu; subst hu; simpa using inHullWithDiamLE_self u
  | succ k ih =>
    intro u hu
    obtain ⟨u', hu', hu⟩ := mem_iteratedSubdivisionTuples_succ.mp hu
    have h1 := ih u' hu'
    have h2 := inHullWithDiamLE_of_mem_subdivisionTuples n u' u hu
    refine (h1.inHullWithDiamLE_trans h2).mono ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1.2 (div_add_one_nonneg _)

theorem exists_face_of_mem_iteratedSubdivisionTuples_face (k : ℕ) :
    ∀ (w : VertexTuple m (n + 1)) (i : Fin (n + 2)) (u : VertexTuple m n),
      u ∈ iteratedSubdivisionTuples m n k (w ∘ Fin.succAbove i) →
      ∃ w' ∈ iteratedSubdivisionTuples m (n + 1) k w, ∃ j : Fin (n + 2), u = w' ∘ Fin.succAbove j := by
  induction k with
  | zero =>
    intro w i u hu
    rw [iteratedSubdivisionTuples_zero, Set.mem_singleton_iff] at hu
    exact ⟨w, rfl, i, hu⟩
  | succ k ih =>
    intro w i u hu
    obtain ⟨u', hu', huu'⟩ := mem_iteratedSubdivisionTuples_succ.mp hu
    obtain ⟨w', hw', j, rfl⟩ := ih w i u' hu'
    refine ⟨Fin.cons (barycenter w') u, mem_iteratedSubdivisionTuples_succ.mpr ⟨w', hw', mem_subdivisionTuples_succ.mpr ⟨j, u, huu', rfl⟩⟩,
      0, ?_⟩
    funext l; simp

lemma subdivisionTuples_comp_map {m' : ℕ} (g : Fin (m + 1) → Fin (m' + 1)) (n : ℕ) :
    ∀ w : VertexTuple m n, subdivisionTuples m' n (stdSimplex.map g ∘ w) = (fun u => stdSimplex.map g ∘ u) '' subdivisionTuples m n w := by
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    ext u
    constructor
    · intro hu
      obtain ⟨i, u', hu', rfl⟩ := mem_subdivisionTuples_succ.mp hu
      have hcomp : (stdSimplex.map g ∘ w) ∘ Fin.succAbove i = stdSimplex.map g ∘ (w ∘ Fin.succAbove i) := rfl
      rw [hcomp, ih] at hu'
      obtain ⟨u'', hu'', rfl⟩ := hu'
      refine ⟨Fin.cons (barycenter w) u'', mem_subdivisionTuples_succ.mpr ⟨i, u'', hu'', rfl⟩, ?_⟩
      simp only
      rw [barycenter_comp_map, ← Fin.comp_cons]
    · rintro ⟨u₀, hu₀, rfl⟩
      obtain ⟨i, u', hu', rfl⟩ := mem_subdivisionTuples_succ.mp hu₀
      refine mem_subdivisionTuples_succ.mpr ⟨i, stdSimplex.map g ∘ u', ?_, ?_⟩
      · have hcomp : (stdSimplex.map g ∘ w) ∘ Fin.succAbove i = stdSimplex.map g ∘ (w ∘ Fin.succAbove i) := rfl
        rw [hcomp, ih]; exact ⟨u', hu', rfl⟩
      · simp only
        rw [barycenter_comp_map, ← Fin.comp_cons]

lemma iteratedSubdivisionTuples_comp_map {m' : ℕ} (g : Fin (m + 1) → Fin (m' + 1)) (k : ℕ) :
    ∀ w : VertexTuple m n, iteratedSubdivisionTuples m' n k (stdSimplex.map g ∘ w) = (fun u => stdSimplex.map g ∘ u) '' iteratedSubdivisionTuples m n k w := by
  induction k with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    ext u
    constructor
    · intro hu0
      obtain ⟨u', hu', hu⟩ := mem_iteratedSubdivisionTuples_succ.mp hu0
      rw [ih] at hu'
      obtain ⟨u'', hu'', rfl⟩ := hu'
      rw [subdivisionTuples_comp_map] at hu
      obtain ⟨u₃, hu₃, rfl⟩ := hu
      exact ⟨u₃, mem_iteratedSubdivisionTuples_succ.mpr ⟨u'', hu'', hu₃⟩, rfl⟩
    · rintro ⟨u₀, hu₀, rfl⟩
      obtain ⟨u', hu', hu''⟩ := mem_iteratedSubdivisionTuples_succ.mp hu₀
      refine mem_iteratedSubdivisionTuples_succ.mpr ⟨stdSimplex.map g ∘ u', ?_, ?_⟩
      · rw [ih]; exact ⟨u', hu', rfl⟩
      · rw [subdivisionTuples_comp_map]; exact ⟨u₀, hu'', rfl⟩

end LinearChain

section

variable {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) {n : ℕ}

def IsSmall {n : ℕ} (σ : Simplex X n) : Prop := ∃ j, Set.range σ.toContinuousMap ⊆ U j

def IsFine (σ : Simplex X n) (k : ℕ) : Prop :=
  ∀ u ∈ iteratedSubdivisionTuples n n k (standardVertexTuple n), ∃ j, ∀ p : stdSimplex ℝ (Fin (n + 1)),
    (p : Fin (n + 1) → ℝ) ∈ convexHull ℝ (vertexSet u) → σ.toContinuousMap p ∈ U j

variable {U}

lemma IsFine.succ {σ : Simplex X n} {k : ℕ} (h : IsFine U σ k) : IsFine U σ (k + 1) := by
  intro u hu
  obtain ⟨u', hu', huu'⟩ := mem_iteratedSubdivisionTuples_succ.mp hu
  obtain ⟨j, hj⟩ := h u' hu'
  exact ⟨j, fun p hp => hj p ((inHullWithDiamLE_of_mem_subdivisionTuples n u' u huu').convexHull_subset hp)⟩

lemma IsFine.mono {σ : Simplex X n} {k k' : ℕ} (h : IsFine U σ k) (hk : k ≤ k') : IsFine U σ k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma coe_mem_convexHull_standardVertexTuple (p : stdSimplex ℝ (Fin (n + 1))) :
    (p : Fin (n + 1) → ℝ) ∈ convexHull ℝ (vertexSet (standardVertexTuple n)) := by
  have := affineCombinationMap_mem_convexHull (standardVertexTuple n) p
  rwa [affineCombinationMap_vertex] at this

lemma isFine_zero_iff (σ : Simplex X n) : IsFine U σ 0 ↔ IsSmall U σ := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h (standardVertexTuple n) rfl
    exact ⟨j, by rintro _ ⟨p, rfl⟩; exact hj p (coe_mem_convexHull_standardVertexTuple p)⟩
  · rintro ⟨j, hj⟩ u hu
    exact ⟨j, fun p _ => hj ⟨p, rfl⟩⟩

lemma IsSmall.isFine {σ : Simplex X n} (h : IsSmall U σ) (k : ℕ) : IsFine U σ k :=
  ((isFine_zero_iff σ).mpr h).mono (Nat.zero_le k)

lemma vertexSet_comp_map {m m' n : ℕ} (g : Fin (m + 1) → Fin (m' + 1)) (u : VertexTuple m n) :
    vertexSet (stdSimplex.map g ∘ u) = FunOnFinite.linearMap ℝ ℝ g '' vertexSet u := by
  ext x
  simp only [vertexSet, Set.mem_range, Set.mem_image, Function.comp_apply, stdSimplex.map_coe]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

lemma stdSimplex_map_vertex {a b : ℕ} (g : Fin (a + 1) → Fin (b + 1)) (j : Fin (a + 1)) :
    stdSimplex.map (S := ℝ) g (stdSimplex.vertex j) = stdSimplex.vertex (g j) := by
  apply stdSimplex.ext
  change FunOnFinite.linearMap ℝ ℝ g (Pi.single j 1) = Pi.single (g j) 1
  rw [FunOnFinite.linearMap_piSingle]

lemma map_comp_standardVertexTuple {a b : ℕ} (g : Fin (a + 1) → Fin (b + 1)) :
    (stdSimplex.map g ∘ standardVertexTuple a : VertexTuple b a) = standardVertexTuple b ∘ g := by
  funext j
  exact stdSimplex_map_vertex g j

lemma IsFine.face {σ : Simplex X (n + 1)} {k : ℕ} (h : IsFine U σ k) (i : Fin (n + 2)) :
    IsFine U ((TopCat.toSSet.obj X).δ i σ) k := by
  intro u hu
  have hu' : (stdSimplex.map (Fin.succAbove i) ∘ u : VertexTuple (n + 1) n) ∈
      iteratedSubdivisionTuples (n + 1) n k (standardVertexTuple (n + 1) ∘ Fin.succAbove i) := by
    rw [← map_comp_standardVertexTuple (Fin.succAbove i), iteratedSubdivisionTuples_comp_map]
    exact ⟨u, hu, rfl⟩
  obtain ⟨w', hw', j, hj⟩ := exists_face_of_mem_iteratedSubdivisionTuples_face k (standardVertexTuple (n + 1)) i _ hu'
  obtain ⟨l, hl⟩ := h w' hw'
  refine ⟨l, fun p hp => ?_⟩
  rw [SimplicialObject.δ, Simplex.toContinuousMap_map]
  have hδ : (stdSimplex.map (⇑(SimplexCategory.δ i)) p : stdSimplex ℝ (Fin (n + 2))) =
      stdSimplex.map (Fin.succAbove i) p := rfl
  rw [hδ]
  apply hl
  have himg : ((stdSimplex.map (Fin.succAbove i) p : stdSimplex ℝ (Fin (n + 2))) : Fin (n + 2) → ℝ) ∈
      convexHull ℝ (vertexSet (stdSimplex.map (Fin.succAbove i) ∘ u)) := by
    rw [vertexSet_comp_map, ← LinearMap.image_convexHull]
    exact ⟨_, hp, rfl⟩
  rw [hj] at himg
  exact convexHull_vertexSet_comp_subset w' _ himg

lemma iteratedSubdivision_single (σ : Simplex X n) (k : ℕ) :
    iteratedSubdivision X k n (single σ) = pushforward σ.hom n (realization n n (((subdivision n n) ^ k) (Finsupp.single (standardVertexTuple n) 1))) := by
  induction k with
  | zero => rw [iteratedSubdivision_zero, LinearMap.id_apply, pow_zero, Module.End.one_apply, single_eq_pushforward_realization]
  | succ k ih =>
    rw [iteratedSubdivision_succ, LinearMap.comp_apply, ih, singularSubdivision, inducedOperator_pushforward_realization (isNaturalUnderPushforward_subdivision n), pow_succ',
      Module.End.mul_apply]

lemma range_toContinuousMap_app_affineSimplex (σ : Simplex X n) {m : ℕ} (u : VertexTuple n m) :
    Set.range (Simplex.toContinuousMap ((TopCat.toSSet.map σ.hom).app (op ⦋m⦌) (affineSimplex u))) =
      σ.toContinuousMap '' Set.range (affineCombinationMap u) := by
  ext x
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨affineCombinationMap u p, ⟨p, rfl⟩, by rw [Simplex.toContinuousMap_toSSet_map_apply, affineSimplex_toContinuousMap_apply]; rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, by rw [Simplex.toContinuousMap_toSSet_map_apply, affineSimplex_toContinuousMap_apply]; rfl⟩

theorem IsFine.forallMemSupport_isSmall_iteratedSubdivision {σ : Simplex X n} {k : ℕ} (h : IsFine U σ k) :
    ForallMemSupport (IsSmall U) (iteratedSubdivision X k n (single σ)) := by
  rw [iteratedSubdivision_single, realization, pushforward, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply]
  refine ((forallMemSupport_mem_iteratedSubdivisionTuples k (standardVertexTuple n)).mapDomain _ (Q := fun τ => IsSmall U
    ((TopCat.toSSet.map σ.hom).app (op ⦋n⦌) τ)) ?_).mapDomain _ fun τ hτ => hτ
  intro u hu
  obtain ⟨j, hj⟩ := h u hu
  refine ⟨j, ?_⟩
  rw [range_toContinuousMap_app_affineSimplex]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact hj _ (affineCombinationMap_mem_convexHull u p)

theorem exists_isFine (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ) (σ : Simplex X n) :
    ∃ k, IsFine U σ k := by
  obtain ⟨ε, hε, hL⟩ := σ.exists_pos_diam_lt_subset_preimage U hU hcov
  obtain ⟨k, hk⟩ := exists_pow_div_add_one_mul_lt n (diam (vertexSet (standardVertexTuple n))) hε
  refine ⟨k, fun u hu => ?_⟩
  have hdiam : diam (setOf fun p : stdSimplex ℝ (Fin (n + 1)) =>
      (p : Fin (n + 1) → ℝ) ∈ convexHull ℝ (vertexSet u)) < ε := by
    refine lt_of_le_of_lt ?_ hk
    refine le_trans ?_ (inHullWithDiamLE_of_mem_iteratedSubdivisionTuples (standardVertexTuple n) k u hu).2
    apply diam_le_of_forall_dist_le diam_nonneg
    intro p hp q hq
    rw [Subtype.dist_eq]
    exact dist_le_diam_of_mem_convexHull u hp hq
  obtain ⟨j, hj⟩ := hL _ hdiam
  exact ⟨j, fun p hp => hj hp⟩

variable (U)

def fineness (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ) (σ : Simplex X n) : ℕ :=
  @Nat.find (IsFine U σ) (Classical.decPred _) (exists_isFine hU hcov σ)

variable {U} (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ)

lemma isFine_fineness (σ : Simplex X n) : IsFine U σ (fineness U hU hcov σ) :=
  @Nat.find_spec (IsFine U σ) (Classical.decPred _) (exists_isFine hU hcov σ)

lemma fineness_le_of_isFine {σ : Simplex X n} {k : ℕ} (h : IsFine U σ k) : fineness U hU hcov σ ≤ k :=
  @Nat.find_min' (IsFine U σ) (Classical.decPred _) _ _ h

lemma isFine_of_fineness_le {σ : Simplex X n} {k : ℕ} (h : fineness U hU hcov σ ≤ k) : IsFine U σ k :=
  (isFine_fineness hU hcov σ).mono h

lemma fineness_face_le (σ : Simplex X (n + 1)) (i : Fin (n + 2)) :
    fineness U hU hcov ((TopCat.toSSet.obj X).δ i σ) ≤ fineness U hU hcov σ :=
  fineness_le_of_isFine hU hcov ((isFine_fineness hU hcov σ).face i)

lemma fineness_eq_zero_of_isSmall {σ : Simplex X n} (h : IsSmall U σ) : fineness U hU hcov σ = 0 :=
  Nat.le_zero.mp (fineness_le_of_isFine hU hcov (h.isFine 0))

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
