import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Set Metric

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace SingularSimplex

variable {n : ℕ}

lemma Simplex.toContinuousMap_toSSet_map_apply {X Y : TopCat.{w}} (g : X ⟶ Y) (σ : Simplex X n)
    (p : stdSimplex ℝ (Fin (n + 1))) :
    Simplex.toContinuousMap ((TopCat.toSSet.map g).app (op ⦋n⦌) σ) p = g (σ.toContinuousMap p) := by
  rfl

end SingularSimplex

namespace AffineSingularSimplices

open SingularSimplex

variable {m n k : ℕ}

def affineCombinationMap (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨∑ i, p i • (v i : Fin (m + 1) → ℝ),
    (convex_stdSimplex ℝ (Fin (m + 1))).sum_mem (fun i _ => stdSimplex.zero_le p i)
      (stdSimplex.sum_eq_one p)
      fun i _ => (v i).2⟩

@[simp] lemma affineCombinationMap_coe (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (n + 1))) :
    ⇑(affineCombinationMap v p) = ∑ i, p i • (v i : Fin (m + 1) → ℝ) := rfl

lemma continuous_affineCombinationMap (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    Continuous (affineCombinationMap v) := by
  refine Continuous.subtype_mk (continuous_finset_sum _ fun i _ => ?_) _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

lemma affineCombinationMap_map (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (f : Fin (k + 1) → Fin (n + 1)) (p : stdSimplex ℝ (Fin (k + 1))) :
    affineCombinationMap v (stdSimplex.map f p) = affineCombinationMap (v ∘ f) p := by
  apply stdSimplex.ext
  simp only [affineCombinationMap_coe, stdSimplex.map_coe, Function.comp_apply]
  classical
  simp_rw [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun j => p j • (v (f j) : Fin (m + 1) → ℝ))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.mp hi).2]

lemma affineCombinationMap_comp_map {m' : ℕ} (g : Fin (m + 1) → Fin (m' + 1))
    (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (p : stdSimplex ℝ (Fin (n + 1))) :
    affineCombinationMap (stdSimplex.map g ∘ v) p = stdSimplex.map g (affineCombinationMap v p) := by
  apply stdSimplex.ext
  simp [map_sum, map_smul]

@[simp] lemma affineCombinationMap_vertex (p : stdSimplex ℝ (Fin (n + 1))) :
    affineCombinationMap (fun i => stdSimplex.vertex i) p = p := by
  apply stdSimplex.ext
  simp only [affineCombinationMap_coe, stdSimplex.vertex_coe]
  exact (pi_eq_sum_univ' (p : Fin (n + 1) → ℝ)).symm

@[simp] lemma affineCombinationMap_const (x : stdSimplex ℝ (Fin (m + 1))) (p : stdSimplex ℝ (Fin (n + 1))) :
    affineCombinationMap (fun _ : Fin (n + 1) => x) p = x := by
  apply stdSimplex.ext
  simp [← Finset.sum_smul]

def barycenter (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  affineCombinationMap v stdSimplex.barycenter

lemma barycenter_eq_affineCombinationMap (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    barycenter v = affineCombinationMap v stdSimplex.barycenter := rfl

@[simp] lemma coe_barycenter (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    ⇑(barycenter v) = ((n : ℝ) + 1)⁻¹ • ∑ i, (v i : Fin (m + 1) → ℝ) := by
  simp only [barycenter, affineCombinationMap_coe, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).val i = _
  simp

lemma barycenter_comp_map {m' : ℕ} (g : Fin (m + 1) → Fin (m' + 1))
    (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    barycenter (stdSimplex.map g ∘ v) = stdSimplex.map g (barycenter v) :=
  affineCombinationMap_comp_map g v _

abbrev ModelSimplex (m : ℕ) : TopCat.{w} := SimplexCategory.toTop.{w}.obj ⦋m⦌

def affineSimplex (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    Simplex (ModelSimplex.{w} m) n :=
  Simplex.ofContinuousMap ⟨fun p => ULift.up (affineCombinationMap v p),
    continuous_uliftUp.comp (continuous_affineCombinationMap v)⟩

@[simp] lemma affineSimplex_toContinuousMap_apply (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (n + 1))) :
    (affineSimplex.{w} v).toContinuousMap p = ULift.up (affineCombinationMap v p) := by
  rw [affineSimplex, Simplex.toContinuousMap_ofContinuousMap]; rfl

lemma map_affineSimplex (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (f : ⦋k⦌ ⟶ ⦋n⦌) :
    (TopCat.toSSet.obj (ModelSimplex.{w} m)).map f.op (affineSimplex v) =
      affineSimplex (n := k) (v ∘ ⇑f) := by
  ext p : 2
  rw [Simplex.toContinuousMap_map, affineSimplex_toContinuousMap_apply, affineSimplex_toContinuousMap_apply]
  exact congrArg ULift.up (affineCombinationMap_map v _ p)

lemma face_affineSimplex (v : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (ModelSimplex.{w} m)).δ i (affineSimplex v) =
      affineSimplex (v ∘ Fin.succAbove i) := by
  rw [SimplicialObject.δ, map_affineSimplex]
  rfl

abbrev vertexSet (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) : Set (Fin (m + 1) → ℝ) :=
  Set.range fun i => (v i : Fin (m + 1) → ℝ)

section

variable (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))

lemma finite_vertexSet : (vertexSet v).Finite := Set.finite_range _

lemma isBounded_vertexSet : Bornology.IsBounded (vertexSet v) :=
  (finite_vertexSet v).isBounded

lemma isBounded_convexHull_vertexSet :
    Bornology.IsBounded (convexHull ℝ (vertexSet v)) :=
  isBounded_convexHull.mpr (isBounded_vertexSet v)

lemma coe_mem_vertexSet (i : Fin (n + 1)) : (v i : Fin (m + 1) → ℝ) ∈ vertexSet v :=
  Set.mem_range_self i

lemma coe_mem_convexHull_vertexSet (i : Fin (n + 1)) :
    (v i : Fin (m + 1) → ℝ) ∈ convexHull ℝ (vertexSet v) :=
  subset_convexHull ℝ _ (coe_mem_vertexSet v i)

lemma vertexSet_comp_subset (f : Fin (k + 1) → Fin (n + 1)) :
    vertexSet (v ∘ f) ⊆ vertexSet v := by
  rintro _ ⟨j, rfl⟩
  exact ⟨f j, rfl⟩

lemma convexHull_vertexSet_comp_subset (f : Fin (k + 1) → Fin (n + 1)) :
    convexHull ℝ (vertexSet (v ∘ f)) ⊆ convexHull ℝ (vertexSet v) :=
  convexHull_mono (vertexSet_comp_subset v f)

lemma affineCombinationMap_mem_convexHull (p : stdSimplex ℝ (Fin (n + 1))) :
    (affineCombinationMap v p : Fin (m + 1) → ℝ) ∈ convexHull ℝ (vertexSet v) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => stdSimplex.zero_le p i) (stdSimplex.sum_eq_one p)
    fun i _ => coe_mem_convexHull_vertexSet v i

lemma barycenter_mem_convexHull :
    (barycenter v : Fin (m + 1) → ℝ) ∈ convexHull ℝ (vertexSet v) :=
  affineCombinationMap_mem_convexHull v _

@[simp] lemma diam_convexHull_vertexSet :
    diam (convexHull ℝ (vertexSet v)) = diam (vertexSet v) :=
  convexHull_diam _

lemma dist_le_diam_of_mem_convexHull {x y : Fin (m + 1) → ℝ}
    (hx : x ∈ convexHull ℝ (vertexSet v)) (hy : y ∈ convexHull ℝ (vertexSet v)) :
    dist x y ≤ diam (vertexSet v) := by
  rw [← diam_convexHull_vertexSet]
  exact dist_le_diam_of_mem (isBounded_convexHull_vertexSet v) hx hy

lemma dist_coe_le_diam_vertexSet (i j : Fin (n + 1)) :
    dist (v i : Fin (m + 1) → ℝ) (v j) ≤ diam (vertexSet v) :=
  dist_le_diam_of_mem (isBounded_vertexSet v) (coe_mem_vertexSet v i)
    (coe_mem_vertexSet v j)

lemma diam_vertexSet_comp_le (f : Fin (k + 1) → Fin (n + 1)) :
    diam (vertexSet (v ∘ f)) ≤ diam (vertexSet v) :=
  diam_mono (vertexSet_comp_subset v f) (isBounded_vertexSet v)

lemma diam_vertexSet_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, dist (v i : Fin (m + 1) → ℝ) (v j) ≤ r) : diam (vertexSet v) ≤ r := by
  apply diam_le_of_forall_dist_le hr
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact h i j

lemma coe_barycenter_sub_coe (j : Fin (n + 1)) :
    (barycenter v : Fin (m + 1) → ℝ) - v j =
      ((n : ℝ) + 1)⁻¹ • ∑ i, ((v i : Fin (m + 1) → ℝ) - v j) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [coe_barycenter, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_succ, inv_mul_cancel₀ hn,
    one_smul]

lemma dist_barycenter_coe_le (j : Fin (n + 1)) :
    dist (barycenter v : Fin (m + 1) → ℝ) (v j) ≤ (n : ℝ) / (n + 1) * diam (vertexSet v) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dist_eq_norm, coe_barycenter_sub_coe, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
    div_eq_mul_inv, mul_comm (n : ℝ), mul_assoc]
  gcongr
  calc ‖∑ i, ((v i : Fin (m + 1) → ℝ) - v j)‖
      ≤ ∑ i, ‖(v i : Fin (m + 1) → ℝ) - v j‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.univ.erase j, ‖(v i : Fin (m + 1) → ℝ) - v j‖ := by
        rw [Finset.sum_erase _ (by simp)]
    _ ≤ ∑ i ∈ Finset.univ.erase j, diam (vertexSet v) :=
        Finset.sum_le_sum fun i _ => by rw [← dist_eq_norm]; exact dist_coe_le_diam_vertexSet v i j
    _ = (n : ℝ) * diam (vertexSet v) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]

theorem dist_barycenter_le_of_mem_convexHull {x : Fin (m + 1) → ℝ}
    (hx : x ∈ convexHull ℝ (vertexSet v)) :
    dist (barycenter v : Fin (m + 1) → ℝ) x ≤ (n : ℝ) / (n + 1) * diam (vertexSet v) := by
  have h : vertexSet v ⊆
      closedBall (barycenter v : Fin (m + 1) → ℝ) ((n : ℝ) / (n + 1) * diam (vertexSet v)) := by
    rintro _ ⟨j, rfl⟩
    rw [mem_closedBall, dist_comm]
    exact dist_barycenter_coe_le v j
  have := convexHull_min h (convex_closedBall _ _) hx
  rwa [mem_closedBall, dist_comm] at this

lemma div_add_one_le_div_add_one {a b : ℕ} (h : a ≤ b) : (a : ℝ) / (a + 1) ≤ (b : ℝ) / (b + 1) := by
  have ha : (0 : ℝ) < a + 1 := by positivity
  have hb : (0 : ℝ) < b + 1 := by positivity
  rw [div_le_div_iff₀ ha hb]
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  nlinarith

lemma div_add_one_nonneg (a : ℕ) : (0 : ℝ) ≤ (a : ℝ) / (a + 1) := by positivity

lemma div_add_one_lt_one (a : ℕ) : (a : ℝ) / (a + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  exact lt_add_one _

end

section

variable (v : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (i : Fin (n + 2))

theorem dist_barycenter_le_of_mem_convexHull_face {x : Fin (m + 1) → ℝ}
    (hx : x ∈ convexHull ℝ (vertexSet (v ∘ Fin.succAbove i))) :
    dist (barycenter v : Fin (m + 1) → ℝ) x ≤
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * diam (vertexSet v) :=
  dist_barycenter_le_of_mem_convexHull v (convexHull_vertexSet_comp_subset v _ hx)

theorem diam_vertexSet_succAbove_le : diam (vertexSet (v ∘ Fin.succAbove i)) ≤ diam (vertexSet v) :=
  diam_vertexSet_comp_le v _

end

theorem exists_pow_div_add_one_mul_lt (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ((n : ℝ) / (n + 1)) ^ k * D < ε := by
  rcases le_or_gt D 0 with hD | hD
  · exact ⟨0, by simpa using hD.trans_lt hε⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) (div_add_one_lt_one n)
    exact ⟨k, (lt_div_iff₀ hD).mp hk⟩

end AffineSingularSimplices

namespace SingularSimplex

variable {n : ℕ}

theorem Simplex.exists_pos_diam_lt_subset_preimage {X : TopCat.{w}} {ι : Type*} (σ : Simplex X n)
    (U : ι → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ⋃ j, U j = Set.univ) :
    ∃ ε > 0, ∀ A : Set (stdSimplex ℝ (Fin (n + 1))), diam A < ε →
      ∃ j, A ⊆ σ.toContinuousMap ⁻¹' U j := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Set.univ)
    (c := fun j => σ.toContinuousMap ⁻¹' U j) isCompact_univ
    (fun j => (hU j).preimage σ.toContinuousMap.continuous)
    (by rw [← Set.preimage_iUnion, hcover, Set.preimage_univ])
  refine ⟨δ, hδ, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain ⟨j, -⟩ := h (Classical.arbitrary _) (Set.mem_univ _)
    exact ⟨j, Set.empty_subset _⟩
  · obtain ⟨j, hj⟩ := h a (Set.mem_univ _)
    refine ⟨j, fun y hy => hj ?_⟩
    rw [mem_ball]
    exact (dist_le_diam_of_mem isBounded_of_compactSpace hy ha).trans_lt hA

end SingularSimplex

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
