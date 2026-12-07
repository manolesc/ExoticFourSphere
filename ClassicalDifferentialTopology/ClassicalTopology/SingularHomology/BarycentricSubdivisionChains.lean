import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.IntegerChainMaps
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.AffineCombinationMap

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex AffineSingularSimplices

namespace AffineSingularSimplices

variable {m n k : ℕ}

lemma affineCombinationMap_apply_vertex (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (i : Fin (n + 1)) :
    affineCombinationMap v (stdSimplex.vertex i) = v i := by
  apply stdSimplex.ext
  simp only [affineCombinationMap_coe, stdSimplex.vertex_coe]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma affineCombinationMap_comp_vertex (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    (affineCombinationMap v ∘ fun i => stdSimplex.vertex i) = v :=
  funext (affineCombinationMap_apply_vertex v)

lemma affineSimplex_injective : Function.Injective (affineSimplex.{w} (n := n) (m := m)) := by
  intro v w h
  funext i
  have := congrArg (fun σ : Simplex (ModelSimplex.{w} m) n => σ.toContinuousMap (stdSimplex.vertex i)) h
  simp only [affineSimplex_toContinuousMap_apply, affineCombinationMap_apply_vertex] at this
  exact congrArg ULift.down this

lemma affineCombinationMap_affineCombinationMap (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (w : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) (p : stdSimplex ℝ (Fin (k + 1))) :
    affineCombinationMap v (affineCombinationMap w p) = affineCombinationMap (affineCombinationMap v ∘ w) p := by
  apply stdSimplex.ext
  simp only [affineCombinationMap_coe, Function.comp_apply]
  simp_rw [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]

lemma barycenter_affineCombinationMap_comp (v : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (w : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) :
    barycenter (affineCombinationMap v ∘ w) = affineCombinationMap v (barycenter w) := by
  rw [barycenter_eq_affineCombinationMap, barycenter_eq_affineCombinationMap, affineCombinationMap_affineCombinationMap]

end AffineSingularSimplices

abbrev VertexTuple (m n : ℕ) : Type := Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))

abbrev LinearChain (m n : ℕ) : Type := VertexTuple m n →₀ ℤ

namespace LinearChain

variable {m m' n k : ℕ}

abbrev face (m n : ℕ) (i : Fin (n + 2)) : LinearChain m (n + 1) →ₗ[ℤ] LinearChain m n :=
  Finsupp.lmapDomain ℤ ℤ fun v : VertexTuple m (n + 1) => v ∘ Fin.succAbove i

def linearBoundary (m n : ℕ) : LinearChain m (n + 1) →ₗ[ℤ] LinearChain m n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face m n i

lemma linearBoundary_single (v : VertexTuple m (n + 1)) (c : ℤ) :
    linearBoundary m n (Finsupp.single v c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) c := by
  simp [linearBoundary, LinearMap.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

def realization (m n : ℕ) : LinearChain m n →ₗ[ℤ] Chain (ModelSimplex.{w} m) n :=
  Finsupp.lmapDomain ℤ ℤ affineSimplex.{w}

@[simp] lemma realization_single (v : VertexTuple m n) (c : ℤ) :
    realization.{w} m n (Finsupp.single v c) = Finsupp.single (affineSimplex v) c := by
  simp only [realization]; exact Finsupp.mapDomain_single

lemma realization_injective : Function.Injective (realization.{w} m n) :=
  Finsupp.mapDomain_injective affineSimplex_injective

lemma boundary_comp_realization (m n : ℕ) : boundary (ModelSimplex.{w} m) n ∘ₗ realization m (n + 1) = realization m n ∘ₗ linearBoundary m n := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, realization_single, boundary_single, linearBoundary_single,
    map_sum, map_zsmul, face_affineSimplex]

lemma boundary_realization (c : LinearChain m (n + 1)) : boundary (ModelSimplex.{w} m) n (realization m (n + 1) c) = realization m n (linearBoundary m n c) :=
  LinearMap.congr_fun (boundary_comp_realization m n) c

@[simp] lemma boundary_comp_boundary (m n : ℕ) : linearBoundary m n ∘ₗ linearBoundary m (n + 1) = 0 := by
  apply LinearMap.ext; intro c
  apply realization_injective.{0}
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, ← boundary_realization, boundary_boundary]

@[simp] lemma linearBoundary_linearBoundary (c : LinearChain m (n + 2)) : linearBoundary m n (linearBoundary m (n + 1) c) = 0 :=
  LinearMap.congr_fun (boundary_comp_boundary m n) c

def affinePushforward (u : VertexTuple m' m) (n : ℕ) : LinearChain m n →ₗ[ℤ] LinearChain m' n :=
  Finsupp.lmapDomain ℤ ℤ fun v : VertexTuple m n => affineCombinationMap u ∘ v

@[simp] lemma affinePushforward_single (u : VertexTuple m' m) (v : VertexTuple m n) (c : ℤ) :
    affinePushforward u n (Finsupp.single v c) = Finsupp.single (affineCombinationMap u ∘ v) c := by
  simp only [affinePushforward]; exact Finsupp.mapDomain_single

lemma boundary_comp_pushforward (u : VertexTuple m' m) (n : ℕ) :
    linearBoundary m' n ∘ₗ affinePushforward u (n + 1) = affinePushforward u n ∘ₗ linearBoundary m n := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, affinePushforward_single, linearBoundary_single, map_sum,
    map_zsmul]
  rfl

lemma pushforward_affineSimplex_comp_realization (u : VertexTuple m' m) (n : ℕ) :
    pushforward (affineSimplex.{w} u).hom n ∘ₗ realization m n = realization m' n ∘ₗ affinePushforward u n := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, realization_single, pushforward_single, affinePushforward_single]
  congr 1
  apply Simplex.ext; ext p
  rw [Simplex.toContinuousMap_toSSet_map_apply, affineSimplex_toContinuousMap_apply, affineSimplex_toContinuousMap_apply,
    ← affineCombinationMap_affineCombinationMap]
  rfl

lemma pushforward_affineSimplex_realization (u : VertexTuple m' m) (c : LinearChain m n) :
    pushforward (affineSimplex.{w} u).hom n (realization m n c) = realization m' n (affinePushforward u n c) :=
  LinearMap.congr_fun (pushforward_affineSimplex_comp_realization u n) c

def augmentation (m : ℕ) : LinearChain m 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => 1

@[simp] lemma augmentation_single (v : VertexTuple m 0) (c : ℤ) : augmentation m (Finsupp.single v c) = c := by
  simp [augmentation, Finsupp.linearCombination_single]

@[simp] lemma augmentation_comp_boundary (m : ℕ) : augmentation m ∘ₗ linearBoundary m 0 = 0 := by
  ext v : 2
  simp [linearBoundary_single, Fin.sum_univ_two]

def cone (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) : LinearChain m n →ₗ[ℤ] LinearChain m (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun v : VertexTuple m n => (Fin.cons b v : VertexTuple m (n + 1))

@[simp] lemma cone_single (b : stdSimplex ℝ (Fin (m + 1))) (v : VertexTuple m n) (c : ℤ) :
    cone b n (Finsupp.single v c) = Finsupp.single (Fin.cons b v : VertexTuple m (n + 1)) c := by
  simp only [cone]; exact Finsupp.mapDomain_single

lemma cons_comp_succAbove_zero (b : stdSimplex ℝ (Fin (m + 1))) (v : VertexTuple m n) :
    (Fin.cons b v : VertexTuple m (n + 1)) ∘ Fin.succAbove 0 = v := by
  funext j; simp

lemma cons_comp_succAbove_succ (b : stdSimplex ℝ (Fin (m + 1))) (v : VertexTuple m (n + 1))
    (i : Fin (n + 2)) :
    (Fin.cons b v : VertexTuple m (n + 2)) ∘ Fin.succAbove i.succ =
      (Fin.cons b (v ∘ Fin.succAbove i) : VertexTuple m (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

lemma boundary_comp_cone_succ (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    linearBoundary m (n + 1) ∘ₗ cone b (n + 1) = LinearMap.id - cone b n ∘ₗ linearBoundary m n := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cone_single, linearBoundary_single,
    LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, cons_comp_succAbove_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, cons_comp_succAbove_succ]
  abel

lemma boundary_comp_cone_zero (b : stdSimplex ℝ (Fin (m + 1))) :
    linearBoundary m 0 ∘ₗ cone b 0 =
      LinearMap.id - (augmentation m).smulRight (Finsupp.single (fun _ => b : VertexTuple m 0) 1) := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cone_single, linearBoundary_single,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, augmentation_single, one_smul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    cons_comp_succAbove_zero, sub_eq_add_neg]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_one_smul]
  congr 3
  funext j
  have : j = 0 := Fin.eq_zero j
  subst this
  rfl

lemma boundary_cone_succ (b : stdSimplex ℝ (Fin (m + 1))) (c : LinearChain m (n + 1)) :
    linearBoundary m (n + 1) (cone b (n + 1) c) = c - cone b n (linearBoundary m n c) := by
  simpa using LinearMap.congr_fun (boundary_comp_cone_succ b n) c

lemma boundary_cone_zero (b : stdSimplex ℝ (Fin (m + 1))) (c : LinearChain m 0) :
    linearBoundary m 0 (cone b 0 c) = c - augmentation m c • Finsupp.single (fun _ => b : VertexTuple m 0) 1 := by
  simpa using LinearMap.congr_fun (boundary_comp_cone_zero b) c

lemma pushforward_comp_cone (u : VertexTuple m' m) (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    affinePushforward u (n + 1) ∘ₗ cone b n = cone (affineCombinationMap u b) n ∘ₗ affinePushforward u n := by
  ext v : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cone_single, affinePushforward_single]
  congr 1
  exact (Fin.comp_cons _ _ _)

noncomputable def subdivision (m : ℕ) (n : ℕ) : LinearChain m n →ₗ[ℤ] LinearChain m n := match n with
  | 0 => LinearMap.id
  | n + 1 => Finsupp.lift _ ℤ _ fun v : VertexTuple m (n + 1) =>
      cone (barycenter v) n (subdivision m n (linearBoundary m n (Finsupp.single v 1)))

noncomputable def linearSubdivisionHomotopy (m : ℕ) (n : ℕ) : LinearChain m n →ₗ[ℤ] LinearChain m (n + 1) := match n with
  | 0 => Finsupp.lift _ ℤ _ fun v : VertexTuple m 0 => cone (barycenter v) 0 (Finsupp.single v 1)
  | n + 1 => Finsupp.lift _ ℤ _ fun v : VertexTuple m (n + 1) =>
      cone (barycenter v) (n + 1) (Finsupp.single v 1 - linearSubdivisionHomotopy m n (linearBoundary m n (Finsupp.single v 1)))

@[simp] lemma subdivision_zero : subdivision m 0 = LinearMap.id := rfl

lemma subdivision_succ_single (v : VertexTuple m (n + 1)) :
    subdivision m (n + 1) (Finsupp.single v 1) =
      cone (barycenter v) n (subdivision m n (linearBoundary m n (Finsupp.single v 1))) := by
  simp [subdivision, Finsupp.lift_apply]

lemma subdivisionHomotopy_zero_single (v : VertexTuple m 0) :
    linearSubdivisionHomotopy m 0 (Finsupp.single v 1) = cone (barycenter v) 0 (Finsupp.single v 1) := by
  simp [linearSubdivisionHomotopy, Finsupp.lift_apply]

lemma subdivisionHomotopy_succ_single (v : VertexTuple m (n + 1)) :
    linearSubdivisionHomotopy m (n + 1) (Finsupp.single v 1) =
      cone (barycenter v) (n + 1) (Finsupp.single v 1 - linearSubdivisionHomotopy m n (linearBoundary m n (Finsupp.single v 1))) := by
  simp [linearSubdivisionHomotopy, Finsupp.lift_apply]

lemma linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M] {φ ψ : LinearChain m n →ₗ[ℤ] M}
    (h : ∀ v : VertexTuple m n, φ (Finsupp.single v 1) = ψ (Finsupp.single v 1)) : φ = ψ :=
  Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)

@[simp] lemma augmentation_comp_subdivision_zero : augmentation m ∘ₗ subdivision m 0 = augmentation m := by simp

theorem boundary_comp_subdivision (n : ℕ) : linearBoundary m n ∘ₗ subdivision m (n + 1) = subdivision m n ∘ₗ linearBoundary m n := by
  induction n with
  | zero =>
    apply linearMap_ext; intro v
    simp only [LinearMap.comp_apply, subdivision_succ_single, subdivision_zero, LinearMap.id_apply, boundary_cone_zero]
    have := LinearMap.congr_fun (augmentation_comp_boundary m) (Finsupp.single v 1)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [this, zero_smul, sub_zero]
  | succ n ih0 =>
    apply linearMap_ext; intro v
    simp only [LinearMap.comp_apply, subdivision_succ_single, boundary_cone_succ]
    have ih := LinearMap.congr_fun ih0 (linearBoundary m (n + 1) (Finsupp.single v 1))
    simp only [LinearMap.comp_apply, linearBoundary_linearBoundary, map_zero] at ih
    rw [ih, map_zero, sub_zero]

lemma boundary_subdivision (c : LinearChain m (n + 1)) : linearBoundary m n (subdivision m (n + 1) c) = subdivision m n (linearBoundary m n c) :=
  LinearMap.congr_fun (boundary_comp_subdivision n) c

lemma const_barycenter_eq (v : VertexTuple m 0) : (fun _ => barycenter v : VertexTuple m 0) = v := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  apply stdSimplex.ext
  rw [coe_barycenter]
  simp

theorem boundary_comp_subdivisionHomotopy_zero : linearBoundary m 0 ∘ₗ linearSubdivisionHomotopy m 0 = 0 := by
  apply linearMap_ext; intro v
  simp only [LinearMap.comp_apply, subdivisionHomotopy_zero_single, boundary_cone_zero, augmentation_single, one_smul,
    LinearMap.zero_apply, const_barycenter_eq, sub_self]

lemma boundary_subdivisionHomotopy_zero (c : LinearChain m 0) : linearBoundary m 0 (linearSubdivisionHomotopy m 0 c) = 0 := by
  have := LinearMap.congr_fun (boundary_comp_subdivisionHomotopy_zero (m := m)) c
  rwa [LinearMap.comp_apply, LinearMap.zero_apply] at this

theorem boundary_comp_subdivisionHomotopy_succ (n : ℕ) :
    linearBoundary m (n + 1) ∘ₗ linearSubdivisionHomotopy m (n + 1) + linearSubdivisionHomotopy m n ∘ₗ linearBoundary m n = LinearMap.id - subdivision m (n + 1) := by
  induction n with
  | zero =>
    apply linearMap_ext; intro v
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, subdivisionHomotopy_succ_single, boundary_cone_succ, LinearMap.map_sub, boundary_subdivisionHomotopy_zero, sub_zero,
      subdivision_succ_single, subdivision_zero, LinearMap.id_apply]
    abel
  | succ n ih0 =>
    apply linearMap_ext; intro v
    have ih := LinearMap.congr_fun ih0 (linearBoundary m (n + 1) (Finsupp.single v 1))
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, linearBoundary_linearBoundary,
      LinearMap.map_zero, add_zero, LinearMap.sub_apply, LinearMap.id_apply] at ih
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, subdivisionHomotopy_succ_single, boundary_cone_succ, LinearMap.map_sub, ih, sub_sub_cancel,
      subdivision_succ_single]
    abel

lemma boundary_subdivisionHomotopy_succ (c : LinearChain m (n + 1)) :
    linearBoundary m (n + 1) (linearSubdivisionHomotopy m (n + 1) c) + linearSubdivisionHomotopy m n (linearBoundary m n c) = c - subdivision m (n + 1) c := by
  simpa using LinearMap.congr_fun (boundary_comp_subdivisionHomotopy_succ (m := m) n) c

theorem pushforward_comp_subdivision (u : VertexTuple m' m) (n : ℕ) : affinePushforward u n ∘ₗ subdivision m n = subdivision m' n ∘ₗ affinePushforward u n := by
  induction n with
  | zero => simp
  | succ n ih0 =>
    apply linearMap_ext; intro v
    simp only [LinearMap.comp_apply, subdivision_succ_single, affinePushforward_single]
    rw [← LinearMap.comp_apply (affinePushforward u (n + 1)), pushforward_comp_cone, LinearMap.comp_apply,
      ← LinearMap.comp_apply (affinePushforward u n), ih0, LinearMap.comp_apply,
      ← LinearMap.comp_apply (affinePushforward u n), ← boundary_comp_pushforward, LinearMap.comp_apply, affinePushforward_single,
      barycenter_affineCombinationMap_comp]

theorem pushforward_comp_subdivisionHomotopy (u : VertexTuple m' m) (n : ℕ) : affinePushforward u (n + 1) ∘ₗ linearSubdivisionHomotopy m n = linearSubdivisionHomotopy m' n ∘ₗ affinePushforward u n := by
  induction n with
  | zero =>
    apply linearMap_ext; intro v
    simp only [LinearMap.comp_apply, subdivisionHomotopy_zero_single, affinePushforward_single]
    rw [← LinearMap.comp_apply (affinePushforward u 1), pushforward_comp_cone, LinearMap.comp_apply, affinePushforward_single,
      barycenter_affineCombinationMap_comp]
  | succ n ih0 =>
    apply linearMap_ext; intro v
    simp only [LinearMap.comp_apply, subdivisionHomotopy_succ_single, affinePushforward_single]
    rw [← LinearMap.comp_apply (affinePushforward u (n + 2)), pushforward_comp_cone, LinearMap.comp_apply, map_sub,
      affinePushforward_single, ← LinearMap.comp_apply (affinePushforward u (n + 1)), ih0,
      LinearMap.comp_apply, ← LinearMap.comp_apply (affinePushforward u n), ← boundary_comp_pushforward,
      LinearMap.comp_apply, affinePushforward_single, barycenter_affineCombinationMap_comp]

end LinearChain

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
