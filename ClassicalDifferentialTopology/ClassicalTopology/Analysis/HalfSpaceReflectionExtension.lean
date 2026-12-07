import Mathlib

noncomputable section

open Set Filter Topology
open scoped BigOperators

namespace ClassicalDifferentialTopology.ClassicalTopology.HalfSpaceExtension

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem _root_.HasFTaylorSeriesUpToOn.union_of_isClosed {n : WithTop ℕ∞} {s t : Set E}
    [DecidablePred (· ∈ s)] {f₁ f₂ : E → F} {p₁ p₂ : E → FormalMultilinearSeries 𝕜 E F}
    (h₁ : HasFTaylorSeriesUpToOn n f₁ p₁ s) (h₂ : HasFTaylorSeriesUpToOn n f₂ p₂ t)
    (hs : IsClosed s) (ht : IsClosed t)
    (hp : ∀ x ∈ s ∩ t, ∀ m : ℕ, (m : WithTop ℕ∞) ≤ n → p₁ x m = p₂ x m) :
    HasFTaylorSeriesUpToOn n (s.piecewise f₁ f₂) (s.piecewise p₁ p₂) (s ∪ t) := by
  have A₁ : ∀ m : ℕ, ∀ y ∈ s, s.piecewise p₁ p₂ y m = p₁ y m := fun m y hy => by
    rw [piecewise_eq_of_mem _ _ _ hy]
  have A₂ : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ n → ∀ y ∈ t, s.piecewise p₁ p₂ y m = p₂ y m := by
    intro m hm y hy
    by_cases hys : y ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hys, hp y ⟨hys, hy⟩ m hm]
    · rw [piecewise_eq_of_notMem _ _ _ hys]
  refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
  · by_cases hxs : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hxs, piecewise_eq_of_mem _ _ _ hxs, h₁.zero_eq x hxs]
    · have hxt : x ∈ t := hx.resolve_left hxs
      rw [piecewise_eq_of_notMem _ _ _ hxs, piecewise_eq_of_notMem _ _ _ hxs, h₂.zero_eq x hxt]
  · have hm' : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hm
    have hm'' : (m : WithTop ℕ∞) ≤ n := le_of_lt hm
    have D₁ : x ∈ s → HasFDerivWithinAt (fun y => s.piecewise p₁ p₂ y m)
        (s.piecewise p₁ p₂ x m.succ).curryLeft s x := fun hxs => by
      rw [A₁ _ x hxs]
      exact (h₁.fderivWithin m hm x hxs).congr (fun y hy => A₁ m y hy) (A₁ m x hxs)
    have D₂ : x ∈ t → HasFDerivWithinAt (fun y => s.piecewise p₁ p₂ y m)
        (s.piecewise p₁ p₂ x m.succ).curryLeft t x := fun hxt => by
      rw [A₂ _ hm' x hxt]
      exact (h₂.fderivWithin m hm x hxt).congr (fun y hy => A₂ m hm'' y hy) (A₂ m hm'' x hxt)
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · exact (D₁ hxs).union (D₂ hxt)
      · have : tᶜ ∈ 𝓝 x := ht.isOpen_compl.mem_nhds hxt
        rw [← hasFDerivWithinAt_inter this]
        exact (D₁ hxs).mono fun y ⟨hy, hy'⟩ => hy.resolve_right hy'
    · have hxt : x ∈ t := hx.resolve_left hxs
      have : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds hxs
      rw [← hasFDerivWithinAt_inter this]
      exact (D₂ hxt).mono fun y ⟨hy, hy'⟩ => hy.resolve_left hy'
  · intro x hx
    have C₁ : ContinuousWithinAt (fun y => s.piecewise p₁ p₂ y m) s x := by
      by_cases hxs : x ∈ s
      · exact ((h₁.cont m hm).congr fun y hy => A₁ m y hy) x hxs
      · exact continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq])
    have C₂ : ContinuousWithinAt (fun y => s.piecewise p₁ p₂ y m) t x := by
      by_cases hxt : x ∈ t
      · exact ((h₂.cont m hm).congr fun y hy => A₂ m hm y hy) x hxt
      · exact continuousWithinAt_of_notMem_closure (by rwa [ht.closure_eq])
    exact C₁.union C₂

theorem _root_.ContDiff.piecewise_of_iteratedFDerivWithin_eq {n : ℕ∞} {s t : Set E}
    [DecidablePred (· ∈ s)] {f₁ f₂ : E → F}
    (h₁ : ContDiffOn 𝕜 n f₁ s) (h₂ : ContDiffOn 𝕜 n f₂ t)
    (hs : IsClosed s) (ht : IsClosed t) (hs' : UniqueDiffOn 𝕜 s) (ht' : UniqueDiffOn 𝕜 t)
    (hst : s ∪ t = univ)
    (hp : ∀ x ∈ s ∩ t, ∀ m : ℕ, (m : ℕ∞) ≤ n →
      iteratedFDerivWithin 𝕜 m f₁ s x = iteratedFDerivWithin 𝕜 m f₂ t x) :
    ContDiff 𝕜 n (s.piecewise f₁ f₂) := by
  rw [← contDiffOn_univ, ← hst]
  exact ((h₁.ftaylorSeriesWithin hs').union_of_isClosed (h₂.ftaylorSeriesWithin ht') hs ht
    fun x hx m hm => hp x hx m (mod_cast hm)).contDiffOn

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def smulFst (c : 𝕜) : (𝕜 × E) →L[𝕜] (𝕜 × E) :=
  (c • ContinuousLinearMap.id 𝕜 𝕜).prodMap (ContinuousLinearMap.id 𝕜 E)

@[simp] theorem smulFst_apply (c : 𝕜) (x : 𝕜 × E) : smulFst c x = (c * x.1, x.2) := rfl

theorem smulFst_apply_of_fst_eq_zero (c : 𝕜) {x : 𝕜 × E} (hx : x.1 = 0) :
    smulFst c x = x := by
  ext <;> simp [hx]

def normalPart {i : ℕ} (v : Fin i → 𝕜 × E) : Fin i → 𝕜 × E := fun l => ((v l).1, 0)

def tangentialPart {i : ℕ} (v : Fin i → 𝕜 × E) : Fin i → 𝕜 × E := fun l => (0, (v l).2)

omit [NormedSpace 𝕜 E] in
theorem normalPart_add_tangentialPart {i : ℕ} (v : Fin i → 𝕜 × E) : normalPart v + tangentialPart v = v := by
  ext l <;> simp [normalPart, tangentialPart]

theorem apply_smulFst_eq_sum_pow_smul {i : ℕ}
    (M : ContinuousMultilinearMap 𝕜 (fun _ : Fin i => 𝕜 × E) F) (c : 𝕜) (v : Fin i → 𝕜 × E) :
    M (fun l => smulFst c (v l)) =
      ∑ s : Finset (Fin i), c ^ s.card • M (s.piecewise (normalPart v) (tangentialPart v)) := by
  have h1 : (fun l => smulFst c (v l)) = (fun l => c • normalPart v l) + tangentialPart v := by
    ext l <;> simp [normalPart, tangentialPart]
  rw [h1, M.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 : s.piecewise (fun l => c • normalPart v l) (tangentialPart v) =
      s.piecewise (fun l => (fun _ => c) l • s.piecewise (normalPart v) (tangentialPart v) l)
        (s.piecewise (normalPart v) (tangentialPart v)) := by
    ext l <;> by_cases hl : l ∈ s <;> simp [hl]
  rw [h2, M.map_piecewise_smul, Finset.prod_const]

theorem sum_apply_piecewise_eq {i : ℕ}
    (M : ContinuousMultilinearMap 𝕜 (fun _ : Fin i => 𝕜 × E) F) (v : Fin i → 𝕜 × E) :
    ∑ s : Finset (Fin i), M (s.piecewise (normalPart v) (tangentialPart v)) = M v := by
  rw [← M.map_add_univ, normalPart_add_tangentialPart]

theorem hasSum_smul_apply_smulFst {ι : Type*} (a b : ι → 𝕜) {i : ℕ}
    (h : ∀ j ≤ i, HasSum (fun k => a k * b k ^ j) 1)
    (M : ContinuousMultilinearMap 𝕜 (fun _ : Fin i => 𝕜 × E) F) (v : Fin i → 𝕜 × E) :
    HasSum (fun k => a k • M (fun l => smulFst (b k) (v l))) (M v) := by
  have h1 : (fun k => a k • M (fun l => smulFst (b k) (v l))) = fun k =>
      ∑ s : Finset (Fin i), (a k * b k ^ s.card) • M (s.piecewise (normalPart v) (tangentialPart v)) := by
    funext k
    rw [apply_smulFst_eq_sum_pow_smul, Finset.smul_sum]
    simp_rw [smul_smul]
  rw [h1, ← sum_apply_piecewise_eq M v]
  refine hasSum_sum fun s _ => ?_
  have hs : s.card ≤ i := by simpa using s.card_le_univ
  have h2 := (h _ hs).smul_const (M (s.piecewise (normalPart v) (tangentialPart v)))
  rwa [one_smul] at h2

end

section

open Polynomial

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [DecidableEq ι]

def interpolationWeightAtOne (K : Finset ι) (c : ι → 𝕜) (k : ι) : 𝕜 :=
  (Lagrange.basis K c k).eval 1

theorem interpolationWeightAtOne_eq_prod (K : Finset ι) (c : ι → 𝕜) (k : ι) :
    interpolationWeightAtOne K c k = ∏ j ∈ K.erase k, (1 - c j) / (c k - c j) := by
  simp only [interpolationWeightAtOne, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
    eval_sub, eval_X]
  exact Finset.prod_congr rfl fun j _ => by rw [div_eq_inv_mul]

theorem sum_interpolationWeightAtOne_mul_pow (K : Finset ι) (c : ι → 𝕜) (hc : Set.InjOn c K) {j : ℕ}
    (hj : j < K.card) : ∑ k ∈ K, interpolationWeightAtOne K c k * c k ^ j = 1 := by
  have hdeg : (X ^ j : 𝕜[X]).degree < K.card := by
    rw [degree_X_pow]; exact_mod_cast hj
  have h2 := congrArg (Polynomial.eval (1 : 𝕜)) (Lagrange.eq_interpolate hc hdeg)
  rw [Lagrange.interpolate_apply, eval_pow, eval_X, one_pow, eval_finset_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, interpolationWeightAtOne, mul_comm]

end

section

variable (E : Type*)

def upperHalfSpace : Set (ℝ × E) := {x | 0 ≤ x.1}

def lowerHalfSpace : Set (ℝ × E) := {x | x.1 ≤ 0}

variable {E}

@[simp] theorem mem_upperHalfSpace {x : ℝ × E} : x ∈ upperHalfSpace E ↔ 0 ≤ x.1 := Iff.rfl
@[simp] theorem mem_lowerHalfSpace {x : ℝ × E} : x ∈ lowerHalfSpace E ↔ x.1 ≤ 0 := Iff.rfl

theorem upperHalfSpace_eq_prod : upperHalfSpace E = Ici 0 ×ˢ univ := by
  ext x; simp
theorem lowerHalfSpace_eq_prod : lowerHalfSpace E = Iic 0 ×ˢ univ := by
  ext x; simp

theorem upperHalfSpace_union_lowerHalfSpace : upperHalfSpace E ∪ lowerHalfSpace E = univ :=
  eq_univ_of_forall fun x => (le_total 0 x.1).imp id id

theorem fst_eq_zero_of_mem_inter {x : ℝ × E} (hx : x ∈ upperHalfSpace E ∩ lowerHalfSpace E) : x.1 = 0 :=
  le_antisymm hx.2 hx.1

section

variable [TopologicalSpace E]

theorem isClosed_upperHalfSpace : IsClosed (upperHalfSpace E) := isClosed_le continuous_const continuous_fst
theorem isClosed_lowerHalfSpace : IsClosed (lowerHalfSpace E) := isClosed_le continuous_fst continuous_const

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniqueDiffOn_upperHalfSpace : UniqueDiffOn ℝ (upperHalfSpace E) := by
  rw [upperHalfSpace_eq_prod]; exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
theorem uniqueDiffOn_lowerHalfSpace : UniqueDiffOn ℝ (lowerHalfSpace E) := by
  rw [lowerHalfSpace_eq_prod]; exact (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ

theorem preimage_smulFst_upperHalfSpace {c : ℝ} (hc : c < 0) :
    smulFst c ⁻¹' upperHalfSpace E = lowerHalfSpace E := by
  ext x
  simp only [mem_preimage, mem_upperHalfSpace, smulFst_apply, mem_lowerHalfSpace]
  constructor <;> intro h <;> nlinarith

theorem mapsTo_smulFst_lowerHalfSpace {c : ℝ} (hc : c < 0) :
    MapsTo (smulFst c) (lowerHalfSpace E) (upperHalfSpace E) := fun x hx => by
  rw [← preimage_smulFst_upperHalfSpace hc] at hx; exact hx

theorem _root_.ContDiffOn.comp_smulFst {n : WithTop ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {c : ℝ} (hc : c < 0) :
    ContDiffOn ℝ n (fun x => f (smulFst c x)) (lowerHalfSpace E) :=
  hf.comp (smulFst (E := E) c).contDiff.contDiffOn (mapsTo_smulFst_lowerHalfSpace hc)

end

section

open Real Finset

def negTwoPowNode (k : ℕ) : ℝ := -2 ^ k

theorem negTwoPowNode_neg (k : ℕ) : negTwoPowNode k < 0 := neg_neg_of_pos (pow_pos two_pos k)

theorem abs_negTwoPowNode (k : ℕ) : |negTwoPowNode k| = 2 ^ k := by
  rw [negTwoPowNode, abs_neg, abs_of_pos (pow_pos two_pos k)]

theorem negTwoPowNode_injective : Function.Injective negTwoPowNode := by
  intro k l h
  have h' : (2 : ℝ) ^ k = 2 ^ l := neg_injective h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h')

def nodeWeightFactor (k j : ℕ) : ℝ := (1 - negTwoPowNode j) / (negTwoPowNode k - negTwoPowNode j)

theorem nodeWeightFactor_eq (k j : ℕ) : nodeWeightFactor k j = (1 + 2 ^ j) / (2 ^ j - 2 ^ k) := by
  simp only [nodeWeightFactor, negTwoPowNode]; ring_nf

def truncatedNodeWeight (K k : ℕ) : ℝ := interpolationWeightAtOne (range (K + 1)) negTwoPowNode k

theorem truncatedNodeWeight_eq_prod (K k : ℕ) :
    truncatedNodeWeight K k = ∏ j ∈ (range (K + 1)).erase k, nodeWeightFactor k j :=
  interpolationWeightAtOne_eq_prod _ _ _

theorem sum_truncatedNodeWeight_mul_pow (K : ℕ) {j : ℕ} (hj : j ≤ K) :
    ∑ k ∈ range (K + 1), truncatedNodeWeight K k * negTwoPowNode k ^ j = 1 :=
  sum_interpolationWeightAtOne_mul_pow _ _ negTwoPowNode_injective.injOn (by simp; omega)

theorem truncatedNodeWeight_succ (K k : ℕ) (hk : k ≤ K) :
    truncatedNodeWeight (K + 1) k = truncatedNodeWeight K k * nodeWeightFactor k (K + 1) := by
  have hne : K + 1 ≠ k := by omega
  have hnot : K + 1 ∉ (range (K + 1)).erase k := by simp
  rw [truncatedNodeWeight_eq_prod, truncatedNodeWeight_eq_prod,
    show range (K + 1 + 1) = insert (K + 1) (range (K + 1)) from range_add_one,
    erase_insert_of_ne hne, prod_insert hnot, mul_comm]

theorem one_le_nodeWeightFactor {k j : ℕ} (h : k < j) : 1 ≤ nodeWeightFactor k j := by
  have hkj : (2 : ℝ) ^ k < 2 ^ j := pow_lt_pow_right₀ one_lt_two h
  rw [nodeWeightFactor_eq, le_div_iff₀ (sub_pos.2 hkj)]
  linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

theorem nodeWeightFactor_le (k i : ℕ) : nodeWeightFactor k (k + 1 + i) ≤ 1 + 2 * (1 / 2) ^ i := by
  rw [nodeWeightFactor_eq]
  have hX : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hY : (0 : ℝ) < 2 ^ i := pow_pos two_pos i
  have hZ1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hZY : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
  have hY1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have h2 : (2 : ℝ) ^ (k + 1 + i) = 2 ^ k * 2 * 2 ^ i := by rw [pow_add, pow_succ]
  have hden : (0 : ℝ) < 2 ^ k * 2 * 2 ^ i - 2 ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left hY1 (zero_le_one.trans hX)]
  rw [h2, div_le_iff₀ hden]
  nlinarith [mul_nonneg (sub_nonneg.2 hZ1) (zero_le_one.trans hX)]

theorem abs_nodeWeightFactor_le {k j : ℕ} (h : j < k) : |nodeWeightFactor k j| ≤ 4 * 2 ^ j / 2 ^ k := by
  have hjk : (2 : ℝ) ^ j < 2 ^ k := pow_lt_pow_right₀ one_lt_two h
  have hjk' : (2 : ℝ) ^ j * 2 ≤ 2 ^ k := by
    rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two h
  have hj1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  rw [nodeWeightFactor_eq, abs_div, abs_of_pos (by positivity), abs_of_neg (sub_neg.2 hjk), neg_sub,
    div_le_div_iff₀ (sub_pos.2 hjk) (pow_pos two_pos k)]
  nlinarith [mul_nonneg (sub_nonneg.2 hjk') (by linarith : (0 : ℝ) ≤ 3 * 2 ^ j - 1)]

def weightTailPartialProd (k N : ℕ) : ℝ := ∏ i ∈ range N, nodeWeightFactor k (k + 1 + i)

theorem weightTailPartialProd_succ (k N : ℕ) :
    weightTailPartialProd k (N + 1) = weightTailPartialProd k N * nodeWeightFactor k (k + 1 + N) :=
  prod_range_succ _ _

theorem weightTailPartialProd_pos (k N : ℕ) : 0 < weightTailPartialProd k N :=
  prod_pos fun i _ => one_pos.trans_le (one_le_nodeWeightFactor (by omega))

theorem monotone_weightTailPartialProd (k : ℕ) : Monotone (weightTailPartialProd k) :=
  monotone_nat_of_le_succ fun N => by
    rw [weightTailPartialProd_succ]
    exact le_mul_of_one_le_right (weightTailPartialProd_pos k N).le (one_le_nodeWeightFactor (by omega))

theorem weightTailPartialProd_le_exp (k N : ℕ) : weightTailPartialProd k N ≤ exp 4 :=
  calc weightTailPartialProd k N ≤ ∏ i ∈ range N, exp (2 * (1 / 2) ^ i) :=
        prod_le_prod (fun i _ => (one_pos.trans_le (one_le_nodeWeightFactor (by omega))).le)
          fun i _ => (nodeWeightFactor_le k i).trans (by linarith [add_one_le_exp (2 * (1 / 2 : ℝ) ^ i)])
    _ = exp (∑ i ∈ range N, 2 * (1 / 2) ^ i) := by rw [exp_sum]
    _ ≤ exp 4 := exp_le_exp.2 (by rw [← mul_sum]; linarith [sum_geometric_two_le N])

theorem truncatedNodeWeight_add (k N : ℕ) : truncatedNodeWeight (k + N) k = truncatedNodeWeight k k * weightTailPartialProd k N := by
  induction N with
  | zero => simp [weightTailPartialProd]
  | succ N ih =>
    rw [← add_assoc, truncatedNodeWeight_succ _ _ (by omega), ih, weightTailPartialProd_succ, mul_assoc,
      show k + N + 1 = k + 1 + N by ring]

def weightTailProd (k : ℕ) : ℝ := ⨆ N, weightTailPartialProd k N

theorem tendsto_weightTailPartialProd (k : ℕ) : Tendsto (weightTailPartialProd k) atTop (𝓝 (weightTailProd k)) :=
  tendsto_atTop_ciSup (monotone_weightTailPartialProd k) ⟨exp 4, by
    rintro _ ⟨N, rfl⟩; exact weightTailPartialProd_le_exp k N⟩

def reflectionWeight (k : ℕ) : ℝ := truncatedNodeWeight k k * weightTailProd k

def truncatedWeightOrZero (K k : ℕ) : ℝ := if k ≤ K then truncatedNodeWeight K k else 0

theorem tendsto_truncatedWeightOrZero (k : ℕ) : Tendsto (fun K => truncatedWeightOrZero K k) atTop (𝓝 (reflectionWeight k)) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have : (fun K => truncatedWeightOrZero (K + k) k) = fun N => truncatedNodeWeight k k * weightTailPartialProd k N := by
    funext N; rw [truncatedWeightOrZero, if_pos (by omega), add_comm, truncatedNodeWeight_add]
  rw [this]
  exact (tendsto_weightTailPartialProd k).const_mul _

def diagonalWeightBound (k : ℕ) : ℝ := ∏ j ∈ range k, (4 * 2 ^ j / 2 ^ k : ℝ)

theorem diagonalWeightBound_pos (k : ℕ) : 0 < diagonalWeightBound k := prod_pos fun j _ => by positivity

theorem abs_truncatedNodeWeight_self_le (k : ℕ) : |truncatedNodeWeight k k| ≤ diagonalWeightBound k := by
  rw [truncatedNodeWeight_eq_prod, range_add_one, erase_insert (notMem_range_self (n := k)), abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => abs_nodeWeightFactor_le (mem_range.1 hj)

theorem diagonalWeightBound_succ (k : ℕ) : diagonalWeightBound (k + 1) = 2 * (1 / 2) ^ k * diagonalWeightBound k := by
  unfold diagonalWeightBound
  rw [prod_range_succ]
  have : ∀ j : ℕ, (4 * 2 ^ j / 2 ^ (k + 1) : ℝ) = (4 * 2 ^ j / 2 ^ k) * (1 / 2) := fun j => by
    rw [pow_succ]; field_simp
  simp_rw [this]
  rw [prod_mul_distrib, prod_const, card_range]
  field_simp
  ring

def reflectionWeightMajorant (m k : ℕ) : ℝ := exp 4 * diagonalWeightBound k * 2 ^ (k * m)

theorem reflectionWeightMajorant_pos (m k : ℕ) : 0 < reflectionWeightMajorant m k := by
  unfold reflectionWeightMajorant; exact mul_pos (mul_pos (exp_pos 4) (diagonalWeightBound_pos k)) (by positivity)

theorem reflectionWeightMajorant_succ (m k : ℕ) :
    reflectionWeightMajorant m (k + 1) = (2 * (1 / 2) ^ k * 2 ^ m) * reflectionWeightMajorant m k := by
  simp only [reflectionWeightMajorant, diagonalWeightBound_succ, Nat.succ_mul, pow_add]; ring

theorem summable_reflectionWeightMajorant (m : ℕ) : Summable (reflectionWeightMajorant m) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (m + 2)] with k hk
  rw [Real.norm_of_nonneg (reflectionWeightMajorant_pos _ _).le, Real.norm_of_nonneg (reflectionWeightMajorant_pos _ _).le,
    reflectionWeightMajorant_succ]
  refine mul_le_mul_of_nonneg_right ?_ (reflectionWeightMajorant_pos _ _).le
  have hk' : (2 : ℝ) ^ m * 2 ^ 2 ≤ 2 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_pow, one_pow, show (2 : ℝ) * (1 / 2 ^ k) * 2 ^ m = (2 * 2 ^ m) / 2 ^ k by ring,
    div_le_iff₀ h2k]
  nlinarith

theorem abs_truncatedWeightOrZero_le (K k : ℕ) : |truncatedWeightOrZero K k| ≤ exp 4 * diagonalWeightBound k := by
  unfold truncatedWeightOrZero
  split_ifs with h
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [truncatedNodeWeight_add, abs_mul, abs_of_pos (weightTailPartialProd_pos _ _), mul_comm (exp 4)]
    exact mul_le_mul (abs_truncatedNodeWeight_self_le k) (weightTailPartialProd_le_exp k N) (weightTailPartialProd_pos _ _).le
      (diagonalWeightBound_pos k).le
  · rw [abs_zero]; exact (mul_pos (exp_pos 4) (diagonalWeightBound_pos k)).le

theorem abs_reflectionWeight_le (k : ℕ) : |reflectionWeight k| ≤ exp 4 * diagonalWeightBound k :=
  le_of_tendsto' (tendsto_truncatedWeightOrZero k).abs fun K => abs_truncatedWeightOrZero_le K k

theorem norm_mul_negTwoPowNode_pow_le {x : ℝ} {k : ℕ} (hx : |x| ≤ exp 4 * diagonalWeightBound k) (m : ℕ) :
    ‖x * negTwoPowNode k ^ m‖ ≤ reflectionWeightMajorant m k := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_negTwoPowNode, ← pow_mul, reflectionWeightMajorant]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem summable_abs_reflectionWeight_mul_pow (m : ℕ) :
    Summable fun k => |reflectionWeight k| * (2 : ℝ) ^ (k * m) :=
  (summable_reflectionWeightMajorant m).of_nonneg_of_le (fun k => by positivity) fun k =>
    mul_le_mul_of_nonneg_right (abs_reflectionWeight_le k) (by positivity)

theorem hasSum_reflectionWeight_mul_pow (j : ℕ) : HasSum (fun k => reflectionWeight k * negTwoPowNode k ^ j) 1 := by
  have hsum : Summable fun k => reflectionWeight k * negTwoPowNode k ^ j :=
    .of_norm_bounded (summable_reflectionWeightMajorant j) fun k => norm_mul_negTwoPowNode_pow_le (abs_reflectionWeight_le k) j
  have hlim : Tendsto (fun K => ∑' k, truncatedWeightOrZero K k * negTwoPowNode k ^ j) atTop
      (𝓝 (∑' k, reflectionWeight k * negTwoPowNode k ^ j)) :=
    tendsto_tsum_of_dominated_convergence (summable_reflectionWeightMajorant j)
      (fun k => (tendsto_truncatedWeightOrZero k).mul_const _)
      (Eventually.of_forall fun K k => norm_mul_negTwoPowNode_pow_le (abs_truncatedWeightOrZero_le K k) j)
  have hconst : ∀ K ≥ j, ∑' k, truncatedWeightOrZero K k * negTwoPowNode k ^ j = 1 := fun K hK => by
    rw [tsum_eq_sum (s := range (K + 1)) fun k hk => by
      rw [truncatedWeightOrZero, if_neg (by simpa [Nat.lt_succ_iff] using hk), zero_mul]]
    rw [← sum_truncatedNodeWeight_mul_pow K hK]
    exact sum_congr rfl fun k hk => by
      rw [truncatedWeightOrZero, if_pos (by simpa [Nat.lt_succ_iff] using hk)]
  have h1 : ∑' k, reflectionWeight k * negTwoPowNode k ^ j = 1 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop j] with K hK; exact (hconst K hK).symm))
  exact h1 ▸ hsum.hasSum

end

section

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def standardBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem standardBump_eq_one {t : ℝ} (ht : |t| ≤ 1) : (standardBump : ℝ → ℝ) t = 1 :=
  standardBump.one_of_mem_closedBall (by simpa [standardBump] using ht)

theorem iteratedFDeriv_standardBump_eq_zero {t : ℝ} (ht : 2 < |t|) (i : ℕ) :
    iteratedFDeriv ℝ i (standardBump : ℝ → ℝ) t = 0 := by
  have h : t ∉ tsupport (standardBump : ℝ → ℝ) := by
    rw [standardBump.tsupport_eq]
    simpa [standardBump] using ht
  exact Function.notMem_support.1 fun h' => h (support_iteratedFDeriv_subset i h')

theorem exists_bound_iteratedFDeriv_standardBump (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ t, ‖iteratedFDeriv ℝ i (standardBump : ℝ → ℝ) t‖ ≤ C := by
  have h1 : ∀ i, ∃ C, ∀ t, ‖iteratedFDeriv ℝ i (standardBump : ℝ → ℝ) t‖ ≤ C := fun i =>
    (standardBump.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      ((standardBump.contDiff (n := ⊤)).continuous_iteratedFDeriv (mod_cast le_top))
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := h1 0
    exact ⟨max C 0, le_max_right _ _, fun i hi t => by
      rw [Nat.le_zero.1 hi]; exact (hC t).trans (le_max_left _ _)⟩
  | succ m ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC'⟩ := h1 (m + 1)
    refine ⟨max C C', hC0.trans (le_max_left _ _), fun i hi t => ?_⟩
    rcases hi.lt_or_eq with hi | rfl
    · exact (hC i (Nat.lt_succ_iff.1 hi) t).trans (le_max_left _ _)
    · exact (hC' t).trans (le_max_right _ _)

def scaledBumpFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) (x : ℝ × E) : ℝ :=
  (standardBump : ℝ → ℝ) (b * x.1)

theorem scaledBumpFst_eq_comp (b : ℝ) :
    scaledBumpFst E b = (standardBump : ℝ → ℝ) ∘ (b • ContinuousLinearMap.fst ℝ ℝ E) := by
  ext x; simp [scaledBumpFst]

theorem contDiff_scaledBumpFst (b : ℝ) {n : ℕ∞} : ContDiff ℝ n (scaledBumpFst E b) :=
  (standardBump.contDiff).comp (contDiff_const.mul contDiff_fst)

theorem norm_iteratedFDeriv_scaledBumpFst_le (b : ℝ) (i : ℕ) (x : ℝ × E) :
    ‖iteratedFDeriv ℝ i (scaledBumpFst E b) x‖ ≤
      ‖iteratedFDeriv ℝ i (standardBump : ℝ → ℝ) (b * x.1)‖ * |b| ^ i := by
  rw [scaledBumpFst_eq_comp, (b • ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right
    (standardBump.contDiff (n := ⊤)) x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb : ‖b • ContinuousLinearMap.fst ℝ ℝ E‖ ≤ |b| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg b) (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  have : (b • ContinuousLinearMap.fst ℝ ℝ E) x = b * x.1 := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb i) (norm_nonneg _)

theorem norm_smulFst_le (c : ℝ) : ‖(smulFst c : ℝ × E →L[ℝ] ℝ × E)‖ ≤ max |c| 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    rw [smulFst_apply, Prod.norm_def, Prod.norm_def]
    simp only [norm_mul, Real.norm_eq_abs]
    have h1 : |x.1| ≤ max |x.1| ‖x.2‖ := le_max_left _ _
    have h2 : ‖x.2‖ ≤ max |x.1| ‖x.2‖ := le_max_right _ _
    have h3 : |c| ≤ max |c| 1 := le_max_left _ _
    have h4 : (1 : ℝ) ≤ max |c| 1 := le_max_right _ _
    have h5 : 0 ≤ max |x.1| ‖x.2‖ := (abs_nonneg _).trans h1
    refine max_le ?_ ?_
    · exact mul_le_mul h3 h1 (abs_nonneg _) ((abs_nonneg c).trans h3)
    · nlinarith

theorem norm_smulFst_negTwoPowNode_le (k : ℕ) : ‖(smulFst (negTwoPowNode k) : ℝ × E →L[ℝ] ℝ × E)‖ ≤ 2 ^ k :=
  (norm_smulFst_le _).trans (by rw [abs_negTwoPowNode, max_eq_left (one_le_pow₀ one_le_two)])

theorem iteratedFDerivWithin_lowerHalfSpace_comp_smulFst {n : WithTop ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {c : ℝ} (hc : c < 0) {x : ℝ × E} (hx : x ∈ lowerHalfSpace E)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDerivWithin ℝ i (fun y => f (smulFst c y)) (lowerHalfSpace E) x =
      (iteratedFDerivWithin ℝ i f (upperHalfSpace E) (smulFst c x)).compContinuousLinearMap
        fun _ => smulFst c := by
  have h := (smulFst c).iteratedFDerivWithin_comp_right hf uniqueDiffOn_upperHalfSpace
    (by rw [preimage_smulFst_upperHalfSpace hc]; exact uniqueDiffOn_lowerHalfSpace)
    (mapsTo_smulFst_lowerHalfSpace hc hx) hi
  rw [preimage_smulFst_upperHalfSpace hc] at h
  exact h

omit [NormedSpace ℝ E] in
theorem exists_nhds_bound_of_continuousOn_upperHalfSpace {G : Type*} [SeminormedAddCommGroup G]
    {g : ℝ × E → G} (hg : ContinuousOn g (upperHalfSpace E)) (y₀ : E) :
    ∃ V ∈ 𝓝 y₀, ∃ B, ∀ z : ℝ × E, 0 ≤ z.1 → z.1 ≤ 2 → z.2 ∈ V → ‖g z‖ ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) 2 ×ˢ ({y₀} : Set E)) := isCompact_Icc.prod isCompact_singleton
  have hKs : Icc (0 : ℝ) 2 ×ˢ ({y₀} : Set E) ⊆ upperHalfSpace E := fun z hz => hz.1.1
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hg.mono hKs)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hg {w : G | ‖w‖ < B₀ + 1}
    (isOpen_lt continuous_norm continuous_const)
  have hKO : Icc (0 : ℝ) 2 ×ˢ ({y₀} : Set E) ⊆ O := fun z hz => by
    have : z ∈ g ⁻¹' {w : G | ‖w‖ < B₀ + 1} ∩ upperHalfSpace E :=
      ⟨by simpa using (hB₀ z hz).trans_lt (lt_add_one B₀), hKs hz⟩
    rw [hOeq] at this
    exact this.1
  obtain ⟨u, v, hu, hv, hKu, hyv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hKO
  refine ⟨v, hv.mem_nhds (hyv rfl), B₀ + 1, fun z h1 h2 h3 => ?_⟩
  have hz : z ∈ O ∩ upperHalfSpace E := ⟨huv ⟨hKu ⟨h1, h2⟩, h3⟩, h1⟩
  rw [← hOeq] at hz
  exact le_of_lt hz.1

theorem exists_nhds_bound_iteratedFDerivWithin {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) (m : ℕ) (hm : (m : ℕ∞) ≤ n) (y₀ : E) :
    ∃ V ∈ 𝓝 y₀, ∃ B, 0 ≤ B ∧ ∀ j ≤ m, ∀ z : ℝ × E, 0 ≤ z.1 → z.1 ≤ 2 → z.2 ∈ V →
      ‖iteratedFDerivWithin ℝ j f (upperHalfSpace E) z‖ ≤ B := by
  induction m with
  | zero =>
    obtain ⟨V, hV, B, hB⟩ := exists_nhds_bound_of_continuousOn_upperHalfSpace
      (hf.continuousOn_iteratedFDerivWithin (m := 0) (by simp) uniqueDiffOn_upperHalfSpace) y₀
    exact ⟨V, hV, max B 0, le_max_right _ _, fun j hj z h1 h2 h3 => by
      rw [Nat.le_zero.1 hj]; exact (hB z h1 h2 h3).trans (le_max_left _ _)⟩
  | succ m ih =>
    obtain ⟨V, hV, B, hB0, hB⟩ := ih (le_trans (mod_cast m.le_succ) hm)
    obtain ⟨V', hV', B', hB'⟩ := exists_nhds_bound_of_continuousOn_upperHalfSpace
      (hf.continuousOn_iteratedFDerivWithin (m := m + 1) (mod_cast hm) uniqueDiffOn_upperHalfSpace) y₀
    refine ⟨V ∩ V', inter_mem hV hV', max B B', hB0.trans (le_max_left _ _),
      fun j hj z h1 h2 h3 => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact (hB j (Nat.lt_succ_iff.1 hj) z h1 h2 h3.1).trans (le_max_left _ _)
    · exact (hB' z h1 h2 h3.2).trans (le_max_right _ _)

theorem norm_iteratedFDerivWithin_bump_smul_comp_le {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) (y₀ : E) :
    ∃ V ∈ 𝓝 y₀, ∃ C, ∀ k : ℕ, ∀ x ∈ lowerHalfSpace E, x.2 ∈ V →
      ‖iteratedFDerivWithin ℝ m
        (fun y => scaledBumpFst E (negTwoPowNode k) y • f (smulFst (negTwoPowNode k) y))
        (lowerHalfSpace E) x‖ ≤ C * 2 ^ (k * m) := by
  obtain ⟨V, hV, B, hB0, hB⟩ := exists_nhds_bound_iteratedFDerivWithin hf m hm y₀
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_iteratedFDeriv_standardBump m
  refine ⟨V, hV, 2 ^ m * (Cφ * B), fun k x hx hxV => ?_⟩
  have hm' : (m : WithTop ℕ∞) ≤ n := mod_cast hm
  have hΦ : ContDiffOn ℝ n (scaledBumpFst E (negTwoPowNode k)) (lowerHalfSpace E) :=
    (contDiff_scaledBumpFst _).contDiffOn
  have hG : ContDiffOn ℝ n (fun y => f (smulFst (negTwoPowNode k) y)) (lowerHalfSpace E) :=
    hf.comp_smulFst (negTwoPowNode_neg k)
  refine (norm_iteratedFDerivWithin_smul_le hΦ hG uniqueDiffOn_lowerHalfSpace hx hm').trans ?_
  have key : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (scaledBumpFst E (negTwoPowNode k)) (lowerHalfSpace E) x‖
        * ‖iteratedFDerivWithin ℝ (m - i) (fun y => f (smulFst (negTwoPowNode k) y)) (lowerHalfSpace E) x‖ ≤
      (m.choose i : ℝ) * (Cφ * B * 2 ^ (k * m)) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_lowerHalfSpace
      (contDiff_scaledBumpFst (n := i) _).contDiffAt hx]
    by_cases h2 : 2 < |negTwoPowNode k * x.1|
    · have e0 : ‖iteratedFDeriv ℝ i (scaledBumpFst E (negTwoPowNode k)) x‖ ≤ 0 :=
        (norm_iteratedFDeriv_scaledBumpFst_le _ _ _).trans
          (by rw [iteratedFDeriv_standardBump_eq_zero h2, norm_zero, zero_mul])
      rw [le_antisymm e0 (norm_nonneg _), zero_mul]
      positivity
    · rw [not_lt] at h2
      have hz1 : 0 ≤ negTwoPowNode k * x.1 := mul_nonneg_of_nonpos_of_nonpos (negTwoPowNode_neg k).le hx
      have hz2 : negTwoPowNode k * x.1 ≤ 2 := (le_abs_self _).trans h2
      have e1 : ‖iteratedFDeriv ℝ i (scaledBumpFst E (negTwoPowNode k)) x‖ ≤ Cφ * 2 ^ (k * i) :=
        (norm_iteratedFDeriv_scaledBumpFst_le _ _ _).trans (by
          rw [abs_negTwoPowNode, ← pow_mul]
          exact mul_le_mul_of_nonneg_right (hCφ i him _) (by positivity))
      have e2 : ‖iteratedFDerivWithin ℝ (m - i) (fun y => f (smulFst (negTwoPowNode k) y))
          (lowerHalfSpace E) x‖ ≤ B * 2 ^ (k * (m - i)) := by
        rw [iteratedFDerivWithin_lowerHalfSpace_comp_smulFst hf (negTwoPowNode_neg k) hx
          ((WithTop.coe_le_coe.2 (by exact_mod_cast Nat.sub_le m i)).trans hm')]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
        exact mul_le_mul (hB (m - i) (Nat.sub_le _ _) _ hz1 hz2 hxV)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_smulFst_negTwoPowNode_le k) _) (by positivity) hB0
      calc ‖iteratedFDeriv ℝ i (scaledBumpFst E (negTwoPowNode k)) x‖ *
            ‖iteratedFDerivWithin ℝ (m - i) (fun y => f (smulFst (negTwoPowNode k) y)) (lowerHalfSpace E) x‖
          ≤ (Cφ * 2 ^ (k * i)) * (B * 2 ^ (k * (m - i))) :=
            mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
        _ = Cφ * B * 2 ^ (k * m) := by
            rw [mul_mul_mul_comm, ← pow_add, ← mul_add, Nat.add_sub_cancel' him]
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (scaledBumpFst E (negTwoPowNode k)) (lowerHalfSpace E) x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) (fun y => f (smulFst (negTwoPowNode k) y)) (lowerHalfSpace E) x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Cφ * B * 2 ^ (k * m)) :=
        Finset.sum_le_sum key
    _ = 2 ^ m * (Cφ * B) * 2 ^ (k * m) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

def reflectionTerm (f : ℝ × E → F) (k : ℕ) (x : ℝ × E) : F :=
  reflectionWeight k • (scaledBumpFst E (negTwoPowNode k) x • f (smulFst (negTwoPowNode k) x))

theorem contDiffOn_reflectionTerm {n : ℕ∞} {f : ℝ × E → F} (hf : ContDiffOn ℝ n f (upperHalfSpace E))
    (k : ℕ) : ContDiffOn ℝ n (reflectionTerm f k) (lowerHalfSpace E) :=
  (((contDiff_scaledBumpFst _).contDiffOn).smul (hf.comp_smulFst (negTwoPowNode_neg k))).const_smul
    _

theorem exists_nhds_bound_reflectionTerm {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) (y₀ : E) :
    ∃ V ∈ 𝓝 y₀, ∃ C, ∀ k : ℕ, ∀ x ∈ lowerHalfSpace E, x.2 ∈ V →
      ‖iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) x‖ ≤
        C * (|reflectionWeight k| * 2 ^ (k * m)) := by
  obtain ⟨V, hV, C, hC⟩ := norm_iteratedFDerivWithin_bump_smul_comp_le hf hm y₀
  refine ⟨V, hV, C, fun k x hx hxV => ?_⟩
  have h := ((contDiff_scaledBumpFst (E := E) (n := n) (negTwoPowNode k)).contDiffOn).smul
    (hf.comp_smulFst (negTwoPowNode_neg k))
  have : reflectionTerm f k = reflectionWeight k •
      fun y => scaledBumpFst E (negTwoPowNode k) y • f (smulFst (negTwoPowNode k) y) := rfl
  rw [this, iteratedFDerivWithin_const_smul_apply
    (f := fun y => scaledBumpFst E (negTwoPowNode k) y • f (smulFst (negTwoPowNode k) y))
    ((h.of_le (mod_cast hm)) x hx) uniqueDiffOn_lowerHalfSpace hx, norm_smul, Real.norm_eq_abs,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC k x hx hxV) (abs_nonneg _)

variable [CompleteSpace F]

def reflectionExtension (f : ℝ × E → F) (x : ℝ × E) : F := ∑' k, reflectionTerm f k x

def termwiseDerivSeries (f : ℝ × E → F) (x : ℝ × E) : FormalMultilinearSeries ℝ (ℝ × E) F :=
  fun m => ∑' k, iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) x

theorem summable_iteratedFDerivWithin_reflectionTerm {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) {x : ℝ × E}
    (hx : x ∈ lowerHalfSpace E) :
    Summable fun k => iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) x := by
  obtain ⟨V, hV, C, hC⟩ := exists_nhds_bound_reflectionTerm hf hm x.2
  exact .of_norm_bounded ((summable_abs_reflectionWeight_mul_pow m).mul_left C) fun k =>
    hC k x hx (mem_of_mem_nhds hV)

theorem continuousOn_termwiseDerivSeries {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) :
    ContinuousOn (fun x => termwiseDerivSeries f x m) (lowerHalfSpace E) := by
  refine continuousOn_of_locally_continuousOn fun x hx => ?_
  obtain ⟨V, hV, C, hC⟩ := exists_nhds_bound_reflectionTerm hf hm x.2
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
  refine ⟨Prod.snd ⁻¹' V', hV'o.preimage continuous_snd, hxV', ?_⟩
  exact continuousOn_tsum
    (fun k => ((contDiffOn_reflectionTerm hf k).continuousOn_iteratedFDerivWithin (mod_cast hm)
      uniqueDiffOn_lowerHalfSpace).mono inter_subset_left)
    ((summable_abs_reflectionWeight_mul_pow m).mul_left C) fun k y hy => hC k y hy.1 (hV'V hy.2)

theorem hasFDerivAt_termwiseDerivSeries {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : ((m + 1 : ℕ) : ℕ∞) ≤ n) {x : ℝ × E}
    (hx : x.1 < 0) :
    HasFDerivAt (fun y => termwiseDerivSeries f y m) (termwiseDerivSeries f x (m + 1)).curryLeft x := by
  have hm0 : (m : ℕ∞) ≤ n := le_trans (mod_cast m.le_succ) hm
  have hmlt : (m : WithTop ℕ∞) < n := by
    have : (m : ℕ∞) < n := (ENat.add_one_le_iff (ENat.coe_ne_top m)).1 (mod_cast hm)
    exact_mod_cast this
  have hxs : x ∈ lowerHalfSpace E := le_of_lt hx
  obtain ⟨V, hV, C, hC⟩ := exists_nhds_bound_reflectionTerm hf hm x.2
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  let t : Set (ℝ × E) := Iio 0 ×ˢ Metric.ball x.2 r
  have ht : IsOpen t := isOpen_Iio.prod Metric.isOpen_ball
  have htc : IsPreconnected t := ((convex_Iio 0).prod (convex_ball x.2 r)).isPreconnected
  have hxt : x ∈ t := ⟨hx, Metric.mem_ball_self hr⟩
  have hts : t ⊆ lowerHalfSpace E := fun z hz => le_of_lt (show z.1 < 0 from hz.1)
  have htn : ∀ z ∈ t, lowerHalfSpace E ∈ 𝓝 z := fun z hz => mem_of_superset (ht.mem_nhds hz) hts
  have A : ∀ k, ∀ z ∈ t, HasFDerivAt
      (fun y => iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) y)
      (iteratedFDerivWithin ℝ (m + 1) (reflectionTerm f k) (lowerHalfSpace E) z).curryLeft z :=
    fun k z hz => (((contDiffOn_reflectionTerm hf k).ftaylorSeriesWithin
      uniqueDiffOn_lowerHalfSpace).fderivWithin m hmlt z (hts hz)).hasFDerivAt (htn z hz)
  have hsum := summable_iteratedFDerivWithin_reflectionTerm hf hm hxs
  have B := hasFDerivAt_tsum_of_isPreconnected ((summable_abs_reflectionWeight_mul_pow (m + 1)).mul_left C)
    ht htc A (fun k z hz => by
      rw [ContinuousMultilinearMap.curryLeft_norm]; exact hC k z (hts hz) (hrV hz.2)) hxt
    (summable_iteratedFDerivWithin_reflectionTerm hf hm0 hxs) hxt
  refine B.congr_fderiv ?_
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => ℝ × E) F →L[ℝ]
      (ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × E) F :=
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) F
      ).toContinuousLinearEquiv : _ →L[ℝ] _)
  have hL : ∀ A, L A = A.curryLeft := fun A => by
    refine ContinuousLinearMap.ext fun y => ContinuousMultilinearMap.ext fun v => ?_
    simp [L]
  have hLs := L.map_tsum hsum
  simp only [hL] at hLs
  exact hLs.symm

theorem hasFDerivWithinAt_termwiseDerivSeries {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : ((m + 1 : ℕ) : ℕ∞) ≤ n) {x : ℝ × E}
    (hx : x ∈ lowerHalfSpace E) :
    HasFDerivWithinAt (fun y => termwiseDerivSeries f y m) (termwiseDerivSeries f x (m + 1)).curryLeft
      (lowerHalfSpace E) x := by
  have hm0 : (m : ℕ∞) ≤ n := le_trans (mod_cast m.le_succ) hm
  let O : Set (ℝ × E) := Iio 0 ×ˢ univ
  have hO : IsOpen O := isOpen_Iio.prod isOpen_univ
  have hOc : Convex ℝ O := (convex_Iio 0).prod convex_univ
  have hcl : closure O = lowerHalfSpace E := by
    rw [closure_prod_eq, closure_Iio, closure_univ, lowerHalfSpace_eq_prod]
  have hOs : O ⊆ lowerHalfSpace E := hcl ▸ subset_closure
  rw [← hcl]
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × E) F
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv ?_ hOc hO ?_ ?_
  · exact fun z hz => (hasFDerivAt_termwiseDerivSeries hf hm hz.1).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [hcl] at hy
    exact ((continuousOn_termwiseDerivSeries hf hm0) y hy).mono hOs
  · have hcont : ContinuousWithinAt (fun y => e (termwiseDerivSeries f y (m + 1))) O x :=
      e.continuous.continuousAt.comp_continuousWithinAt
        (((continuousOn_termwiseDerivSeries hf hm) x hx).mono hOs)
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hasFDerivAt_termwiseDerivSeries hf hm hy.1).fderiv.symm

theorem reflectionSeries_isDerivSeries_on_lowerHalf {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) :
    HasFTaylorSeriesUpToOn n (reflectionExtension f) (termwiseDerivSeries f) (lowerHalfSpace E) := by
  refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => continuousOn_termwiseDerivSeries hf (mod_cast hm)⟩
  · have hS := (summable_iteratedFDerivWithin_reflectionTerm hf (m := 0) (by simp) hx).hasSum
    have h0 := ContinuousMultilinearMap.hasSum_eval hS 0
    simp only [iteratedFDerivWithin_zero_apply] at h0
    rw [ContinuousMultilinearMap.curry0_apply]
    exact h0.tsum_eq.symm
  · have hm' : ((m + 1 : ℕ) : ℕ∞) ≤ n := by
      have := ENat.add_one_natCast_le_withTop_of_lt hm
      exact_mod_cast this
    exact hasFDerivWithinAt_termwiseDerivSeries hf hm' hx

theorem termwiseDerivSeries_eq_of_fst_eq_zero {n : ℕ∞} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (upperHalfSpace E)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) {x : ℝ × E}
    (hx : x.1 = 0) :
    termwiseDerivSeries f x m = iteratedFDerivWithin ℝ m f (upperHalfSpace E) x := by
  have hxs : x ∈ lowerHalfSpace E := le_of_eq hx
  have hm' : (m : WithTop ℕ∞) ≤ n := mod_cast hm
  have h1 : ∀ k, iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) x =
      reflectionWeight k • (iteratedFDerivWithin ℝ m f (upperHalfSpace E) x).compContinuousLinearMap
        fun _ => smulFst (negTwoPowNode k) := by
    intro k
    have hG : ContDiffOn ℝ n (fun y => f (smulFst (negTwoPowNode k) y)) (lowerHalfSpace E) :=
      hf.comp_smulFst (negTwoPowNode_neg k)
    have hev : ∀ᶠ y in 𝓝 x, |negTwoPowNode k * y.1| < 1 := by
      have hc : Continuous fun y : ℝ × E => |negTwoPowNode k * y.1| := by fun_prop
      exact hc.continuousAt.eventually_lt_const
        (show |negTwoPowNode k * x.1| < 1 by rw [hx, mul_zero, abs_zero]; exact one_pos)
    have heq : reflectionTerm f k =ᶠ[𝓝[lowerHalfSpace E] x]
        (reflectionWeight k • fun y => f (smulFst (negTwoPowNode k) y)) := by
      refine mem_nhdsWithin_of_mem_nhds (hev.mono fun y hy => ?_)
      simp only [reflectionTerm, scaledBumpFst, Pi.smul_apply, standardBump_eq_one hy.le, one_smul]
    have hx1 : |negTwoPowNode k * x.1| ≤ 1 := by rw [hx, mul_zero, abs_zero]; exact zero_le_one
    have hxx : reflectionTerm f k x = (reflectionWeight k • fun y => f (smulFst (negTwoPowNode k) y)) x := by
      simp only [reflectionTerm, scaledBumpFst, Pi.smul_apply, standardBump_eq_one hx1, one_smul]
    rw [heq.iteratedFDerivWithin_eq hxx,
      iteratedFDerivWithin_const_smul_apply ((hG.of_le hm') x hxs) uniqueDiffOn_lowerHalfSpace hxs,
      iteratedFDerivWithin_lowerHalfSpace_comp_smulFst hf (negTwoPowNode_neg k) hxs hm',
      smulFst_apply_of_fst_eq_zero _ hx]
  have hS := (summable_iteratedFDerivWithin_reflectionTerm hf hm hxs).hasSum
  ext v
  have hv : HasSum (fun k => iteratedFDerivWithin ℝ m (reflectionTerm f k) (lowerHalfSpace E) x v)
      (termwiseDerivSeries f x m v) := ContinuousMultilinearMap.hasSum_eval hS v
  simp_rw [h1, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at hv
  exact hv.unique (hasSum_smul_apply_smulFst reflectionWeight negTwoPowNode
    (fun j _ => hasSum_reflectionWeight_mul_pow j) _ v)

theorem exists_contDiff_extension_halfSpace (n : ℕ∞) (f : ℝ × E → F)
    (hf : ContDiffOn ℝ n f (Ici 0 ×ˢ univ)) :
    ∃ g : ℝ × E → F, ContDiff ℝ n g ∧ EqOn g f (Ici 0 ×ˢ univ) := by
  classical
  rw [← upperHalfSpace_eq_prod] at hf ⊢
  have hT := reflectionSeries_isDerivSeries_on_lowerHalf hf
  refine ⟨(upperHalfSpace E).piecewise f (reflectionExtension f), ?_, fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  refine ContDiff.piecewise_of_iteratedFDerivWithin_eq hf hT.contDiffOn isClosed_upperHalfSpace
    isClosed_lowerHalfSpace uniqueDiffOn_upperHalfSpace uniqueDiffOn_lowerHalfSpace upperHalfSpace_union_lowerHalfSpace
    fun x hx m hm => ?_
  rw [← hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hm) uniqueDiffOn_lowerHalfSpace hx.2,
    termwiseDerivSeries_eq_of_fst_eq_zero hf hm (fst_eq_zero_of_mem_inter hx)]

end

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def splitFirstCoord (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, WithLp.toLp 2 fun j : Fin m => y j.succ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
      map_add' := fun y z => by ext <;> simp
      map_smul' := fun c y => by ext <;> simp
      left_inv := fun y => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext <;> simp }

@[simp] theorem splitFirstCoord_apply_fst {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitFirstCoord m y).1 = y 0 := rfl

theorem splitFirstCoord_symm_apply_zero {m : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    ((splitFirstCoord m).symm p) 0 = p.1 := by
  conv_rhs => rw [← (splitFirstCoord m).apply_symm_apply p]
  rfl

theorem exists_contDiff_extension_modelHalfSpace {m : ℕ} (n : ℕ∞)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → F)
    (hf : ContDiffOn ℝ n f {y | 0 ≤ y 0}) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → F, ContDiff ℝ n g ∧ EqOn g f {y | 0 ≤ y 0} := by
  let Ψ := splitFirstCoord m
  have hf' : ContDiffOn ℝ n (f ∘ Ψ.symm) (Ici 0 ×ˢ univ) :=
    hf.comp Ψ.symm.contDiff.contDiffOn fun p hp => by
      show 0 ≤ (Ψ.symm p) 0
      rw [splitFirstCoord_symm_apply_zero]; exact hp.1
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_halfSpace n (f ∘ Ψ.symm) hf'
  refine ⟨g ∘ Ψ, hg.comp Ψ.contDiff, fun y hy => ?_⟩
  have hΨy : Ψ y ∈ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m))) := ⟨hy, mem_univ _⟩
  simp only [Function.comp_apply, hgf hΨy, ContinuousLinearEquiv.symm_apply_apply]

end

end ClassicalDifferentialTopology.ClassicalTopology.HalfSpaceExtension
