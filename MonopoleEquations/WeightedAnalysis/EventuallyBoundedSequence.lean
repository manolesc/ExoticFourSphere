import Mathlib
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProperGaugeAction

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def IsEventuallyBounded {E : Type} [NormedAddCommGroup E] (a : ℕ → E) : Prop := ∃ B : ℝ, ∀ᶠ n in atTop, ‖a n‖ ≤ B

omit [NormedSpace ℝ E] in
lemma IsEventuallyBounded.of_tendsto {a : ℕ → E} {x : E} (h : Tendsto a atTop (𝓝 x)) : IsEventuallyBounded a :=
  ⟨‖x‖ + 1, (h.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))).mono fun _ h => h.le⟩

omit [NormedSpace ℝ E] in
lemma IsEventuallyBounded.sub {a b : ℕ → E} (ha : IsEventuallyBounded a) (hb : IsEventuallyBounded b) : IsEventuallyBounded fun n => a n - b n := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with n h1 h2
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

omit [NormedSpace ℝ E] in
lemma IsEventuallyBounded.comp_tendsto_atTop {a : ℕ → E} (ha : IsEventuallyBounded a) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsEventuallyBounded fun n => a (φ n) := by
  obtain ⟨A, hA⟩ := ha
  exact ⟨A, hφ.eventually hA⟩

lemma IsEventuallyBounded.clm_apply {T : ℕ → E →L[ℝ] F} {a : ℕ → E} (hT : IsEventuallyBounded T) (ha : IsEventuallyBounded a) : IsEventuallyBounded fun n => T n (a n) := by
  obtain ⟨A, hA⟩ := hT
  obtain ⟨B, hB⟩ := ha
  refine ⟨A * B, ?_⟩
  filter_upwards [hA, hB] with n h1 h2
  exact ((T n).le_opNorm _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

lemma IsEventuallyBounded.bilinear_apply (M : E →L[ℝ] F →L[ℝ] G) {a : ℕ → E} {b : ℕ → F} (ha : IsEventuallyBounded a) (hb : IsEventuallyBounded b) :
    IsEventuallyBounded fun n => M (a n) (b n) :=
  IsEventuallyBounded.clm_apply (IsEventuallyBounded.clm_apply (T := fun _ => M) (IsEventuallyBounded.of_tendsto tendsto_const_nhds) ha) hb

lemma isEventuallyBounded_of_norm_le {N : ℕ → E →L[ℝ] F} {N0 : E →L[ℝ] F} {K : E →L[ℝ] G} {C : ℝ} (hC : 0 ≤ C)
    (hN : Tendsto N atTop (𝓝 N0)) (est : ∀ x, ‖x‖ ≤ C * (‖N0 x‖ + ‖K x‖)) {a : ℕ → E}
    (h1 : IsEventuallyBounded fun n => N n (a n)) (h2 : IsEventuallyBounded fun n => K (a n)) : IsEventuallyBounded a := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  have h0 : Tendsto (fun n => C * ‖N0 - N n‖) atTop (𝓝 (C * ‖N0 - N0‖)) :=
    ((tendsto_const_nhds.sub hN).norm).const_mul C
  rw [sub_self, norm_zero, mul_zero] at h0
  have h3 := h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨2 * (C * (A + B)), ?_⟩
  filter_upwards [hA, hB, h3] with n h1 h2 h3
  have e1 : ‖N0 (a n)‖ ≤ A + ‖N0 - N n‖ * ‖a n‖ := by
    have : N0 (a n) = N n (a n) + (N0 - N n) (a n) := by simp
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h1 ((N0 - N n).le_opNorm _))
  have e2 := est (a n)
  have e3 : C * (‖N0 (a n)‖ + ‖K (a n)‖) ≤ C * (A + ‖N0 - N n‖ * ‖a n‖ + B) := by
    gcongr
  have e4 : C * ‖N0 - N n‖ * ‖a n‖ ≤ 1 / 2 * ‖a n‖ := by
    gcongr
  nlinarith

lemma exists_tendsto_of_norm_le [CompleteSpace E] {N : ℕ → E →L[ℝ] F} {N0 : E →L[ℝ] F} {K : E →L[ℝ] G} {C : ℝ}
    (hC : 0 ≤ C) (hN : Tendsto N atTop (𝓝 N0)) (est : ∀ x, ‖x‖ ≤ C * (‖N0 x‖ + ‖K x‖)) {a : ℕ → E}
    (ha : IsEventuallyBounded a) {y : F} {z : G} (h1 : Tendsto (fun n => N n (a n)) atTop (𝓝 y))
    (h2 : Tendsto (fun n => K (a n)) atTop (𝓝 z)) : ∃ x, Tendsto a atTop (𝓝 x) := by
  obtain ⟨A, hA⟩ := ha
  have h0 : Tendsto (fun n => ‖N0 - N n‖ * A) atTop (𝓝 (‖N0 - N0‖ * A)) :=
    ((tendsto_const_nhds.sub hN).norm).mul_const A
  rw [sub_self, norm_zero, zero_mul] at h0
  have h3 : Tendsto (fun n => (N0 - N n) (a n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hA] with n h
    exact ((N0 - N n).le_opNorm _).trans (by gcongr)
  have h4 : Tendsto (fun n => N0 (a n)) atTop (𝓝 (y + 0)) := by
    refine (h1.add h3).congr fun n => by simp
  have h5 : Tendsto (fun n => (N0.prod K) (a n)) atTop (𝓝 (y + 0, z)) := h4.prodMk_nhds h2
  have hanti : AntilipschitzWith (⟨2 * C, by positivity⟩ : NNReal) (N0.prod K) := by
    refine ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_
    have a1 : ‖N0 x‖ ≤ ‖(N0.prod K) x‖ := norm_fst_le ((N0.prod K) x)
    have a2 : ‖K x‖ ≤ ‖(N0.prod K) x‖ := norm_snd_le ((N0.prod K) x)
    have a3 : C * (‖N0 x‖ + ‖K x‖) ≤ C * (‖(N0.prod K) x‖ + ‖(N0.prod K) x‖) := by gcongr
    have := est x
    change ‖x‖ ≤ 2 * C * _
    linarith
  have hu := hanti.isUniformInducing (N0.prod K).uniformContinuous
  have hc : CauchySeq a := by
    have := h5.cauchySeq
    unfold CauchySeq at this ⊢
    rw [← hu.cauchy_map_iff, Filter.map_map]
    exact this
  exact cauchySeq_tendsto_of_complete hc

lemma exists_subseq_tendsto_of_isCompactOperator {K : E →L[ℝ] F} (hK : IsCompactOperator K) {a : ℕ → E} (ha : IsEventuallyBounded a) :
    ∃ (φ : ℕ → ℕ) (y : F), StrictMono φ ∧ Tendsto (fun n => K (a (φ n))) atTop (𝓝 y) := by
  obtain ⟨A, hA⟩ := ha
  have hc : IsCompact (closure (K '' Metric.closedBall 0 A)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (K : E →ₗ[ℝ] F)) hK A
  obtain ⟨y, -, φ, hφ, h⟩ := hc.tendsto_subseq' (x := fun n => K (a n))
    (hA.mono fun n h => subset_closure (mem_image_of_mem K (by simpa using h))).frequently
  exact ⟨φ, y, hφ, h⟩

lemma exists_local_inverse_mem_of_hasStrictFDerivAt [CompleteSpace E] {f : E → E} (hf : HasStrictFDerivAt f (1 : E →L[ℝ] E) 0)
    {S R : Set E} (hR : IsClosed R) {ε : ℝ} (hε : 0 < ε) (h : ∀ η, ‖η‖ < ε → f η ∈ S → η ∈ R) :
    ∃ ψ : E → E, Tendsto ψ (𝓝 (f 0)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝 (f 0), a ∈ closure S → f (ψ a) = a ∧ ψ a ∈ R := by
  have hf' : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := hf
  set e := hf'.toOpenPartialHomeomorph f with he
  have hs : (0 : E) ∈ e.source := hf'.mem_toOpenPartialHomeomorph_source
  have ht : f 0 ∈ e.target := hf'.image_mem_toOpenPartialHomeomorph_target
  have hT : Tendsto e.symm (𝓝 (f 0)) (𝓝 0) := hf'.localInverse_tendsto
  refine ⟨e.symm, hT, ?_⟩
  have h1 : ∀ᶠ a in 𝓝 (f 0), a ∈ e.target ∧ ‖e.symm a‖ < ε := by
    refine Filter.Eventually.and (e.open_target.mem_nhds ht) ?_
    have := hT.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [h1, h1.eventually_nhds] with a ha ha' hc
  refine ⟨e.right_inv ha.1, ?_⟩
  refine hR.mem_of_frequently_of_tendsto ?_ (e.continuousAt_symm ha.1)
  refine ((mem_closure_iff_frequently.1 hc).and_eventually ha').mono fun b hb => ?_
  refine h _ hb.2.2 ?_
  have : f (e.symm b) = b := e.right_inv hb.2.1
  rw [this]
  exact hb.1

lemma hasStrictFDerivAt_exp_apply [CompleteSpace E] (M : E →L[ℝ] E →L[ℝ] E) (o : E) (h : ∀ x, M x o = x) :
    HasStrictFDerivAt (fun η => NormedSpace.exp (M η) o) (1 : E →L[ℝ] E) 0 := by
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (M 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have h2 := (ContinuousLinearMap.apply ℝ E o).hasStrictFDerivAt.comp 0
    (h1.comp 0 M.hasStrictFDerivAt)
  refine h2.congr_fderiv ?_
  ext x
  simp [h]
end
end ProperGaugeAction
end MonopoleEquations
