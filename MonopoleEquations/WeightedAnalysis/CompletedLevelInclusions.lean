import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace GaugeFixedZeroRegularity

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [hE : Fact ContinuousExtensionProperties]
include hE

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

lemma norm_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u

lemma levelNorm_mono (σ : InnerProductScale S) {k j : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

lemma inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

lemma inclusion_self_apply (σ : InnerProductScale S) (k : ℕ) (x : σ.CompletedLevel k) : σ.inclusion k k x = x := by
  rw [inclusion_self]; rfl

lemma continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

lemma bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

lemma inclusion_inclusion (σ : InnerProductScale S) {j l k : ℕ} (h1 : l ≤ j) (h2 : k ≤ l) (w : σ.CompletedLevel j) :
    σ.inclusion l k (σ.inclusion j l w) = σ.inclusion j k w := by
  refine (denseRange_toCompletedLevel σ j).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [inclusion_toCompletedLevel σ h1, inclusion_toCompletedLevel σ h2, inclusion_toCompletedLevel σ (h2.trans h1)]

lemma inclusion_injective (σ : InnerProductScale S) (hI : σ.HasInjectiveInclusion) [hF : Fact InclusionProperties] {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  ((Fact.out : InclusionProperties) S σ).1 hI j k h

lemma isBoundedLinear_mono (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) : σ.IsBoundedLinear σ' j' k' P := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k' (P u) ≤ σ'.levelNorm k (P u) := levelNorm_mono σ' hk _
    _ ≤ C * σ.levelNorm j u := hC u
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ max C 0 * σ.levelNorm j' u := mul_le_mul_of_nonneg_left (levelNorm_mono σ hj _) (le_max_right _ _)

lemma isBoundedBilinear_mono (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k i' j' k' : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j') (hk : k' ≤ k) :
    σ.IsBoundedBilinear σ' σ'' i' j' k' Q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u v => ?_⟩
  have h0 : ∀ (τ : InnerProductScale S) l w, 0 ≤ τ.levelNorm l w := fun _ _ _ => Real.sqrt_nonneg _
  have h0' : ∀ (τ : InnerProductScale S') l w, 0 ≤ τ.levelNorm l w := fun _ _ _ => Real.sqrt_nonneg _
  calc σ''.levelNorm k' (Q u v) ≤ σ''.levelNorm k (Q u v) := levelNorm_mono σ'' hk _
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _ _ _)) (h0' _ _ _)
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v :=
        mul_le_mul (mul_le_mul_of_nonneg_left (levelNorm_mono σ hi _) (le_max_right _ _)) (levelNorm_mono σ' hj _)
          (h0' _ _ _) (mul_nonneg (le_max_right _ _) (h0 _ _ _))

lemma inclusion_continuousExtension_inclusion (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) (x : σ.CompletedLevel j') :
    σ'.inclusion k k' (σ.continuousExtension σ' j k P (σ.inclusion j' j x)) = σ.continuousExtension σ' j' k' P x := by
  have h' := isBoundedLinear_mono σ σ' P h hj hk
  refine (denseRange_toCompletedLevel σ j').induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [inclusion_toCompletedLevel σ hj, continuousExtension_toCompletedLevel σ σ' P h, inclusion_toCompletedLevel σ' hk, continuousExtension_toCompletedLevel σ σ' P h']

lemma inclusion_bilinearExtension_inclusion (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k i' j' k' : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j') (hk : k' ≤ k)
    (x : σ.CompletedLevel i') (y : σ'.CompletedLevel j') :
    σ''.inclusion k k' (σ.bilinearExtension σ' σ'' i j k Q (σ.inclusion i' i x) (σ'.inclusion j' j y)) =
      σ.bilinearExtension σ' σ'' i' j' k' Q x y := by
  have h' := isBoundedBilinear_mono σ σ' σ'' Q h hi hj hk
  have key : ∀ u : S, ∀ y : σ'.CompletedLevel j', σ''.inclusion k k' (σ.bilinearExtension σ' σ'' i j k Q (σ.inclusion i' i (σ.toCompletedLevel i' u))
      (σ'.inclusion j' j y)) = σ.bilinearExtension σ' σ'' i' j' k' Q (σ.toCompletedLevel i' u) y := by
    intro u y
    refine (denseRange_toCompletedLevel σ' j').induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    rw [inclusion_toCompletedLevel σ hi, inclusion_toCompletedLevel σ' hj, bilinearExtension_toCompletedLevel σ σ' σ'' Q h, inclusion_toCompletedLevel σ'' hk, bilinearExtension_toCompletedLevel σ σ' σ'' Q h']
  refine (denseRange_toCompletedLevel σ i').induction_on x (isClosed_eq ?_ ?_) fun u => key u y
  · exact (σ''.inclusion k k').continuous.comp
      (((ContinuousLinearMap.apply ℝ _ (σ'.inclusion j' j y)).continuous.comp
        (σ.bilinearExtension σ' σ'' i j k Q).continuous).comp (σ.inclusion i' i).continuous)
  · exact (ContinuousLinearMap.apply ℝ _ y).continuous.comp (σ.bilinearExtension σ' σ'' i' j' k' Q).continuous

lemma inclusion_continuousExtension_succ (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S')
    (h1 : σ.IsBoundedLinear σ' (j + 1) (k + 1) P) (h2 : σ.IsBoundedLinear σ' j k P) (x : σ.CompletedLevel (j + 1)) :
    σ'.inclusion (k + 1) k (σ.continuousExtension σ' (j + 1) (k + 1) P x) = σ.continuousExtension σ' j k P (σ.inclusion (j + 1) j x) := by
  have e1 := inclusion_continuousExtension_inclusion σ σ' P h1 le_rfl (Nat.le_succ k) x
  have e2 := inclusion_continuousExtension_inclusion σ σ' P h2 (Nat.le_succ j) le_rfl x
  rw [inclusion_self_apply] at e1 e2
  rw [e1, e2]

lemma inclusion_bilinearExtension_succ (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (Q : S →ₗ[ℝ] S →ₗ[ℝ] S')
    (h1 : σ.IsBoundedBilinear σ σ' (j + 1) (j + 1) (k + 1) Q) (h2 : σ.IsBoundedBilinear σ σ' j j k Q) (x y : σ.CompletedLevel (j + 1)) :
    σ'.inclusion (k + 1) k (σ.bilinearExtension σ σ' (j + 1) (j + 1) (k + 1) Q x y) =
      σ.bilinearExtension σ σ' j j k Q (σ.inclusion (j + 1) j x) (σ.inclusion (j + 1) j y) := by
  have e1 := inclusion_bilinearExtension_inclusion σ σ σ' Q h1 le_rfl le_rfl (Nat.le_succ k) x y
  have e2 := inclusion_bilinearExtension_inclusion σ σ σ' Q h2 (Nat.le_succ j) (Nat.le_succ j) le_rfl x y
  rw [inclusion_self_apply, inclusion_self_apply] at e1
  rw [inclusion_self_apply] at e2
  rw [e1, e2]

lemma isBoundedLinear_add (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P P' : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (h' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P + P') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun u => ?_⟩
  have : σ'.levelNorm k ((P + P') u) ≤ σ'.levelNorm k (P u) + σ'.levelNorm k (P' u) := by
    rw [← norm_toCompletedLevel, ← norm_toCompletedLevel, ← norm_toCompletedLevel, LinearMap.add_apply, map_add]
    exact norm_add_le _ _
  linarith [hC u, hC' u]

end GaugeFixedZeroRegularity
end MonopoleEquations
