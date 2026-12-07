import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace ShiftedSecondOrderInvertibility
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem denseRange_toCompletedLevel (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (he S σ S σ k k).2.2.1

theorem toCompletedLevel_injective (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  (he S σ S σ k k).2.2.2.1

theorem inner_toCompletedLevel (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  (he S σ S σ k k).2.1 u v

theorem levelNorm_le_of_le (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u :=
  (he S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_toCompletedLevel (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((he S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem inclusion_self (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  (he S σ S σ k k).2.2.2.2.2.2.1

theorem continuousExtension_toCompletedLevel (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (he S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem bilinearExtension_toCompletedLevel (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((he S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

theorem inclusion_inclusion (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k l : ℕ} (hkj : k ≤ j) (hlk : l ≤ k) (x : σ.CompletedLevel j) :
    σ.inclusion k l (σ.inclusion j k x) = σ.inclusion j l x := by
  have hd := denseRange_toCompletedLevel he σ j
  have : ∀ x, σ.inclusion k l (σ.inclusion j k x) = σ.inclusion j l x := fun x =>
    hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => by
      rw [inclusion_toCompletedLevel he σ hkj, inclusion_toCompletedLevel he σ hlk, inclusion_toCompletedLevel he σ (hlk.trans hkj)])
  exact this x

theorem inclusion_injective (hi : InclusionProperties) {σ : InnerProductScale S} (hσ : σ.HasInjectiveInclusion) {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  (hi S σ).1 hσ j k h

theorem isBoundedBilinear_mono_second (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j j' k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (hj : j ≤ j') :
    σ.IsBoundedBilinear σ' σ'' i j' k Q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u v => (hC u v).trans ?_⟩
  have h1 := levelNorm_nonneg σ i u
  have h2 := levelNorm_nonneg σ' j v
  have h3 := levelNorm_le_of_le he σ' hj v
  calc C * σ.levelNorm i u * σ'.levelNorm j v ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1) h2
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j' v :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_max_right _ _) h1)

theorem apply_of_isClosed_of_denseRange_prod {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι₁ : A → X} {ι₂ : B → Y}
    (h₁ : DenseRange ι₁) (h₂ : DenseRange ι₂) {p : X → Y → Prop}
    (hp : IsClosed {q : X × Y | p q.1 q.2}) (h : ∀ a b, p (ι₁ a) (ι₂ b)) (x : X) (y : Y) : p x y :=
  (h₁.prodMap h₂).induction_on (p := fun q => p q.1 q.2) (x, y) hp (fun q => h q.1 q.2)

theorem bilinearExtension_eq_comp_inclusion (he : ContinuousExtensionProperties) {σX : InnerProductScale S} {σ : InnerProductScale S'} {σ' : InnerProductScale S''} {i j j' k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σX.IsBoundedBilinear σ σ' i j k Q) (h' : σX.IsBoundedBilinear σ σ' i j' k Q)
    (hj : j ≤ j') (x : σX.CompletedLevel i) :
    σX.bilinearExtension σ σ' i j' k Q x = (σX.bilinearExtension σ σ' i j k Q x).comp (σ.inclusion j' j) := by
  ext y
  rw [ContinuousLinearMap.comp_apply]
  refine apply_of_isClosed_of_denseRange_prod (p := fun x y => σX.bilinearExtension σ σ' i j' k Q x y = σX.bilinearExtension σ σ' i j k Q x (σ.inclusion j' j y))
    (denseRange_toCompletedLevel he σX i) (denseRange_toCompletedLevel he σ j') (isClosed_eq ?_ ?_) (fun u v => ?_) x y
  · exact (σX.bilinearExtension σ σ' i j' k Q).continuous₂
  · exact (σX.bilinearExtension σ σ' i j k Q).continuous₂.comp (continuous_fst.prodMk ((σ.inclusion j' j).continuous.comp continuous_snd))
  · rw [inclusion_toCompletedLevel he σ hj, bilinearExtension_toCompletedLevel he h, bilinearExtension_toCompletedLevel he h']

end ShiftedSecondOrderInvertibility
end MonopoleEquations
