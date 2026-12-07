import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open InnerProductScale
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

lemma levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

lemma hasDerivAt_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • b) b s := by
  simpa using ((hasDerivAt_id s).smul_const b).const_add a

lemma isBoundedLinear_apply_of_isBoundedBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) : σ'.IsBoundedLinear σ'' j k (Q u) := by
  obtain ⟨C, hC⟩ := hQ
  exact ⟨C * σ.levelNorm i u, fun v => hC u v⟩

section
variable [Fact ContinuousExtensionProperties]

lemma levelNorm_mono (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u := by
  obtain ⟨-, -, -, -, c5, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact c5 u h

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := by
  obtain ⟨-, -, -, -, -, c6, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact (c6 h).1 u

lemma inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 := by
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact c7

lemma toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma continuousExtension_toCompletedLevel {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact c8 P hP u

lemma isBoundedLinear_and_continuousExtension_eq {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k)
    (hT : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, c10, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact c10 P T hT

lemma continuousExtension_add {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P P' : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P)
    (hP' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + P') ∧ σ.continuousExtension σ' j k (P + P') = σ.continuousExtension σ' j k P + σ.continuousExtension σ' j k P' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c11, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  simpa only [one_smul] using c11 P P' 1 hP hP'

lemma bilinearExtension_toCompletedLevel {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c12⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' i j
  exact (c12 S'' σ'' k).2.1 Q hQ u v

lemma inclusion_comp_inclusion (σ : InnerProductScale S) {a b c : ℕ} (hbc : c ≤ b) (hab : b ≤ a) :
    σ.inclusion b c ∘L σ.inclusion a b = σ.inclusion a c := by
  have h := (isBoundedLinear_and_continuousExtension_eq (σ := σ) (σ' := σ) (j := a) (k := c) (P := LinearMap.id)
    (σ.inclusion b c ∘L σ.inclusion a b) (fun u => by
      simp only [ContinuousLinearMap.comp_apply, inclusion_toCompletedLevel σ hab, inclusion_toCompletedLevel σ hbc, LinearMap.id_apply])).2
  exact h.symm

lemma isBoundedLinear_mono {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j j' k : ℕ} {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P)
    (h : j ≤ j') : σ.IsBoundedLinear σ' j' k P := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := hC u
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _)
    _ ≤ max C 0 * σ.levelNorm j' u := mul_le_mul_of_nonneg_left (levelNorm_mono σ h u) (le_max_right _ _)

lemma isBoundedBilinear_mono {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i i' j j' k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j') :
    σ.IsBoundedBilinear σ' σ'' i' j' k Q := by
  obtain ⟨C, hC⟩ := hQ
  refine ⟨max C 0, fun u v => ?_⟩
  have h0 := le_max_right C 0
  calc σ''.levelNorm k (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _))
        (levelNorm_nonneg _ _ _)
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v :=
      mul_le_mul (mul_le_mul_of_nonneg_left (levelNorm_mono σ hi u) h0) (levelNorm_mono σ' hj v)
        (levelNorm_nonneg _ _ _) (mul_nonneg h0 (levelNorm_nonneg _ _ _))

lemma isBoundedBilinear_of_isTameBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (hQ : σ.IsTameBilinear σ' σ'' Q) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) : σ.IsBoundedBilinear σ' σ'' m m j Q :=
  isBoundedBilinear_mono (hQ m j hm hj).1 le_rfl hj

end
end CompletedThickeningTransversality
end MonopoleEquations
