import MonopoleEquations.BundlePairOrientation.OrientationSign
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace OrientationSignConjugationInvariance
open InnerProductScale
variable {S S' S'' S₁ S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₁'] [Module ℝ S₁']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_neg (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k (-u) = σ.levelNorm k u := by
  simp [InnerProductScale.levelNorm]

theorem exists_pos_levelNorm_le_of_isBoundedLinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) :
    ∃ C > 0, ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u => ?_⟩
  exact (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg σ j u))

theorem isBoundedLinear_neg {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) :
    σ.IsBoundedLinear σ' j k (-P) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun u => by rw [LinearMap.neg_apply, levelNorm_neg]; exact hC u⟩

section
variable [Fact ContinuousExtensionProperties]

theorem levelNorm_mono (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem continuousExtension_unique (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (h : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) :
    σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 P T h

theorem continuousExtension_add_smul (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'} (c : ℝ)
    (h : σ.IsBoundedLinear σ' j k P) (h' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + c • P') ∧
      σ.continuousExtension σ' j k (P + c • P') = σ.continuousExtension σ' j k P + c • σ.continuousExtension σ' j k P' :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' c h h'

theorem isBoundedLinear_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) : σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  ((((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).1

theorem isBoundedLinear_add {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (h' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P + P') := by
  have := (continuousExtension_add_smul σ σ' 1 h h').1
  rwa [one_smul] at this

theorem isBoundedLinear_sub {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (h' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P - P') := by
  have := (continuousExtension_add_smul σ σ' (-1) h h').1
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem isBoundedLinear_mono {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j j' k : ℕ} {P : S →ₗ[ℝ] S'} (hj : j ≤ j')
    (h : σ.IsBoundedLinear σ' j k P) : σ.IsBoundedLinear σ' j' k P := by
  obtain ⟨C, hC, hb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear h
  exact ⟨C, fun u => (hb u).trans (mul_le_mul_of_nonneg_left (levelNorm_mono σ hj u) hC.le)⟩

theorem isOrderZero_comp_comp_symm {σ : InnerProductScale S} {σ' : InnerProductScale S'} {τ : InnerProductScale S₁} {τ' : InnerProductScale S₁'} {s : S ≃ₗ[ℝ] S₁}
    {r : S' ≃ₗ[ℝ] S₁'} {A : S →ₗ[ℝ] S'} (hs : σ.IsOrderZeroEquiv τ s) (hA : σ.IsOrderZero σ' A) (hr : σ'.IsOrderZeroEquiv τ' r) :
    τ.IsOrderZero τ' (r.toLinearMap ∘ₗ A ∘ₗ s.symm.toLinearMap) := fun k =>
  isBoundedLinear_comp τ σ' τ' (isBoundedLinear_comp τ σ σ' (hs.2 k) (hA k)) (hr.1 k)

end

theorem isFundamentalSeq_comp_of_levelNorm_le {σ : InnerProductScale S} {τ : InnerProductScale S'} {k : ℕ} {f : S →ₗ[ℝ] S'} {C : ℝ} (hC : 0 < C)
    (hf : ∀ u, τ.levelNorm k (f u) ≤ C * σ.levelNorm k u) {w : ℕ → S} (hw : σ.IsFundamentalSeq k w) :
    τ.IsFundamentalSeq k (f ∘ w) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hw (ε / C) (div_pos hε hC)
  refine ⟨N, fun m hm n hn => ?_⟩
  have := hN m hm n hn
  calc τ.levelNorm k ((f ∘ w) m - (f ∘ w) n) = τ.levelNorm k (f (w m - w n)) := by simp [map_sub]
    _ ≤ C * σ.levelNorm k (w m - w n) := hf _
    _ < C * (ε / C) := mul_lt_mul_of_pos_left this hC
    _ = ε := by field_simp

theorem tendsto_levelNorm_comp_of_levelNorm_le {σ : InnerProductScale S} {τ : InnerProductScale S'} {k : ℕ} {f : S →ₗ[ℝ] S'} {C : ℝ}
    (hf : ∀ u, τ.levelNorm k (f u) ≤ C * σ.levelNorm k u) {w : ℕ → S}
    (hw : Tendsto (fun n => σ.levelNorm k (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => τ.levelNorm k (f (w n))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => C * σ.levelNorm k (w n)) atTop (𝓝 0) := by simpa using hw.const_mul C
  exact squeeze_zero (fun n => levelNorm_nonneg τ k _) (fun n => hf _) h2

theorem isAdmissible_of_isOrderZeroEquiv {σ : InnerProductScale S} {τ : InnerProductScale S'} {s : S ≃ₗ[ℝ] S'} (hσ : σ.IsAdmissible)
    (hs : σ.IsOrderZeroEquiv τ s) : τ.IsAdmissible where
  hasCompactEmbedding := by
    intro k u C hu
    obtain ⟨D, hD, hDb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.2 (k + 1))
    obtain ⟨φ, hφ, hc⟩ := hσ.hasCompactEmbedding k (fun n => s.symm (u n)) (D * C)
      (fun n => (hDb (u n)).trans (mul_le_mul_of_nonneg_left (hu n) hD.le))
    obtain ⟨E, hE, hEb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.1 k)
    refine ⟨φ, hφ, ?_⟩
    have := isFundamentalSeq_comp_of_levelNorm_le hE hEb hc
    convert this using 1
    ext n; simp
  hasInjectiveInclusion := by
    intro k u hu h0
    obtain ⟨D, hD, hDb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.2 (k + 1))
    obtain ⟨D0, -, hD0b⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.2 k)
    obtain ⟨E, -, hEb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.1 (k + 1))
    have h1 : σ.IsFundamentalSeq (k + 1) (s.symm.toLinearMap ∘ u) := isFundamentalSeq_comp_of_levelNorm_le hD hDb hu
    have h2 := tendsto_levelNorm_comp_of_levelNorm_le hD0b h0
    have h3 := hσ.hasInjectiveInclusion k _ h1 h2
    have h4 := tendsto_levelNorm_comp_of_levelNorm_le hEb h3
    simpa using h4
  isCompleteAllLevels := by
    intro u hu
    have hc : ∀ k, σ.IsFundamentalSeq k (s.symm.toLinearMap ∘ u) := fun k => by
      obtain ⟨D, hD, hDb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.2 k)
      exact isFundamentalSeq_comp_of_levelNorm_le hD hDb (hu k)
    obtain ⟨t, ht⟩ := hσ.isCompleteAllLevels _ hc
    refine ⟨s t, fun k => ?_⟩
    obtain ⟨E, -, hEb⟩ := exists_pos_levelNorm_le_of_isBoundedLinear (hs.1 k)
    have := tendsto_levelNorm_comp_of_levelNorm_le (w := fun n => s.symm (u n) - t) hEb (ht k)
    simpa [map_sub] using this

theorem algebraicIndex_comp_comp_symm (P : S →ₗ[ℝ] S') (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁') :
    algebraicIndex (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) = algebraicIndex P := by
  have hk : LinearMap.ker (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) =
      (LinearMap.ker P).map s.toLinearMap := by
    ext x; simp [Submodule.mem_map_equiv]
  have hr : LinearMap.range (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) =
      (LinearMap.range P).map r.toLinearMap := by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range s.symm)]
  unfold algebraicIndex
  rw [hk, hr, LinearEquiv.finrank_map_eq,
    (Submodule.Quotient.equiv (LinearMap.range P) _ r rfl).finrank_eq]

end OrientationSignConjugationInvariance
end MonopoleEquations
