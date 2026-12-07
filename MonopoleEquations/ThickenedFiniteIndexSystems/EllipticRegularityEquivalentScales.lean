import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularityCompletedLevels
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleEllipticRegularity
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem exists_nonneg_bound_of_isBoundedLinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) :
    ∃ C, 0 ≤ C ∧ ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun u =>
    (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _))⟩

theorem isFundamentalSeq_of_isBoundedLinear_id {σ τ : InnerProductScale S} {k : ℕ} (h : σ.IsBoundedLinear τ k k LinearMap.id) {u : ℕ → S}
    (hc : σ.IsFundamentalSeq k u) : τ.IsFundamentalSeq k u := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_isBoundedLinear h
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (C + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 : τ.levelNorm k (u m - u n) ≤ C * σ.levelNorm k (u m - u n) := by simpa using hC (u m - u n)
  have h2 := hN m hm n hn
  have h3 := levelNorm_nonneg σ k (u m - u n)
  calc τ.levelNorm k (u m - u n) ≤ (C + 1) * σ.levelNorm k (u m - u n) := by nlinarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
    _ = ε := by field_simp

theorem tendsto_levelNorm_of_isBoundedLinear_id {σ τ : InnerProductScale S} {k : ℕ} (h : σ.IsBoundedLinear τ k k LinearMap.id) {v : ℕ → S}
    (hv : Tendsto (fun n => σ.levelNorm k (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => τ.levelNorm k (v n)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_isBoundedLinear h
  have hl : Tendsto (fun n => C * σ.levelNorm k (v n)) atTop (𝓝 0) := by simpa using hv.const_mul C
  exact squeeze_zero (fun n => levelNorm_nonneg τ k (v n)) (fun n => by simpa using hC (v n)) hl

theorem isAdmissible_of_isEquivalent {σ τ : InnerProductScale S} (hE : σ.IsEquivalent τ) (hσ : σ.IsAdmissible) : τ.IsAdmissible where
  hasCompactEmbedding := by
    intro k u C hu
    obtain ⟨B, hB0, hB⟩ := exists_nonneg_bound_of_isBoundedLinear (hE (k + 1)).2
    obtain ⟨φ, hφ, hc⟩ := hσ.hasCompactEmbedding k u (B * C) (fun n => by
      have := hB (u n)
      simp only [LinearMap.id_apply] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hu n) hB0))
    exact ⟨φ, hφ, isFundamentalSeq_of_isBoundedLinear_id (hE k).1 hc⟩
  hasInjectiveInclusion := by
    intro k u hc ht
    exact tendsto_levelNorm_of_isBoundedLinear_id (hE (k + 1)).1
      (hσ.hasInjectiveInclusion k u (isFundamentalSeq_of_isBoundedLinear_id (hE (k + 1)).2 hc) (tendsto_levelNorm_of_isBoundedLinear_id (hE k).2 ht))
  isCompleteAllLevels := by
    intro u hc
    obtain ⟨s, hs⟩ := hσ.isCompleteAllLevels u (fun k => isFundamentalSeq_of_isBoundedLinear_id (hE k).2 (hc k))
    exact ⟨s, fun k => tendsto_levelNorm_of_isBoundedLinear_id (hE k).1 (hs k)⟩

theorem exists_continuousLinearEquiv_of_isEquivalent (he : ContinuousExtensionProperties) {σ τ : InnerProductScale S} (hE : σ.IsEquivalent τ) (k : ℕ) :
    ∃ e : σ.CompletedLevel k ≃L[ℝ] τ.CompletedLevel k, ∀ u, e (σ.toCompletedLevel k u) = τ.toCompletedLevel k u := by
  have h1 := (hE k).1
  have h2 := (hE k).2
  have hgf : τ.continuousExtension σ k k LinearMap.id ∘L σ.continuousExtension τ k k LinearMap.id = 1 := by
    have : σ.continuousExtension σ k k LinearMap.id = τ.continuousExtension σ k k LinearMap.id ∘L σ.continuousExtension τ k k LinearMap.id :=
      continuousExtension_eq_of_apply_toCompletedLevel he _ (fun u => by simp [continuousExtension_toCompletedLevel he h1, continuousExtension_toCompletedLevel he h2])
    rw [← this]; exact inclusion_self he σ k
  have hfg : σ.continuousExtension τ k k LinearMap.id ∘L τ.continuousExtension σ k k LinearMap.id = 1 := by
    have : τ.continuousExtension τ k k LinearMap.id = σ.continuousExtension τ k k LinearMap.id ∘L τ.continuousExtension σ k k LinearMap.id :=
      continuousExtension_eq_of_apply_toCompletedLevel he _ (fun u => by simp [continuousExtension_toCompletedLevel he h1, continuousExtension_toCompletedLevel he h2])
    rw [← this]; exact inclusion_self he τ k
  refine ⟨ContinuousLinearEquiv.equivOfInverse (σ.continuousExtension τ k k LinearMap.id) (τ.continuousExtension σ k k LinearMap.id)
    (fun x => by rw [← ContinuousLinearMap.comp_apply, hgf, ContinuousLinearMap.one_apply])
    (fun x => by rw [← ContinuousLinearMap.comp_apply, hfg, ContinuousLinearMap.one_apply]),
    fun u => ?_⟩
  simpa using continuousExtension_toCompletedLevel he h1 u

theorem isBoundedLinear_and_continuousExtension_eq_comp (he : ContinuousExtensionProperties) {σ τ : InnerProductScale S} {σ' τ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (e : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j) (he1 : ∀ u, e (σ.toCompletedLevel j u) = τ.toCompletedLevel j u)
    (e' : σ'.CompletedLevel k ≃L[ℝ] τ'.CompletedLevel k) (he2 : ∀ u, e' (σ'.toCompletedLevel k u) = τ'.toCompletedLevel k u) (hP : σ.IsBoundedLinear σ' j k P) :
    τ.IsBoundedLinear τ' j k P ∧
      τ.continuousExtension τ' j k P = (e' : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k) ∘L (σ.continuousExtension σ' j k P ∘L (e.symm : τ.CompletedLevel j →L[ℝ] σ.CompletedLevel j)) := by
  have hT : ∀ u, ((e' : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k) ∘L (σ.continuousExtension σ' j k P ∘L (e.symm : τ.CompletedLevel j →L[ℝ] σ.CompletedLevel j)))
      (τ.toCompletedLevel j u) = τ'.toCompletedLevel k (P u) := by
    intro u
    have hs : e.symm (τ.toCompletedLevel j u) = σ.toCompletedLevel j u := e.symm_apply_eq.mpr (he1 u).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hs, continuousExtension_toCompletedLevel he hP, he2]
  exact ⟨isBoundedLinear_of_apply_toCompletedLevel he _ hT, continuousExtension_eq_of_apply_toCompletedLevel he _ hT⟩

end NormScaleEllipticRegularity
end MonopoleEquations
