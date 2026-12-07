import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleEllipticRegularity
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem denseRange_toCompletedLevel (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (he S σ S σ k k).2.2.1

theorem toCompletedLevel_injective (he : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  (he S σ S σ k k).2.2.2.1

theorem levelNorm_mono (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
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

theorem continuousExtension_eq_of_apply_toCompletedLevel (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (hT : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : σ.continuousExtension σ' j k P = T :=
  ((he S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 P T hT).2

theorem isBoundedLinear_of_apply_toCompletedLevel (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (hT : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : σ.IsBoundedLinear σ' j k P :=
  ((he S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 P T hT).1

theorem inclusion_inclusion_of_le (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k l : ℕ} (hkj : k ≤ j) (hlk : l ≤ k) (x : σ.CompletedLevel j) :
    σ.inclusion k l (σ.inclusion j k x) = σ.inclusion j l x := by
  have : σ.inclusion j l = σ.inclusion k l ∘L σ.inclusion j k := continuousExtension_eq_of_apply_toCompletedLevel he _ (fun u => by
    simp only [ContinuousLinearMap.comp_apply, inclusion_toCompletedLevel he σ hkj, inclusion_toCompletedLevel he σ hlk, LinearMap.id_apply])
  rw [this, ContinuousLinearMap.comp_apply]

theorem injective_inclusion_of_le (hi : InclusionProperties) {σ : InnerProductScale S} (hσ : σ.HasInjectiveInclusion) {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  (hi S σ).1 hσ j k h

theorem inclusion_continuousExtension (he : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {j k j' k' : ℕ}
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j' k' P) (hj : j' ≤ j) (hk : k' ≤ k) (x : σ.CompletedLevel j) :
    σ'.inclusion k k' (σ.continuousExtension σ' j k P x) = σ.continuousExtension σ' j' k' P (σ.inclusion j j' x) := by
  have h1 : σ.continuousExtension σ' j k' P = σ'.inclusion k k' ∘L σ.continuousExtension σ' j k P := continuousExtension_eq_of_apply_toCompletedLevel he _ (fun u => by
    simp only [ContinuousLinearMap.comp_apply, continuousExtension_toCompletedLevel he hP, inclusion_toCompletedLevel he σ' hk])
  have h2 : σ.continuousExtension σ' j k' P = σ.continuousExtension σ' j' k' P ∘L σ.inclusion j j' := continuousExtension_eq_of_apply_toCompletedLevel he _ (fun u => by
    simp only [ContinuousLinearMap.comp_apply, continuousExtension_toCompletedLevel he hP', inclusion_toCompletedLevel he σ hj])
  rw [← ContinuousLinearMap.comp_apply, ← h1, h2, ContinuousLinearMap.comp_apply]

theorem exists_toCompletedLevel_eq_of_continuousExtension_eq (he : ContinuousExtensionProperties) (hi : InclusionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} (hσ : σ.IsAdmissible)
    (hσ' : σ'.IsAdmissible) {d : ℕ} {P : S →ₗ[ℝ] S'} (h : HasEllipticRegularity σ σ' d P) (k : ℕ) (x : σ.CompletedLevel (k + d)) (f : S')
    (hx : σ.continuousExtension σ' (k + d) k P x = σ'.toCompletedLevel k f) : ∃ u, σ.toCompletedLevel (k + d) u = x ∧ P u = f := by
  have step : ∀ m, k ≤ m → ∃ z : σ.CompletedLevel (m + d), σ.inclusion (m + d) (k + d) z = x ∧
      σ.continuousExtension σ' (m + d) m P z = σ'.toCompletedLevel m f := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x, by rw [inclusion_self he, ContinuousLinearMap.one_apply], hx⟩
    | succ m hm ih =>
      obtain ⟨z, hz1, hz2⟩ := ih
      have hy : σ.continuousExtension σ' (m + d) m P z = σ'.inclusion (m + 1) m (σ'.toCompletedLevel (m + 1) f) := by
        rw [hz2, inclusion_toCompletedLevel he σ' (Nat.le_succ m)]
      obtain ⟨z', hz'⟩ := h.exists_inclusion_eq_of_extension_eq_inclusion m z _ hy
      refine ⟨z', ?_, ?_⟩
      · rw [← hz1, ← hz', inclusion_inclusion_of_le he σ (by omega) (by omega)]
      · apply injective_inclusion_of_le hi hσ'.hasInjectiveInclusion (Nat.le_succ m)
        rw [inclusion_continuousExtension he (h.isBoundedLinear (m + 1)) (h.isBoundedLinear m) (by omega) (Nat.le_succ m), hz', hz2,
          inclusion_toCompletedLevel he σ' (Nat.le_succ m)]
  have hall : ∀ n, k + d ≤ n → ∃ y : σ.CompletedLevel n, σ.inclusion n (k + d) y = x := by
    intro n hn
    obtain ⟨z, hz, -⟩ := step n (by omega)
    exact ⟨σ.inclusion (n + d) n z, by rw [inclusion_inclusion_of_le he σ (by omega) hn]; exact hz⟩
  obtain ⟨s, hs⟩ := (hi S σ).2.2.1 hσ.hasInjectiveInclusion hσ.isCompleteAllLevels (k + d) x hall
  refine ⟨s, hs, toCompletedLevel_injective he σ' k ?_⟩
  rw [← continuousExtension_toCompletedLevel he (h.isBoundedLinear k), hs, hx]

end NormScaleEllipticRegularity
end MonopoleEquations
