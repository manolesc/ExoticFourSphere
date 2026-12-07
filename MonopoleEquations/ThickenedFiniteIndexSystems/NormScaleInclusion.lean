import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleExtension
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

section
variable [Fact ContinuousExtensionProperties]

theorem toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h

theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h

theorem levelNorm_mono (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact h5 u h

theorem isBoundedLinear_id (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using levelNorm_mono σ h u⟩

theorem inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact (h6 h).1 u

theorem inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ k k
  exact h7

theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact h8 P h u

theorem continuousExtension_add (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P K : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P)
    (hK : σ.IsBoundedLinear σ' j k K) :
    σ.IsBoundedLinear σ' j k (P + K) ∧ σ.continuousExtension σ' j k (P + K) = σ.continuousExtension σ' j k P + σ.continuousExtension σ' j k K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  simpa using h11 P K 1 hP hK

theorem continuousExtension_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) ∧ σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact (h12 S'' σ'' l).1 P R hP hR

theorem isBoundedLinear_of_le (σ : InnerProductScale S) (σ' : InnerProductScale S') {j j' k : ℕ} {K : S →ₗ[ℝ] S'}
    (hK : σ.IsBoundedLinear σ' j k K) (h : j ≤ j') : σ.IsBoundedLinear σ' j' k K := by
  simpa using (continuousExtension_comp σ σ σ' (isBoundedLinear_id σ h) hK).1

theorem continuousExtension_eq_comp_inclusion (σ : InnerProductScale S) (σ' : InnerProductScale S') {j j' k : ℕ} {K : S →ₗ[ℝ] S'}
    (hK : σ.IsBoundedLinear σ' j k K) (h : j ≤ j') :
    σ.continuousExtension σ' j' k K = σ.continuousExtension σ' j k K ∘L σ.inclusion j' j := by
  simpa [InnerProductScale.inclusion] using (continuousExtension_comp σ σ σ' (isBoundedLinear_id σ h) hK).2

theorem continuousExtension_eq_inclusion_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k k' : ℕ} {K : S →ₗ[ℝ] S'}
    (hK : σ.IsBoundedLinear σ' j k' K) (h : k ≤ k') :
    σ.continuousExtension σ' j k K = σ'.inclusion k' k ∘L σ.continuousExtension σ' j k' K := by
  simpa [InnerProductScale.inclusion] using (continuousExtension_comp σ σ' σ' hK (isBoundedLinear_id σ' h)).2

theorem inclusion_inclusion (σ : InnerProductScale S) {j k l : ℕ} (h1 : k ≤ j) (h2 : j ≤ l) (x : σ.CompletedLevel l) :
    σ.inclusion j k (σ.inclusion l j x) = σ.inclusion l k x := by
  have := continuousExtension_eq_comp_inclusion σ σ (isBoundedLinear_id σ h1) h2
  exact (congrArg (fun T => T x) this).symm

end

end NormScaleExtension
end MonopoleEquations
