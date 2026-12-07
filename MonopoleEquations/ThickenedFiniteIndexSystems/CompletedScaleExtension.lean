import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleEstimates
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_le_of_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u := (hS S σ S σ j k).2.2.2.2.1 u h

theorem norm_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  (hS S σ S σ k k).1 u

theorem inner_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v := (hS S σ S σ k k).2.1 u v

theorem denseRange_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hS S σ S σ k k).2.2.1

theorem inclusion_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := ((hS S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem continuousExtension_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hS S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem norm_continuousExtension_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S')
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u) : ‖σ.continuousExtension σ' j k P‖ ≤ C :=
  (hS S σ S' σ' j k).2.2.2.2.2.2.2.2.1 P C hC h

theorem continuousExtension_add_smul (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (c : ℝ) (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + c • P') ∧ σ.continuousExtension σ' j k (P + c • P') = σ.continuousExtension σ' j k P + c • σ.continuousExtension σ' j k P' :=
  (hS S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' c hP hP'

theorem continuousExtension_comp (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) ∧ σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  ((hS S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR

theorem exists_nonneg_levelNorm_le_of_isBoundedLinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (hb : σ.IsBoundedLinear σ' j k P) :
    ∃ C, 0 ≤ C ∧ ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨max C 0, le_max_right _ _, fun u =>
    (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _))⟩

theorem isBoundedLinear_of_le (hS : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {i j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' i k P) (h : i ≤ j) : σ.IsBoundedLinear σ' j k P := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_levelNorm_le_of_isBoundedLinear hb
  exact ⟨C, fun u => (hC u).trans (mul_le_mul_of_nonneg_left (levelNorm_le_of_le hS σ h u) hC0)⟩

theorem isBoundedLinear_id_of_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) :
    σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using levelNorm_le_of_le hS σ h u⟩

theorem inclusion_continuousExtension (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (h : l ≤ k) (x : σ.CompletedLevel j) :
    σ'.inclusion k l (σ.continuousExtension σ' j k P x) = σ.continuousExtension σ' j l P x := by
  have := (continuousExtension_comp hS σ σ' σ' hP (isBoundedLinear_id_of_le hS σ' h)).2
  rw [LinearMap.id_comp] at this
  rw [this]; rfl

theorem continuousExtension_inclusion (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {i j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (h : j ≤ i) (x : σ.CompletedLevel i) :
    σ.continuousExtension σ' j k P (σ.inclusion i j x) = σ.continuousExtension σ' i k P x := by
  have := (continuousExtension_comp hS σ σ σ' (isBoundedLinear_id_of_le hS σ h) hP).2
  rw [LinearMap.comp_id] at this
  rw [this]; rfl

end CompletedScaleEstimates
end MonopoleEquations
