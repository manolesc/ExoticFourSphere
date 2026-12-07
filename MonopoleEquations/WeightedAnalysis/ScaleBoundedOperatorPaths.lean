import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.NormScaleInclusion
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleBoundedOperators
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_zero (σ : InnerProductScale S) (k : ℕ) : σ.levelNorm k 0 = 0 := by simp [InnerProductScale.levelNorm]

theorem isBoundedLinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) : σ.IsBoundedLinear σ' j k 0 :=
  ⟨0, fun u => by simp [levelNorm_zero]⟩

section
variable [Fact ContinuousExtensionProperties]

theorem continuousExtension_unique (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k)
    (h : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact h10 P T h

theorem isBoundedLinear_add_smul (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'} (c : ℝ)
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P + c • P') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact (h11 P P' c hP hP').1

theorem isBoundedLinear_sub (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P - P') := by
  have := isBoundedLinear_add_smul σ σ' (-1) hP hP'
  simpa [sub_eq_add_neg] using this

theorem isBoundedLinear_mono (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) : σ.IsBoundedLinear σ' j' k' P := by
  have h1 := (NormScaleExtension.continuousExtension_comp σ σ' σ' hP (NormScaleExtension.isBoundedLinear_id σ' hk)).1
  have h2 := (NormScaleExtension.continuousExtension_comp σ σ σ' (NormScaleExtension.isBoundedLinear_id σ hj) h1).1
  simpa using h2

theorem isBoundedLinear_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) : σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  (NormScaleExtension.continuousExtension_comp σ σ' σ'' hP hR).1

theorem continuousExtension_add (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') :
    σ.continuousExtension σ' j k (P + P') = σ.continuousExtension σ' j k P + σ.continuousExtension σ' j k P' :=
  (NormScaleExtension.continuousExtension_add σ σ' hP hP').2

theorem continuousExtension_smul (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (c : ℝ)
    (hP : σ.IsBoundedLinear σ' j k P) : σ.IsBoundedLinear σ' j k (c • P) ∧ σ.continuousExtension σ' j k (c • P) = c • σ.continuousExtension σ' j k P :=
  continuousExtension_unique σ σ' _ fun u => by simp [NormScaleExtension.continuousExtension_toCompletedLevel σ σ' hP u]

theorem isSmoothFirstOrderPath_of_isSmoothZerothOrderPath (σ : InnerProductScale S) (σ' : InnerProductScale S') {P : ℝ → S →ₗ[ℝ] S'} (hP : σ.IsSmoothZerothOrderPath σ' P) :
    σ.IsSmoothFirstOrderPath σ' P := by
  intro k
  refine ⟨fun t => isBoundedLinear_mono σ σ' ((hP k).1 t) (Nat.le_succ k) le_rfl, ?_⟩
  have : (fun t => σ.continuousExtension σ' (k + 1) k (P t)) = fun t => σ.continuousExtension σ' k k (P t) ∘L σ.inclusion (k + 1) k :=
    funext fun t => NormScaleExtension.continuousExtension_eq_comp_inclusion σ σ' ((hP k).1 t) (Nat.le_succ k)
  rw [this]
  exact (hP k).2.clm_comp contDiff_const

theorem isBoundedLinear_and_contDiff_path_add (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) {P P' : ℝ → S →ₗ[ℝ] S'}
    (hP : ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) k (P t)) ∧ ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) k (P t))
    (hP' : ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) k (P' t)) ∧ ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) k (P' t)) :
    ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) k (P t + P' t)) ∧
      ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) k (P t + P' t) := by
  intro k
  refine ⟨fun t => (NormScaleExtension.continuousExtension_add σ σ' ((hP k).1 t) ((hP' k).1 t)).1, ?_⟩
  have : (fun t => σ.continuousExtension σ' (k + d) k (P t + P' t)) =
      fun t => σ.continuousExtension σ' (k + d) k (P t) + σ.continuousExtension σ' (k + d) k (P' t) :=
    funext fun t => continuousExtension_add σ σ' ((hP k).1 t) ((hP' k).1 t)
  rw [this]
  exact (hP k).2.add (hP' k).2

theorem isBoundedLinear_and_contDiff_path_smul (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) {P : ℝ → S →ₗ[ℝ] S'} {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c)
    (hP : ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) k (P t)) ∧ ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) k (P t)) :
    ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + d) k (c t • P t)) ∧
      ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + d) k (c t • P t) := by
  intro k
  refine ⟨fun t => (continuousExtension_smul σ σ' (c t) ((hP k).1 t)).1, ?_⟩
  have : (fun t => σ.continuousExtension σ' (k + d) k (c t • P t)) = fun t => c t • σ.continuousExtension σ' (k + d) k (P t) :=
    funext fun t => (continuousExtension_smul σ σ' (c t) ((hP k).1 t)).2
  rw [this]
  exact hc.smul (hP k).2

end
end ScaleBoundedOperators
end MonopoleEquations
