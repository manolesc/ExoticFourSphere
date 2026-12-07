import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace FarFieldCoercivity
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem isScaledDerivBounded_const [Fact ScaledDerivBoundedCalculus] (c : A) : IsScaledDerivBounded 0 (fun _ : ℂ => c) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).1 c

theorem isScaledDerivBounded_mono [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {f : ℂ → A} (h : p ≤ q) (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded q f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.1 p q f h hf

theorem isScaledDerivBounded_congr [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : Set.EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h

theorem exists_norm_le_mul_slowWeight_rpow [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    ∃ C, ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.1

theorem isScaledDerivBounded_slowWeight_rpow_smul [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) :
    IsScaledDerivBounded (q + p) (fun z => slowWeight z ^ q • f z) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.2.2.1 q

theorem isScaledDerivBounded_clm_apply [Fact ScaledDerivBoundedCalculus] {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] (L : A →L[ℝ] A')
    {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (fun z => L (f z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' ℝ).2.2.2.2.1 L p f hf

theorem isScaledDerivBounded_of_family [Fact ScaledDerivBoundedCalculus] {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 p β h).1 t

def SmallAtInfinityOn (S : Set ℂ) (f : ℂ → A) : Prop := ∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ S → R < slowWeight z → ‖f z‖ ≤ ε

theorem smallAtInfinityOn_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] (S : Set ℂ) {f : ℂ → A} (hf : IsScaledDerivBounded (-1) f) : SmallAtInfinityOn S f := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_slowWeight_rpow hf
  intro ε hε
  refine ⟨max C 1 / ε, fun z hz _ hR => ?_⟩
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR0 : 0 < max C 1 / ε := div_pos hC1 hε
  have hρ : 0 < slowWeight z := hR0.trans hR
  have h1 := hC z hz
  rw [Real.rpow_neg_one] at h1
  rw [div_lt_iff₀ hε] at hR
  calc ‖f z‖ ≤ C * (slowWeight z)⁻¹ := h1
    _ ≤ max C 1 * (slowWeight z)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 hρ.le)
    _ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hρ]; nlinarith

theorem smallAtInfinityOn_add {S : Set ℂ} {f g : ℂ → A} (hf : SmallAtInfinityOn S f) (hg : SmallAtInfinityOn S g) : SmallAtInfinityOn S (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hf (ε / 2) (by linarith)
  obtain ⟨R', hR'⟩ := hg (ε / 2) (by linarith)
  refine ⟨max R R', fun z hz hS hr => ?_⟩
  have h1 := hR z hz hS (lt_of_le_of_lt (le_max_left _ _) hr)
  have h2 := hR' z hz hS (lt_of_le_of_lt (le_max_right _ _) hr)
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ ε := by linarith

theorem smallAtInfinityOn_smul {S : Set ℂ} {f : ℂ → A} (c : ℝ) (hf : SmallAtInfinityOn S f) : SmallAtInfinityOn S (fun z => c • f z) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨R, hR⟩ := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨R, fun z hz hS hr => ?_⟩
  have h1 := hR z hz hS hr
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : |c| * ‖f z‖ ≤ (|c| + 1) * (ε / (|c| + 1)) :=
    mul_le_mul (by linarith) h1 (norm_nonneg _) hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at h2
  exact h2

theorem smallAtInfinityOn_of_norm_le {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] {S : Set ℂ} {f : ℂ → A} {g : ℂ → A'}
    (hf : SmallAtInfinityOn S f) (h : ∀ z ∈ originComplement, z ∈ S → ‖g z‖ ≤ ‖f z‖) : SmallAtInfinityOn S g := by
  intro ε hε
  obtain ⟨R, hR⟩ := hf ε hε
  exact ⟨R, fun z hz hS hr => (h z hz hS).trans (hR z hz hS hr)⟩

theorem smallAtInfinityOn_smul_const {S : Set ℂ} {c : ℂ → ℝ} (hc : SmallAtInfinityOn S c) (v : A) : SmallAtInfinityOn S (fun z => c z • v) := by
  have := smallAtInfinityOn_smul (‖v‖) hc
  refine smallAtInfinityOn_of_norm_le this fun z _ _ => ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), mul_comm]

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

def adjointCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun T => ContinuousLinearMap.adjoint (𝕜 := ℝ) T
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp } 1 (fun T => by simp)

theorem adjointCLM_apply (T : W →L[ℝ] W') : adjointCLM T = ContinuousLinearMap.adjoint (𝕜 := ℝ) T := rfl

theorem isScaledDerivBounded_adjoint [Fact ScaledDerivBoundedCalculus] {p : ℝ} {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded p B) :
    IsScaledDerivBounded p (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) :=
  isScaledDerivBounded_clm_apply adjointCLM hB

theorem norm_adjoint (T : W →L[ℝ] W') : ‖ContinuousLinearMap.adjoint (𝕜 := ℝ) T‖ = ‖T‖ := by simp

theorem adjoint_add_sub_eq_adjointCLM_sub (T M P : W →L[ℝ] W') (θ : ℝ) (c : W' →L[ℝ] W) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) T + c
      - (ContinuousLinearMap.adjoint (𝕜 := ℝ) M + θ • ContinuousLinearMap.adjoint (𝕜 := ℝ) P)
      = adjointCLM (T - (M + θ • P)) + c := by
  rw [map_sub, map_add, map_smul, adjointCLM_apply, adjointCLM_apply, adjointCLM_apply]
  abel

end

end FarFieldCoercivity
end MonopoleEquations
