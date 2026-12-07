import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsCalculus

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_norm_le_mul_weight {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E} {w : ι → ℝ}
    {g : ι → E → A} (hg : HasUniformDerivBounds k S w g) : ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x‖ ≤ C * w i := by
  obtain ⟨C, hC, h⟩ := hg.2
  refine ⟨C, hC, fun i x hx => ?_⟩
  have := h i x hx 0 (Nat.zero_le _)
  simpa [norm_iteratedFDeriv_zero] using this

theorem isSmoothNear_of_isOpen {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (F : A → B) (U : Set A) (hU : IsOpen U) (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) :
    ∀ y ∈ U, IsSmoothNear F y := fun y hy => Filter.eventually_of_mem (hU.mem_nhds hy) hF

theorem hasUniformDerivBounds_mono_weight [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E}
    {w w' : ι → ℝ} {g : ι → E → A} (hg : HasUniformDerivBounds k S w g) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, w i ≤ C * w' i) :
    HasUniformDerivBounds k S w' g := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) k S w w').2.2.1 g k S hg le_rfl (fun _ => subset_rfl) ⟨C, hC, fun i _ => h i⟩

theorem hasUniformDerivBounds_zero_fun [Fact UniformDerivBoundsClosedUnderAlgebra] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (S : ι → Set E) :
    HasUniformDerivBounds k S 1 (fun _ _ => (0 : A)) := by
  have ha := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at ha
  exact (ha (B := A) (D := A) k S 1 1).1 (fun _ => 0) ⟨0, fun i => by simp⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_comp_of_mem_compact [Fact UniformDerivBoundsClosedUnderComp] {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E} (K U : Set A) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (F : A → B) (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (g : ι → E → A)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, ∀ x ∈ S i, g i x ∈ K) : HasUniformDerivBounds k S 1 (fun i x => F (g i x)) := by
  have hc := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderComp at hc
  exact ((hc (B := B) k S 1).2.1 K F g g hK
    (fun y hy => isSmoothNear_of_isOpen F U hU hF y (hKU hy)) hg (fun i x hx => hm i x hx)).1

theorem hasUniformDerivBounds_comp_sub_map_zero [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E} {w : ι → ℝ}
    (K U : Set A) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (h0 : (0 : A) ∈ K) (F : A → B)
    (hF : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (g : ι → E → A)
    (hg : HasUniformDerivBounds k S 1 g) (hgw : HasUniformDerivBounds k S w g) (hm : ∀ i, ∀ x ∈ S i, g i x ∈ K) :
    HasUniformDerivBounds k S w (fun i x => F (g i x) - F 0) := by
  have hc := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderComp at hc
  have h := ((hc (B := B) k S w).2.1 K F g (fun _ _ => 0) hK
    (fun y hy => isSmoothNear_of_isOpen F U hU hF y (hKU hy)) hg (fun i x hx => hm i x hx)).2
    (hasUniformDerivBounds_zero_fun k S) (fun i x _ => h0) (by simpa using hgw)
  exact h

end UniformDerivBoundsCalculus
end MonopoleEquations
