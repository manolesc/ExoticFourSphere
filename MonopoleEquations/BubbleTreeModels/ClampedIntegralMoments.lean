import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentStabilizerDiscreteness

variable {ι : Type} [Fintype ι]

abbrev Cube (ι : Type) (R : ℝ) := ι → Icc (-R) R

def clamp {R : ℝ} (hR : -R ≤ R) (Y : EuclideanSpace ℝ ι) : Cube ι R :=
  fun p => projIcc (-R) R hR (Y p)

theorem continuous_clamp {R : ℝ} (hR : -R ≤ R) : Continuous (clamp (ι := ι) hR) := by
  unfold clamp
  refine continuous_pi fun p => continuous_projIcc.comp ?_
  fun_prop

theorem clamp_apply_of_norm_le {R : ℝ} (hR : -R ≤ R) (Y : EuclideanSpace ℝ ι) (hY : ‖Y‖ ≤ R) (p : ι) :
    ((clamp hR Y p : Icc (-R) R) : ℝ) = Y p := by
  have h1 : |Y p| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y p
  unfold clamp
  rw [projIcc_of_mem]
  exact ⟨by linarith [neg_abs_le (Y p)], by linarith [le_abs_self (Y p)]⟩

def coordinate (R : ℝ) (p : ι) : C(Cube ι R, ℝ) := ⟨fun y => (y p : ℝ), by fun_prop⟩

theorem exists_eq_prod_of_mem_closure_range_coordinate {R : ℝ} {f : C(Cube ι R, ℝ)} (hf : f ∈ Submonoid.closure (range (coordinate (ι := ι) R))) :
    ∃ j : ℕ, ∃ I : Fin j → ι, ∀ y, f y = ∏ k, (y (I k) : ℝ) := by
  induction hf using Submonoid.closure_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact ⟨1, fun _ => p, fun y => by simp [coordinate]⟩
  | one => exact ⟨0, Fin.elim0, fun y => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨j, I, hI⟩ := hx
    obtain ⟨j', I', hI'⟩ := hy
    exact ⟨j + j', Fin.append I I', fun z => by simp [hI, hI', Fin.prod_univ_add]⟩

theorem separatesPoints_adjoin_range_coordinate (R : ℝ) : (Algebra.adjoin ℝ (range (coordinate (ι := ι) R))).SeparatesPoints := by
  intro x y hxy
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
    by_contra h; push Not at h; exact hxy (funext h)
  refine ⟨_, ⟨coordinate R p, Algebra.subset_adjoin ⟨p, rfl⟩, rfl⟩, ?_⟩
  simpa [coordinate] using fun h => hp (Subtype.ext h)

section
variable {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ} {w : Θ → ℝ} {R : ℝ} (hR : -R ≤ R)

def weightedClampIntegral (μ : Measure Θ) (w : Θ → ℝ) (φ : Θ → EuclideanSpace ℝ ι) (f : C(Cube ι R, ℝ)) : ℝ :=
  ∫ θ, w θ * f (clamp hR (φ θ)) ∂μ

theorem integrable_mul_comp_clamp (hw : Integrable w μ) {φ : Θ → EuclideanSpace ℝ ι} (hφ : AEStronglyMeasurable φ μ)
    (f : C(Cube ι R, ℝ)) : Integrable (fun θ => w θ * f (clamp hR (φ θ))) μ :=
  hw.mul_bdd ((f.continuous.comp (continuous_clamp hR)).comp_aestronglyMeasurable hφ)
    (Eventually.of_forall fun θ => f.norm_coe_le_norm _)

theorem weightedClampIntegral_add (hw : Integrable w μ) {φ : Θ → EuclideanSpace ℝ ι} (hφ : AEStronglyMeasurable φ μ)
    (f g : C(Cube ι R, ℝ)) : weightedClampIntegral hR μ w φ (f + g) = weightedClampIntegral hR μ w φ f + weightedClampIntegral hR μ w φ g := by
  unfold weightedClampIntegral
  rw [← integral_add (integrable_mul_comp_clamp hR hw hφ f) (integrable_mul_comp_clamp hR hw hφ g)]
  congr 1; funext θ; simp [mul_add]

theorem weightedClampIntegral_smul (φ : Θ → EuclideanSpace ℝ ι) (c : ℝ) (f : C(Cube ι R, ℝ)) :
    weightedClampIntegral hR μ w φ (c • f) = c * weightedClampIntegral hR μ w φ f := by
  unfold weightedClampIntegral
  rw [← integral_const_mul]
  congr 1; funext θ; simp; ring

theorem weightedClampIntegral_zero (φ : Θ → EuclideanSpace ℝ ι) : weightedClampIntegral hR μ w φ (0 : C(Cube ι R, ℝ)) = 0 := by
  simp [weightedClampIntegral]

theorem continuous_weightedClampIntegral (hw : Integrable w μ) (hw0 : ∀ θ, 0 ≤ w θ) {φ : Θ → EuclideanSpace ℝ ι}
    (hφ : AEStronglyMeasurable φ μ) : Continuous (weightedClampIntegral (ι := ι) hR μ w φ) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (∫ θ, w θ ∂μ)) fun f g => ?_).continuous
  rw [Real.coe_toNNReal _ (integral_nonneg (μ := μ) (fun θ => hw0 θ)), Real.dist_eq]
  unfold weightedClampIntegral
  rw [← integral_sub (integrable_mul_comp_clamp hR hw hφ f) (integrable_mul_comp_clamp hR hw hφ g), ← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g := fun θ => w θ * dist f g) (hw.mul_const _) (Eventually.of_forall fun θ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw0 θ)]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) _) (hw0 θ)

theorem integral_mul_comp_clamp_eq_of_moments_eq (hw : Integrable w μ) (hw0 : ∀ θ, 0 ≤ w θ) (φ₁ φ₂ : Θ → EuclideanSpace ℝ ι)
    (h₁ : AEStronglyMeasurable φ₁ μ) (h₂ : AEStronglyMeasurable φ₂ μ)
    (hmon : ∀ (j : ℕ) (I : Fin j → ι), ∫ θ, w θ * ∏ k, ((clamp hR (φ₁ θ) (I k) : Icc (-R) R) : ℝ) ∂μ =
      ∫ θ, w θ * ∏ k, ((clamp hR (φ₂ θ) (I k) : Icc (-R) R) : ℝ) ∂μ) (f : C(Cube ι R, ℝ)) :
    ∫ θ, w θ * f (clamp hR (φ₁ θ)) ∂μ = ∫ θ, w θ * f (clamp hR (φ₂ θ)) ∂μ := by
  change weightedClampIntegral hR μ w φ₁ f = weightedClampIntegral hR μ w φ₂ f
  have hA : ∀ g ∈ Algebra.adjoin ℝ (range (coordinate (ι := ι) R)), weightedClampIntegral hR μ w φ₁ g = weightedClampIntegral hR μ w φ₂ g := by
    intro g hg
    have hg' : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (range (coordinate (ι := ι) R))) := hg
    rw [Algebra.adjoin_eq_span] at hg'
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, I, hI⟩ := exists_eq_prod_of_mem_closure_range_coordinate hx
      simp only [weightedClampIntegral, hI]; exact hmon j I
    | zero => rw [weightedClampIntegral_zero, weightedClampIntegral_zero]
    | add x y _ _ hx hy => rw [weightedClampIntegral_add hR hw h₁, weightedClampIntegral_add hR hw h₂, hx, hy]
    | smul a x _ hx => rw [weightedClampIntegral_smul, weightedClampIntegral_smul, hx]
  have hcl : IsClosed {g : C(Cube ι R, ℝ) | weightedClampIntegral hR μ w φ₁ g = weightedClampIntegral hR μ w φ₂ g} :=
    isClosed_eq (continuous_weightedClampIntegral hR hw hw0 h₁) (continuous_weightedClampIntegral hR hw hw0 h₂)
  have hf : f ∈ (Algebra.adjoin ℝ (range (coordinate (ι := ι) R))).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separatesPoints_adjoin_range_coordinate R)]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at hf
  exact closure_minimal hA hcl hf

end
end MonopoleEquations.MomentStabilizerDiscreteness
