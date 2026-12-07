import MonopoleEquations.CuspNeckDensities.RescaledDepthBounds
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem eventuallyEq_nhds_of_forall_eq {E F : Type} [TopologicalSpace E] {f g : E → F} (h : ∀ y, f y = g y) (x : E) : f =ᶠ[𝓝 x] g :=
  Filter.Eventually.of_forall h

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] [hP : Fact ProfileFunctionProperties] {G Gi : ℝ → ℝ}
  (hG : IsNeckCoordinate G Gi) {A : ℝ}
include hG

theorem hasUniformDerivBounds_rescaledDepth_div_chartRadius : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) x => (A + 2 * rescaledDepth G Gi i.1 x) / chartRadius i.1) := by
  have a := hasUniformDerivBounds_const 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => A / chartRadius i.1) ⟨100 * A, fun i => by
    have := i.2.1; have := i.2.2.2.2.1
    simp only [Pi.one_apply, mul_one]; rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (chartRadius_pos i)), div_le_iff₀ (chartRadius_pos i)]
    unfold chartRadius; nlinarith⟩ (fun _ => zero_le_one)
  have b := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_neckRescale_comp_relativeScales hG (A := A)) (fun i => 2 * pointDepth i.1 / chartRadius i.1) 203 (by norm_num) (fun i => by
    rw [abs_of_pos (div_pos (by linarith [pointDepth_pos i]) (chartRadius_pos i)), div_le_iff₀ (chartRadius_pos i)]
    have := (pointDepth_bounds i).2; have := i.2.2.2.2.1; unfold chartRadius; linarith)
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add a b) fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => ?_) x
  have hr := (chartRadius_pos i).ne'
  simp only [rescaledDepth_eq G Gi i]; field_simp

theorem hasUniformDerivBounds_rescaledDepth_div_modulus : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) x => (A + 2 * rescaledDepth G Gi i.1 x) / i.1.modulus) := by
  have a := hasUniformDerivBounds_const 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => A / i.1.modulus) ⟨1, fun i => by
    have := i.2.1; have := i.2.2.1; have := i.2.2.2.1
    simp only [Pi.one_apply, mul_one]; rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith⟩ (fun _ => zero_le_one)
  have b := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_neckRescale_comp_relativeScales hG (A := A)) (fun i => 2 * pointDepth i.1 / i.1.modulus) 2 (by norm_num) (fun i => by
    have := i.2.2.2.1; have := i.2.2.2.2.2.1
    rw [abs_of_pos (div_pos (by linarith [pointDepth_pos i]) (by linarith)), div_le_iff₀ (by linarith)]
    have := (pointDepth_bounds i).2; linarith)
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add a b) fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => ?_) x
  have hr : i.1.modulus ≠ 0 := by have := i.2.2.2.1; positivity
  simp only [rescaledDepth_eq G Gi i]; field_simp
end

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] {A : ℝ}

theorem hasUniformDerivBounds_exp_centreTime_sub (k : ℕ) : HasUniformDerivBounds k pointSet 1 fun (i : AdmissibleChartPoint A) (x : ℝ × ℂ) => Real.exp (i.1.centreTime - x.1) := by
  have h := hasUniformDerivBounds_exp _ (hasUniformDerivBounds_affine_pointSet k (fun (i : AdmissibleChartPoint A) => i.1.centreTime) (fun _ => -ContinuousLinearMap.fst ℝ ℝ ℂ) 1
    (fun _ => by rw [norm_neg]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ)
    (fun i => by simpa [← sub_eq_add_neg, abs_sub_comm] using i.2.2.2.2.2.2.2.1))
  exact hasUniformDerivBounds_congr _ h fun i x _ => Filter.Eventually.of_forall fun y => by simp [sub_eq_add_neg]

def scaleMulModulus (i : AdmissibleChartPoint A) (x : ℝ × ℂ) : ℝ := (2 * Real.exp (i.1.centreTime - x.1) + 2 * A / i.1.modulus)⁻¹

theorem hasUniformDerivBounds_scaleMulModulus : HasUniformDerivBounds 15 pointSet 1 (scaleMulModulus (A := A)) := by
  have a := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_exp_centreTime_sub (A := A) 15) (fun _ => 2) 2 (by norm_num) (fun _ => by norm_num)
  have b := hasUniformDerivBounds_const 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => 2 * A / i.1.modulus) ⟨1, fun i => by
    have := i.2.1; have := i.2.2.1; have := i.2.2.2.1
    simp only [Pi.one_apply, mul_one]; rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith⟩ (fun _ => zero_le_one)
  exact hasUniformDerivBounds_inv (1 / 2) (by norm_num) _ (hasUniformDerivBounds_add a b) fun i x hx => by
    rw [eq_of_mem_pointSet hx]
    have := (exp_bounds_of_abs_le_one (s := i.1.centreTime - i.1.pointTime) (by rw [abs_sub_comm]; exact i.2.2.2.2.2.2.2.1)).1
    have : 0 ≤ 2 * A / i.1.modulus := div_nonneg (by linarith [i.2.1]) (by linarith [i.2.2.2.1])
    simp only; linarith

theorem inverseScale_eq_scaleMulModulus_div (i : AdmissibleChartPoint A) (σ : ℝ) : inverseScale A i.1 σ = scaleMulModulus i (σ, 0) / i.1.modulus := by
  have hl : i.1.modulus ≠ 0 := by have := i.2.2.2.1; positivity
  have hd : 2 * Real.exp (i.1.centreTime - σ) + 2 * A / i.1.modulus ≠ 0 := by
    have := Real.exp_pos (i.1.centreTime - σ); have : 0 ≤ 2 * A / i.1.modulus := div_nonneg (by linarith [i.2.1])
      (by linarith [i.2.2.2.1])
    positivity
  simp only [inverseScale, scaleMulModulus, modulusAtTime]
  field_simp

theorem hasUniformDerivBounds_mul {g h : AdmissibleChartPoint A → ℝ × ℂ → ℝ} (hg : HasUniformDerivBounds 15 pointSet 1 g) (hh : HasUniformDerivBounds 15 pointSet 1 h) :
    HasUniformDerivBounds 15 pointSet 1 fun i x => g i x * h i x :=
  hasUniformDerivBounds_mono 1 15 (hasUniformDerivBounds_bilinear (ContinuousLinearMap.mul ℝ ℝ) hg hh) le_rfl 1 zero_le_one (fun i => by simp)

end
end MonopoleEquations.NeckCollarCharts
