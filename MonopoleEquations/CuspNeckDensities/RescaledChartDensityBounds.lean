import MonopoleEquations.CuspNeckDensities.ScaleMulModulusBounds
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem scaledPosition_apply_point (G Gi : ℝ → ℝ) {A : ℝ} (i : AdmissibleChartPoint A) :
    scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) = (A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / (2 * modulusAtTime i.1 i.1.pointTime + 2 * A) := by
  simp only [scaledPosition, inverseScale]; rw [inv_mul_eq_div]

theorem exists_pos_mem_Icc_at_point [Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ c > 0, ∀ {A : ℝ} (i : AdmissibleChartPoint A),
    c ≤ (A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / chartRadius i.1 ∧
    scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) ∈ Icc 0 (1 - c) ∧ 1 - scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) ∈ Icc c 1 ∧
    inverseScale A i.1 i.1.pointTime * A ∈ Icc 0 (1 / 2) ∧ 1 - inverseScale A i.1 i.1.pointTime * A ∈ Icc (1 / 2) 1 := by
  obtain ⟨c, hc, h⟩ := exists_pos_lower_bounds_rescaledDepth_point hG
  refine ⟨2 * c / 21, by positivity, fun {A} i => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := h i
  have hL := modulusAtTime_pointTime_bounds i; have hx := pointDepth_bounds i; have hx0 := pointDepth_pos i
  have hA := i.2.1; have hAl := i.2.2.1; have hl := i.2.2.2.1; have hd := i.2.2.2.2.1
  have hr := chartRadius_pos i
  set N := rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)
  set L := modulusAtTime i.1 i.1.pointTime
  have hD : 0 < 2 * L + 2 * A := by linarith
  have hy : scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) ≤ 1 - 2 * c / 21 := by
    rw [scaledPosition_apply_point, div_le_iff₀ hD]; nlinarith
  have hy0 : 0 ≤ scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) := by rw [scaledPosition_apply_point]; positivity
  have ht : inverseScale A i.1 i.1.pointTime * A ≤ 1 / 2 := by
    simp only [inverseScale]; rw [inv_mul_eq_div, div_le_iff₀ hD]; linarith
  have ht0 : 0 ≤ inverseScale A i.1 i.1.pointTime * A := by simp only [inverseScale]; positivity
  refine ⟨?_, ⟨hy0, hy⟩, ⟨by linarith, by linarith⟩, ⟨ht0, ht⟩, ⟨by linarith, by linarith⟩⟩
  rw [le_div_iff₀ hr]; unfold chartRadius at hr ⊢; nlinarith

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] [hP : Fact ProfileFunctionProperties] {G Gi : ℝ → ℝ}
  (hG : IsNeckCoordinate G Gi) {A : ℝ}
include hG

theorem hasUniformDerivBounds_scaledPosition : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => scaledPosition G Gi A i.1) := by
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_mul hasUniformDerivBounds_scaleMulModulus (hasUniformDerivBounds_rescaledDepth_div_modulus hG)) fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => ?_) x
  simp only [scaledPosition, inverseScale_eq_scaleMulModulus_div i y.1]
  have hl : i.1.modulus ≠ 0 := by have := i.2.2.2.1; positivity
  field_simp; rw [mul_comm]; rfl

theorem hasUniformDerivBounds_inverseScale_mul : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) (x : ℝ × ℂ) => inverseScale A i.1 x.1 * A) := by
  have b := hasUniformDerivBounds_const 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => A / i.1.modulus) ⟨1, fun i => by
    have := i.2.1; have := i.2.2.1; have := i.2.2.2.1
    simp only [Pi.one_apply, mul_one]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith⟩ (fun _ => zero_le_one)
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_mul hasUniformDerivBounds_scaleMulModulus b) fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => ?_) x
  simp only [inverseScale_eq_scaleMulModulus_div i y.1]
  have hl : i.1.modulus ≠ 0 := by have := i.2.2.2.1; positivity
  field_simp; rw [mul_comm]; rfl

theorem hasUniformDerivBounds_rescaledChartDensity : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => rescaledChartDensity G Gi A i.1) := by
  have hp : ProfileFunctionProperties := hP.out
  obtain ⟨c, hc, hr⟩ := exists_pos_mem_Icc_at_point hG
  have l1 := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_log c hc _ (hasUniformDerivBounds_rescaledDepth_div_chartRadius hG (A := A)) fun i x hx => by rw [eq_of_mem_pointSet hx]; exact (hr i).1)
    (fun _ => -2) 2 (by norm_num) (fun _ => by norm_num)
  have l2 := hasUniformDerivBounds_const 15 pointSet 1 (fun (_ : AdmissibleChartPoint A) => 2 * Real.log A) ⟨|2 * Real.log A|, fun i => by simp⟩
    (fun _ => zero_le_one)
  have hrk : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-1) 1 → ∀ g : AdmissibleChartPoint A → ℝ × ℂ → ℝ, HasUniformDerivBounds 15 pointSet 1 g →
      (∀ i, g i (i.1.pointTime, i.1.pointCoord) ∈ K) → HasUniformDerivBounds 15 pointSet 1 fun i x => regularizedLogSincProfile (g i x) := fun K hK hs g hg hm =>
    hasUniformDerivBounds_comp_of_isCompact K regularizedLogSincProfile hK (fun y hy => hp.regularizedProfile_isSmoothNear y (hs hy)) g hg fun i x hx => by rw [eq_of_mem_pointSet hx]; exact hm i
  have hkf : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 2 → ∀ g : AdmissibleChartPoint A → ℝ × ℂ → ℝ, HasUniformDerivBounds 15 pointSet 1 g →
      (∀ i, g i (i.1.pointTime, i.1.pointCoord) ∈ K) → HasUniformDerivBounds 15 pointSet 1 fun i x => logSincProfile (g i x) := fun K hK hs g hg hm =>
    hasUniformDerivBounds_comp_of_isCompact K logSincProfile hK (fun y hy => hp.profile_isSmoothNear y (hs hy)) g hg fun i x hx => by rw [eq_of_mem_pointSet hx]; exact hm i
  have one := hasUniformDerivBounds_const 15 pointSet 1 (fun (_ : AdmissibleChartPoint A) => (1 : ℝ)) ⟨1, fun i => by simp⟩ (fun _ => zero_le_one)
  have l3 := hrk (Icc 0 (1 - c)) isCompact_Icc (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) _
    (hasUniformDerivBounds_scaledPosition hG) (fun i => (hr i).2.1)
  have l4 := hrk (Icc 0 (1 / 2)) isCompact_Icc (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) _
    (hasUniformDerivBounds_inverseScale_mul hG) (fun i => (hr i).2.2.2.1)
  have l5 := hkf (Icc c 1) isCompact_Icc (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) _
    (hasUniformDerivBounds_sub one (hasUniformDerivBounds_scaledPosition hG)) (fun i => (hr i).2.2.1)
  have l6 := hkf (Icc (1 / 2) 1) isCompact_Icc (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) _
    (hasUniformDerivBounds_sub one (hasUniformDerivBounds_inverseScale_mul hG)) (fun i => (hr i).2.2.2.2)
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_sub (hasUniformDerivBounds_add (hasUniformDerivBounds_sub (hasUniformDerivBounds_add (hasUniformDerivBounds_add l1 l2) l3) l4) l5) l6)
    fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => by simp only [rescaledChartDensity]) x

end
end MonopoleEquations.NeckCollarCharts
