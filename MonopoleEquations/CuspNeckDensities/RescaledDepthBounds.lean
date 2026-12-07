import MonopoleEquations.CuspNeckDensities.RelativeScales
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem eq_of_mem_pointSet {A : ℝ} {i : AdmissibleChartPoint A} {x : ℝ × ℂ} (hx : x ∈ pointSet i) : x = (i.1.pointTime, i.1.pointCoord) := hx

theorem relativeScales_point {A : ℝ} (i : AdmissibleChartPoint A) : relativeScales i (i.1.pointTime, i.1.pointCoord) = (1, 1, 1) := by
  have h := (pointDepth_pos i).ne'
  simp only [relativeScales, sub_self, Real.exp_zero]
  rw [show depthCoord i.1 i.1.pointCoord = pointDepth i.1 from rfl, div_self h]

theorem relativeScalesUnitDepth_point {A : ℝ} (i : AdmissibleChartPoint A) : relativeScalesUnitDepth i (i.1.pointTime, i.1.pointCoord) = (1, 1, 1) := by simp [relativeScalesUnitDepth]

theorem rescaledDepth_point (G Gi : ℝ → ℝ) {A : ℝ} (i : AdmissibleChartPoint A) :
    rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) = neckRescale G Gi i.1.modulus (modulusAtTime i.1 i.1.pointTime) (pointDepth i.1) := rfl

theorem exists_pos_lower_bounds_rescaledDepth_point [hN : Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ c > 0, ∀ {A : ℝ} (i : AdmissibleChartPoint A),
    c * pointDepth i.1 ≤ rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) ∧ c * i.1.modulus / 3 ≤ modulusAtTime i.1 i.1.pointTime - rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) ∧
    c ≤ deriv (neckRescale G Gi i.1.modulus (modulusAtTime i.1 i.1.pointTime)) (pointDepth i.1) ∧ 0 < rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) := by
  obtain ⟨c, hc, -, h⟩ := exists_pos_le_deriv_neckRescale hG
  refine ⟨c, hc, fun {A} i => ?_⟩
  have hL := modulusAtTime_pointTime_bounds i; have hx := pointDepth_bounds i; have hx0 := pointDepth_pos i
  have hl := i.2.2.2.1; have hd := i.2.2.2.2.2.1
  have hl0 : 0 < i.1.modulus := by linarith
  have hL0 : 0 < modulusAtTime i.1 i.1.pointTime := by linarith
  have a := h i.1.modulus (modulusAtTime i.1 i.1.pointTime) (pointDepth i.1) hl0 (by linarith) (by linarith) hx0 (by linarith)
  have b := h i.1.modulus (modulusAtTime i.1 i.1.pointTime) (i.1.modulus / 3) hl0 (by linarith) (by linarith) (by linarith) (by linarith)
  have hspec := hN.out G Gi hG
  have s := (hspec.1 i.1.modulus (modulusAtTime i.1 i.1.pointTime) (i.1.modulus / 3) hl0 hL0 ⟨by linarith, by linarith⟩).2.2.1
  have m := (strictMonoOn_neckRescale hG hl0 hL0).monotoneOn (a := pointDepth i.1) (b := i.1.modulus - i.1.modulus / 3)
    ⟨hx0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [s] at m
  refine ⟨a.2, ?_, a.1, lt_of_lt_of_le (mul_pos hc hx0) a.2⟩
  rw [rescaledDepth_point]; linarith [b.2]

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] {A : ℝ}

theorem hasUniformDerivBounds_mul_of_abs_le {g : AdmissibleChartPoint A → ℝ × ℂ → ℝ} (hg : HasUniformDerivBounds 15 pointSet 1 g) (c : AdmissibleChartPoint A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C) : HasUniformDerivBounds 15 pointSet 1 fun i x => c i * g i x :=
  hasUniformDerivBounds_mono 1 15 (hasUniformDerivBounds_smul c hg) le_rfl C hC (fun i => by simpa using hc i)

end

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi)
  {A : ℝ}
include hG

theorem hasUniformDerivBounds_neckRescale_comp_relativeScales : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => normalizedNeckRescale G Gi (comparableScalesAtPoint i) ∘ relativeScales i) := by
  obtain ⟨c, hc, hU, -⟩ := exists_pos_le_deriv_neckRescale hG
  have hF : HasUniformDerivBounds (14 + 1) (fun _ : AdmissibleChartPoint A => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1
    (fun i => normalizedNeckRescale G Gi (comparableScalesAtPoint i)) := hasUniformDerivBounds_reindex comparableScalesAtPoint hU
  have hh := hasUniformDerivBounds_relativeScales (A := A) 15
  exact hasUniformDerivBounds_comp _ _ _ hF (fun i x hx => by rw [eq_of_mem_pointSet hx, relativeScales_point]; exact mem_closedBall_self (by norm_num))
    (fun i x hx => hh.1 i x hx) (hasUniformDerivBounds_fderiv hh)

theorem hasUniformDerivBounds_neckRescale_comp_unitDepth : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => normalizedNeckRescale G Gi (comparableScalesAtDepth i) ∘ relativeScalesUnitDepth i) := by
  obtain ⟨c, hc, hU, -⟩ := exists_pos_le_deriv_neckRescale hG
  have hF : HasUniformDerivBounds (14 + 1) (fun _ : AdmissibleChartPoint A => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1
    (fun i => normalizedNeckRescale G Gi (comparableScalesAtDepth i)) := hasUniformDerivBounds_reindex comparableScalesAtDepth hU
  have hh := hasUniformDerivBounds_relativeScalesUnitDepth (A := A) 15
  exact hasUniformDerivBounds_comp _ _ _ hF (fun i x hx => by rw [eq_of_mem_pointSet hx, relativeScalesUnitDepth_point]; exact mem_closedBall_self (by norm_num))
    (fun i x hx => hh.1 i x hx) (hasUniformDerivBounds_fderiv hh)

theorem hasUniformDerivBounds_normalizedDepthOffset : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) => normalizedDepthOffset G Gi i.1) := by
  have a := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_neckRescale_comp_relativeScales hG (A := A)) (fun i => i.1.side * pointDepth i.1 / chartRadius i.1) 101 (by norm_num) (fun i => by
    rw [abs_div, abs_mul, abs_side_eq_one, one_mul, abs_of_pos (pointDepth_pos i), abs_of_pos (chartRadius_pos i), div_le_iff₀ (chartRadius_pos i)]
    have := (pointDepth_bounds i).2; unfold chartRadius; linarith)
  have b := hasUniformDerivBounds_mul_of_abs_le (hasUniformDerivBounds_neckRescale_comp_unitDepth hG (A := A)) (fun i => i.1.side * i.1.depth / chartRadius i.1) 100 (by norm_num) (fun i => by
    have := i.2.2.2.2.1
    rw [abs_div, abs_mul, abs_side_eq_one, one_mul, abs_of_pos (chartRadius_pos i), div_le_iff₀ (chartRadius_pos i), abs_of_pos (by linarith)]
    unfold chartRadius; linarith)
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_sub a b) fun i x _ => Filter.Eventually.of_forall fun y => ?_
  have hr := (chartRadius_pos i).ne'
  simp only [normalizedDepthOffset, rescaledDepth_eq G Gi i, rescaledCentreDepth_eq G Gi i]
  field_simp

end
end MonopoleEquations.NeckCollarCharts
