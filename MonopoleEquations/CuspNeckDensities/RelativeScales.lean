import MonopoleEquations.CuspNeckDensities.ChartPointData
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {A : ℝ} (q : AdmissibleChartPoint A)

theorem chartRadius_pos : 0 < chartRadius q.1 := by have := q.2.2.2.2.1; unfold chartRadius; linarith
theorem abs_side_eq_one : |q.1.side| = 1 := by rcases q.2.2.2.2.2.2.1 with h | h <;> simp [h]
theorem abs_side_mul_chartRadius_mul_re_le (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) : |q.1.side * chartRadius q.1 * ξ.re| ≤ chartRadius q.1 := by
  rw [abs_mul, abs_mul, abs_side_eq_one, one_mul, abs_of_pos (chartRadius_pos q)]
  exact mul_le_of_le_one_right (chartRadius_pos q).le ((Complex.abs_re_le_norm ξ).trans hξ)
theorem depthCoord_bounds (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) : 99 / 100 * q.1.depth ≤ depthCoord q.1 ξ ∧ depthCoord q.1 ξ ≤ 101 / 100 * q.1.depth := by
  have h := abs_le.mp (abs_side_mul_chartRadius_mul_re_le q ξ hξ)
  unfold depthCoord; unfold chartRadius at h ⊢; constructor <;> linarith [h.1, h.2]
theorem pointDepth_bounds : 99 / 100 * q.1.depth ≤ pointDepth q.1 ∧ pointDepth q.1 ≤ 101 / 100 * q.1.depth := depthCoord_bounds q _ q.2.2.2.2.2.2.2.2
theorem pointDepth_pos : 0 < pointDepth q.1 := by have := (pointDepth_bounds q).1; have := q.2.2.2.2.1; linarith
theorem exp_bounds_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : 1 / 3 ≤ Real.exp s ∧ Real.exp s ≤ 3 := by
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h1 := abs_le.mp hs
  constructor
  · have : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.mpr h1.1
    rw [Real.exp_neg] at this
    have : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h3
    linarith
  · exact (Real.exp_le_exp.mpr h1.2).trans h3
theorem modulusAtTime_pointTime_bounds : q.1.modulus / 3 ≤ modulusAtTime q.1 q.1.pointTime ∧ modulusAtTime q.1 q.1.pointTime ≤ 3 * q.1.modulus := by
  have h := exp_bounds_of_abs_le_one (s := q.1.centreTime - q.1.pointTime) (by rw [abs_sub_comm]; exact q.2.2.2.2.2.2.2.1)
  have hl : 0 < q.1.modulus := by linarith [q.2.2.2.1]
  unfold modulusAtTime; constructor <;> nlinarith [h.1, h.2]

def comparableScalesAtPoint : ComparableScales := ⟨(q.1.modulus, modulusAtTime q.1 q.1.pointTime, pointDepth q.1), by
  have := modulusAtTime_pointTime_bounds q; have := pointDepth_bounds q; have := pointDepth_pos q; have := q.2.2.2.1; have := q.2.2.2.2.2.1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
def comparableScalesAtDepth : ComparableScales := ⟨(q.1.modulus, modulusAtTime q.1 q.1.pointTime, q.1.depth), by
  have := modulusAtTime_pointTime_bounds q; have := q.2.2.2.1; have := q.2.2.2.2.2.1; have := q.2.2.2.2.1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
end

def relativeScales {A : ℝ} (q : AdmissibleChartPoint A) (x : ℝ × ℂ) : ℝ × ℝ × ℝ := (1, Real.exp (q.1.pointTime - x.1), depthCoord q.1 x.2 / pointDepth q.1)
def relativeScalesUnitDepth {A : ℝ} (q : AdmissibleChartPoint A) (x : ℝ × ℂ) : ℝ × ℝ × ℝ := (1, Real.exp (q.1.pointTime - x.1), 1)

theorem modulusAtTime_pointTime_mul_exp (q : ChartPointData) (σ : ℝ) : modulusAtTime q q.pointTime * Real.exp (q.pointTime - σ) = modulusAtTime q σ := by
  unfold modulusAtTime; rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem rescaledDepth_eq (G Gi : ℝ → ℝ) {A : ℝ} (q : AdmissibleChartPoint A) (x : ℝ × ℂ) :
    rescaledDepth G Gi q.1 x = pointDepth q.1 * (normalizedNeckRescale G Gi (comparableScalesAtPoint q) ∘ relativeScales q) x := by
  have h := (pointDepth_pos q).ne'
  simp only [Function.comp, normalizedNeckRescale, comparableScalesAtPoint, relativeScales, rescaledDepth, mul_one, modulusAtTime_pointTime_mul_exp]
  rw [mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
theorem rescaledCentreDepth_eq (G Gi : ℝ → ℝ) {A : ℝ} (q : AdmissibleChartPoint A) (x : ℝ × ℂ) :
    rescaledCentreDepth G Gi q.1 x = q.1.depth * (normalizedNeckRescale G Gi (comparableScalesAtDepth q) ∘ relativeScalesUnitDepth q) x := by
  have h : q.1.depth ≠ 0 := by have := q.2.2.2.2.1; positivity
  simp only [Function.comp, normalizedNeckRescale, comparableScalesAtDepth, relativeScalesUnitDepth, rescaledCentreDepth, mul_one, modulusAtTime_pointTime_mul_exp]
  rw [mul_div_cancel₀ _ h]

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] {A : ℝ}

theorem hasUniformDerivBounds_affine_pointSet (k : ℕ) (c : AdmissibleChartPoint A → ℝ) (L : AdmissibleChartPoint A → (ℝ × ℂ →L[ℝ] ℝ)) (C : ℝ) (hL : ∀ i, ‖L i‖ ≤ C)
    (hv : ∀ i, |c i + L i (i.1.pointTime, i.1.pointCoord)| ≤ C) : HasUniformDerivBounds k pointSet 1 fun i x => c i + L i x :=
  hasUniformDerivBounds_affine k pointSet 1 c L ⟨C, fun i => ⟨by simpa using hL i, fun x hx => by
    rw [pointSet, mem_singleton_iff] at hx; subst hx; simpa using hv i⟩⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_exp_pointTime_sub (k : ℕ) : HasUniformDerivBounds k pointSet 1 fun (i : AdmissibleChartPoint A) (x : ℝ × ℂ) => Real.exp (i.1.pointTime - x.1) := by
  have h := hasUniformDerivBounds_exp _ (hasUniformDerivBounds_affine_pointSet k (fun (i : AdmissibleChartPoint A) => i.1.pointTime) (fun _ => -ContinuousLinearMap.fst ℝ ℝ ℂ) 1
    (fun _ => by rw [norm_neg]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℂ) (fun i => by simp))
  exact hasUniformDerivBounds_congr _ h fun i x _ => Filter.Eventually.of_forall fun y => by simp [sub_eq_add_neg]

theorem hasUniformDerivBounds_relativeScales (k : ℕ) : HasUniformDerivBounds k pointSet 1 (relativeScales (A := A)) := by
  have h3 : HasUniformDerivBounds k pointSet 1 fun (i : AdmissibleChartPoint A) (x : ℝ × ℂ) => depthCoord i.1 x.2 / pointDepth i.1 := by
    have h := hasUniformDerivBounds_affine_pointSet k (fun (i : AdmissibleChartPoint A) => i.1.depth / pointDepth i.1)
      (fun i => (i.1.side * chartRadius i.1 / pointDepth i.1) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) 1
      (fun i => by
        refine (norm_smul_le _ _).trans ?_
        have hn : ‖Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)‖ ≤ 1 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            rw [Complex.reCLM_norm, one_mul]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)
        have hc : ‖i.1.side * chartRadius i.1 / pointDepth i.1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_side_eq_one, one_mul, abs_of_pos (chartRadius_pos i),
            abs_of_pos (pointDepth_pos i), div_le_one (pointDepth_pos i)]
          have := (pointDepth_bounds i).1; have := i.2.2.2.2.1; unfold chartRadius; linarith
        calc _ ≤ 1 * 1 := mul_le_mul hc hn (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
      (fun i => by
        have hx := (pointDepth_pos i).ne'
        have : i.1.depth / pointDepth i.1 + (i.1.side * chartRadius i.1 / pointDepth i.1) * i.1.pointCoord.re = 1 := by
          field_simp
          simp [pointDepth, depthCoord]
        simp [this])
    refine hasUniformDerivBounds_congr _ h fun i x _ => Filter.Eventually.of_forall fun y => ?_
    have hx := (pointDepth_pos i).ne'
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.reCLM_apply, smul_eq_mul]
    field_simp
    simp [depthCoord]
  exact hasUniformDerivBounds_prod_mk (hasUniformDerivBounds_const k pointSet 1 (fun _ => (1 : ℝ)) ⟨1, fun _ => by simp⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_prod_mk (hasUniformDerivBounds_exp_pointTime_sub k) h3)

theorem hasUniformDerivBounds_relativeScalesUnitDepth (k : ℕ) : HasUniformDerivBounds k pointSet 1 (relativeScalesUnitDepth (A := A)) :=
  hasUniformDerivBounds_prod_mk (hasUniformDerivBounds_const k pointSet 1 (fun _ => (1 : ℝ)) ⟨1, fun _ => by simp⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_prod_mk (hasUniformDerivBounds_exp_pointTime_sub k) (hasUniformDerivBounds_const k pointSet 1 (fun _ => (1 : ℝ)) ⟨1, fun _ => by simp⟩ (fun _ => zero_le_one)))

end
end MonopoleEquations.NeckCollarCharts
