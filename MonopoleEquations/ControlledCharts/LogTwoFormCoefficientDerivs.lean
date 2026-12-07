import MonopoleEquations.ControlledCharts.LogVolumeDensitySmoothness
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

lemma fderiv_apply_of_hasDerivAt_partial {h : ComplexTwoSpace → ℂ} {z : ComplexTwoSpace} (hd : DifferentiableAt ℂ h z) {p1 p2 : ℂ}
    (h1 : HasDerivAt (fun t => h (t, z.2)) p1 z.1) (h2 : HasDerivAt (fun t => h (z.1, t)) p2 z.2) (a b : ℂ) :
    fderiv ℂ h z (a, b) = a * p1 + b * p2 := by
  have e1 : HasDerivAt (fun t : ℂ => ((t, z.2) : ComplexTwoSpace)) ((1, 0) : ComplexTwoSpace) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have e2 : HasDerivAt (fun t : ℂ => ((z.1, t) : ComplexTwoSpace)) ((0, 1) : ComplexTwoSpace) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have u1 := h1.unique (hd.hasFDerivAt.comp_hasDerivAt z.1 e1)
  have u2 := h2.unique (hd.hasFDerivAt.comp_hasDerivAt z.2 e2)
  have : ((a, b) : ComplexTwoSpace) = a • ((1, 0) : ComplexTwoSpace) + b • ((0, 1) : ComplexTwoSpace) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, ← u1, ← u2, smul_eq_mul, smul_eq_mul]

lemma analyticAt_logTwoFormCoefficients (i : Fin 5) (u : ComplexTwoSpace) : AnalyticAt ℂ (fun p : ComplexTwoSpace => logTwoFormCoefficients p i) u := by
  have A : AnalyticAt ℂ (fun p : ComplexTwoSpace => p.1) u := analyticAt_fst
  have B : AnalyticAt ℂ (fun p : ComplexTwoSpace => p.2) u := analyticAt_snd
  revert i
  refine forall_fin_five_of ?_ ?_ ?_ ?_ ?_ <;> simp only [logTwoFormCoefficients, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  · exact A.mul (((((analyticAt_const.add A).mul B).sub analyticAt_const).pow 2).sub ((A.pow 2).mul (B.pow 2)))
  · exact (analyticAt_const.mul (A.pow 2)).mul (B.pow 2)
  · exact ((analyticAt_const.mul A).mul B).mul (((analyticAt_const.add A).mul B).sub analyticAt_const)
  · exact (analyticAt_const.mul A).mul (B.pow 2)
  · exact ((((analyticAt_const.add A).mul B).sub analyticAt_const).pow 2).sub (B.pow 2)

section
variable (x s : ℂ)
def partialXSquareDiffProduct : ℂ := (((1 + x) * s - 2) ^ 2 - x ^ 2 * s ^ 2) + x * (2 * ((1 + x) * s - 2) * s - 2 * x * s ^ 2)
def partialSSquareDiffProduct : ℂ := x * (2 * ((1 + x) * s - 2) * (1 + x) - 2 * x ^ 2 * s)
def partialXSqrtSevenSqProduct : ℂ := ((√7 : ℝ) : ℂ) * 2 * x * s ^ 2
def partialSSqrtSevenSqProduct : ℂ := ((√7 : ℝ) : ℂ) * x ^ 2 * 2 * s
def partialXLinearProduct : ℂ := 2 * s * ((1 + x) * s - 2) + 2 * x * s * s
def partialSLinearProduct : ℂ := 2 * x * ((1 + x) * s - 2) + 2 * x * s * (1 + x)
def partialXSqrtSevenProduct (_x s : ℂ) : ℂ := ((√7 : ℝ) : ℂ) * s ^ 2
def partialSSqrtSevenProduct : ℂ := ((√7 : ℝ) : ℂ) * x * 2 * s
def partialXShiftedSqSubSq : ℂ := 2 * ((1 + x) * s - 2) * s
def partialSShiftedSqSubSq : ℂ := 2 * ((1 + x) * s - 2) * (1 + x) - 2 * s

lemma hasDerivAt_logTwoFormCoefficients_zero_fst : HasDerivAt (fun t => logTwoFormCoefficients (t, s) 0) (partialXSquareDiffProduct x s) x := by
  have e : (fun t => logTwoFormCoefficients (t, s) 0) = fun t => t * (((1 + t) * s - 2) ^ 2 - t ^ 2 * s ^ 2) := by
    funext t; rfl
  rw [e]
  exact ((hasDerivAt_id' x).mul (((((((hasDerivAt_id' x).const_add 1).mul_const s).sub_const 2).pow 2)).sub
    (((hasDerivAt_id' x).pow 2).mul_const (s ^ 2)))).congr_deriv (by simp only [partialXSquareDiffProduct, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_zero_snd : HasDerivAt (fun t => logTwoFormCoefficients (x, t) 0) (partialSSquareDiffProduct x s) s := by
  have e : (fun t => logTwoFormCoefficients (x, t) 0) = fun t => x * (((1 + x) * t - 2) ^ 2 - x ^ 2 * t ^ 2) := by
    funext t; rfl
  rw [e]
  exact ((((((hasDerivAt_id' s).const_mul (1 + x)).sub_const 2).pow 2).sub
    (((hasDerivAt_id' s).pow 2).const_mul (x ^ 2))).const_mul x).congr_deriv
    (by simp only [partialSSquareDiffProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_one_fst : HasDerivAt (fun t => logTwoFormCoefficients (t, s) 1) (partialXSqrtSevenSqProduct x s) x := by
  have e : (fun t => logTwoFormCoefficients (t, s) 1) = fun t => ((√7 : ℝ) : ℂ) * t ^ 2 * s ^ 2 := by
    funext t; rfl
  rw [e]
  exact ((((hasDerivAt_id' x).pow 2).const_mul ((√7 : ℝ) : ℂ)).mul_const (s ^ 2)).congr_deriv
    (by simp only [partialXSqrtSevenSqProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_one_snd : HasDerivAt (fun t => logTwoFormCoefficients (x, t) 1) (partialSSqrtSevenSqProduct x s) s := by
  have e : (fun t => logTwoFormCoefficients (x, t) 1) = fun t => ((√7 : ℝ) : ℂ) * x ^ 2 * t ^ 2 := by
    funext t; rfl
  rw [e]
  exact (((hasDerivAt_id' s).pow 2).const_mul (((√7 : ℝ) : ℂ) * x ^ 2)).congr_deriv
    (by simp only [partialSSqrtSevenSqProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_two_fst : HasDerivAt (fun t => logTwoFormCoefficients (t, s) 2) (partialXLinearProduct x s) x := by
  have e : (fun t => logTwoFormCoefficients (t, s) 2) = fun t => 2 * t * s * ((1 + t) * s - 2) := by
    funext t; rfl
  rw [e]
  exact ((((hasDerivAt_id' x).const_mul 2).mul_const s).mul
    ((((hasDerivAt_id' x).const_add 1).mul_const s).sub_const 2)).congr_deriv
    (by simp only [partialXLinearProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_two_snd : HasDerivAt (fun t => logTwoFormCoefficients (x, t) 2) (partialSLinearProduct x s) s := by
  have e : (fun t => logTwoFormCoefficients (x, t) 2) = fun t => 2 * x * t * ((1 + x) * t - 2) := by
    funext t; rfl
  rw [e]
  exact (((hasDerivAt_id' s).const_mul (2 * x)).mul
    (((hasDerivAt_id' s).const_mul (1 + x)).sub_const 2)).congr_deriv
    (by simp only [partialSLinearProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_three_fst : HasDerivAt (fun t => logTwoFormCoefficients (t, s) 3) (partialXSqrtSevenProduct x s) x := by
  have e : (fun t => logTwoFormCoefficients (t, s) 3) = fun t => ((√7 : ℝ) : ℂ) * t * s ^ 2 := by
    funext t; rfl
  rw [e]
  exact (((hasDerivAt_id' x).const_mul ((√7 : ℝ) : ℂ)).mul_const (s ^ 2)).congr_deriv
    (by simp only [partialXSqrtSevenProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_three_snd : HasDerivAt (fun t => logTwoFormCoefficients (x, t) 3) (partialSSqrtSevenProduct x s) s := by
  have e : (fun t => logTwoFormCoefficients (x, t) 3) = fun t => ((√7 : ℝ) : ℂ) * x * t ^ 2 := by
    funext t; rfl
  rw [e]
  exact (((hasDerivAt_id' s).pow 2).const_mul (((√7 : ℝ) : ℂ) * x)).congr_deriv
    (by simp only [partialSSqrtSevenProduct]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_four_fst : HasDerivAt (fun t => logTwoFormCoefficients (t, s) 4) (partialXShiftedSqSubSq x s) x := by
  have e : (fun t => logTwoFormCoefficients (t, s) 4) = fun t => ((1 + t) * s - 2) ^ 2 - s ^ 2 := by
    funext t; rfl
  rw [e]
  exact ((((((hasDerivAt_id' x).const_add 1).mul_const s).sub_const 2).pow 2).sub_const (s ^ 2)).congr_deriv
    (by simp only [partialXShiftedSqSubSq]; norm_num only <;> ring)
lemma hasDerivAt_logTwoFormCoefficients_four_snd : HasDerivAt (fun t => logTwoFormCoefficients (x, t) 4) (partialSShiftedSqSubSq x s) s := by
  have e : (fun t => logTwoFormCoefficients (x, t) 4) = fun t => ((1 + x) * t - 2) ^ 2 - t ^ 2 := by
    funext t; rfl
  rw [e]
  exact (((((hasDerivAt_id' s).const_mul (1 + x)).sub_const 2).pow 2).sub
    ((hasDerivAt_id' s).pow 2)).congr_deriv (by simp only [partialSShiftedSqSubSq]; norm_num only <;> ring)
end

end MonopoleEquations.NegInversionSymmetryInvariance
