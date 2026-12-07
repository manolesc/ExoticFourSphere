import MonopoleEquations.ControlledCharts.DeepTubeChartCompatibility
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

def diagonalExpChart (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : ComplexTwoSpace := (z.1 * Complex.exp (α * ξ.1), z.2 * Complex.exp (β * ξ.2))

lemma diagonalExpChart_zero (z : ComplexTwoSpace) (α β : ℝ) : diagonalExpChart z α β 0 = z := by
  simp [diagonalExpChart]

lemma diagonalExpChart_fst_ne_zero (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h : z.1 ≠ 0) : (diagonalExpChart z α β ξ).1 ≠ 0 :=
  mul_ne_zero h (Complex.exp_ne_zero _)
lemma diagonalExpChart_snd_ne_zero (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h : z.2 ≠ 0) : (diagonalExpChart z α β ξ).2 ≠ 0 :=
  mul_ne_zero h (Complex.exp_ne_zero _)

lemma logNorm_mul_exp (a : ℂ) (α : ℝ) (w : ℂ) (h : a ≠ 0) :
    logNorm (a * Complex.exp (α * w)) = logNorm a + α * w.re := by
  unfold logNorm
  rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 h) (Real.exp_pos _).ne', Real.log_exp]
  simp

lemma logNorm_diagonalExpChart_fst (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h : z.1 ≠ 0) : logNorm (diagonalExpChart z α β ξ).1 = logNorm z.1 + α * ξ.1.re :=
  logNorm_mul_exp _ _ _ h
lemma logNorm_diagonalExpChart_snd (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h : z.2 ≠ 0) : logNorm (diagonalExpChart z α β ξ).2 = logNorm z.2 + β * ξ.2.re :=
  logNorm_mul_exp _ _ _ h

lemma hasFDerivAt_diagonalExpChart (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) :
    HasFDerivAt (diagonalExpChart z α β) (((z.1 * (Complex.exp (α * ξ.1) * (α * 1))) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      ((z.2 * (Complex.exp (β * ξ.2) * (β * 1))) • ContinuousLinearMap.snd ℂ ℂ ℂ)) ξ := by
  have h1 : HasDerivAt (fun w : ℂ => z.1 * Complex.exp (α * w)) (z.1 * (Complex.exp (α * ξ.1) * (α * 1))) ξ.1 :=
    (((hasDerivAt_id ξ.1).const_mul (α : ℂ)).cexp).const_mul z.1
  have h2 : HasDerivAt (fun w : ℂ => z.2 * Complex.exp (β * w)) (z.2 * (Complex.exp (β * ξ.2) * (β * 1))) ξ.2 :=
    (((hasDerivAt_id ξ.2).const_mul (β : ℂ)).cexp).const_mul z.2
  exact (h1.comp_hasFDerivAt ξ (hasFDerivAt_fst)).prodMk (h2.comp_hasFDerivAt ξ (hasFDerivAt_snd))

lemma complexDerivDet_diagonalExpChart (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : complexDerivDet (diagonalExpChart z α β) ξ =
    (z.1 * (Complex.exp (α * ξ.1) * (α * 1))) * (z.2 * (Complex.exp (β * ξ.2) * (β * 1))) := by
  unfold complexDerivDet
  rw [(hasFDerivAt_diagonalExpChart z α β ξ).fderiv]
  simp

lemma analyticAt_diagonalExpChart (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : AnalyticAt ℂ (diagonalExpChart z α β) ξ := by
  unfold diagonalExpChart
  exact (analyticAt_const.mul (analyticAt_const.mul analyticAt_fst).cexp).prod
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_snd).cexp)

lemma isHolomorphicWithSignAt_diagonalExpChart (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (ha : α ≠ 0) (hb : β ≠ 0) :
    IsHolomorphicWithSignAt (diagonalExpChart z α β) 1 ξ := by
  refine Or.inl ⟨rfl, analyticAt_diagonalExpChart z α β ξ, ?_⟩
  rw [complexDerivDet_diagonalExpChart]
  have : (α : ℂ) ≠ 0 := by exact_mod_cast ha
  have : (β : ℂ) ≠ 0 := by exact_mod_cast hb
  simp_all [Complex.exp_ne_zero]

lemma logAbsDetFDeriv_diagonalExpChart [Fact LogAbsDetFDerivPullbackProperties] (z : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) (ha : 0 < α) (hb : 0 < β) :
    logAbsDetFDeriv (diagonalExpChart z α β) ξ = 2 * (logNorm z.1 + Real.log α + α * ξ.1.re + (logNorm z.2 + Real.log β + β * ξ.2.re)) := by
  obtain ⟨-, -, -, h⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 ξ (isHolomorphicWithSignAt_diagonalExpChart z α β ξ h1 h2 ha.ne' hb.ne')
  rw [(h rfl).1, complexDerivDet_diagonalExpChart]
  congr 1
  unfold logNorm
  have e1 : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have e2 : ‖(β : ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
  simp only [norm_mul, Complex.norm_exp, mul_one, e1, e2]
  have n1 : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have n2 : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.2 h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp]
  simp
  ring

end MonopoleEquations.CornerChartEstimates
