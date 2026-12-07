import MonopoleEquations.ControlledCharts.UniformDerivBoundsOperations
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExpChartDerivBounds
open MonopoleEquations.BubbleGluing

def ExpChartParams (K : Set ℂ) (β₀ δ : ℝ) : Type := {q : ComplexTwoSpace × ℝ × ℝ // q.1.2 ∈ K ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
  q.2.2 ≤ β₀ / 2 ∧ q.2.2 ≤ 1 ∧ ‖q.1.1‖ * Real.exp (2 * q.2.1) ≤ δ}

def complexFstCLM : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp realFourSpaceToComplexPairCLM
def complexSndCLM : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp realFourSpaceToComplexPairCLM
theorem complexFstCLM_apply (x : RealFourSpace) : complexFstCLM x = (realFourSpaceToComplexPair x).1 := rfl
theorem complexSndCLM_apply (x : RealFourSpace) : complexSndCLM x = (realFourSpaceToComplexPair x).2 := rfl
def closedBallProdCthickening (K : Set ℂ) (β₀ δ : ℝ) : Set ComplexTwoSpace := closedBall (0 : ℂ) δ ×ˢ cthickening β₀ K

section
variable {K : Set ℂ} {β₀ δ : ℝ}
def scaleFactor (i : ExpChartParams K β₀ δ) : ℝ := 1 + i.1.2.1
def normMulExp (i : ExpChartParams K β₀ δ) : ℝ := ‖i.1.1.1‖ * Real.exp (2 * i.1.2.1)
def scaledFstCLM (i : ExpChartParams K β₀ δ) : RealFourSpace →L[ℝ] ℂ := (i.1.2.1 / scaleFactor i) • complexFstCLM
def expChart (i : ExpChartParams K β₀ δ) (x : RealFourSpace) : ComplexTwoSpace := (i.1.1.1 * Complex.exp (scaledFstCLM i x), i.1.1.2 + (i.1.2.2 / scaleFactor i) • complexSndCLM x)
def expChartOnDivisor (i : ExpChartParams K β₀ δ) (x : RealFourSpace) : ComplexTwoSpace := (0, i.1.1.2 + (i.1.2.2 / scaleFactor i) • complexSndCLM x)
def limitChartOnDivisor (i : ExpChartParams K β₀ δ) (x : RealFourSpace) : ComplexTwoSpace := (0, i.1.1.2 + i.1.2.2 • complexSndCLM x)
def chartDomain (i : ExpChartParams K β₀ δ) : Set RealFourSpace := ball 0 (2 * scaleFactor i)
def limitChartDomain : ExpChartParams K β₀ δ → Set RealFourSpace := fun _ => ball 0 2

theorem one_le_scaleFactor (i : ExpChartParams K β₀ δ) : 1 ≤ scaleFactor i := by have := i.2.2.1; unfold scaleFactor; linarith
theorem normMulExp_nonneg (i : ExpChartParams K β₀ δ) : 0 ≤ normMulExp i := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
theorem normMulExp_le (i : ExpChartParams K β₀ δ) : normMulExp i ≤ δ := i.2.2.2.2.2.2

theorem re_scaledFstCLM_le_of_mem_chartDomain (i : ExpChartParams K β₀ δ) {x : RealFourSpace} (hx : x ∈ chartDomain i) : (scaledFstCLM i x).re ≤ 2 * i.1.2.1 := by
  have h1 := re_fst_realFourSpaceToComplexPair_le_norm x
  have hx' : ‖x‖ < 2 * scaleFactor i := mem_ball_zero_iff.1 hx
  have hc := one_le_scaleFactor i
  have ha := i.2.2.1
  simp only [scaledFstCLM, ContinuousLinearMap.smul_apply, Complex.smul_re, smul_eq_mul, complexFstCLM_apply]
  have h2 : i.1.2.1 / scaleFactor i * (realFourSpaceToComplexPair x).1.re ≤ i.1.2.1 / scaleFactor i * (2 * scaleFactor i) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha (by linarith))
  have h3 : i.1.2.1 / scaleFactor i * (2 * scaleFactor i) = 2 * i.1.2.1 := by field_simp
  linarith

theorem norm_smul_complexSndCLM_le (i : ExpChartParams K β₀ δ) (r : ℝ) (hr : 0 ≤ r) {x : RealFourSpace} (hx : r * ‖x‖ ≤ 2 * i.1.2.2) :
    ‖r • complexSndCLM x‖ ≤ 2 * i.1.2.2 := by
  rw [norm_smul, Real.norm_of_nonneg hr, complexSndCLM_apply]
  exact (mul_le_mul_of_nonneg_left (norm_snd_realFourSpaceToComplexPair_le x) hr).trans hx

theorem div_scaleFactor_mul_norm_le_of_mem_chartDomain (i : ExpChartParams K β₀ δ) {x : RealFourSpace} (hx : x ∈ chartDomain i) : i.1.2.2 / scaleFactor i * ‖x‖ ≤ 2 * i.1.2.2 := by
  have hx' : ‖x‖ < 2 * scaleFactor i := mem_ball_zero_iff.1 hx
  have hc := one_le_scaleFactor i
  have h2 : i.1.2.2 / scaleFactor i * ‖x‖ ≤ i.1.2.2 / scaleFactor i * (2 * scaleFactor i) :=
    mul_le_mul_of_nonneg_left hx'.le (div_nonneg i.2.2.2.1 (by linarith))
  have h3 : i.1.2.2 / scaleFactor i * (2 * scaleFactor i) = 2 * i.1.2.2 := by field_simp
  linarith

theorem mul_norm_le_of_mem_limitChartDomain (i : ExpChartParams K β₀ δ) {x : RealFourSpace} (hx : x ∈ limitChartDomain i) : i.1.2.2 * ‖x‖ ≤ 2 * i.1.2.2 := by
  have hx' : ‖x‖ < 2 := mem_ball_zero_iff.1 hx
  nlinarith [i.2.2.2.1]

theorem add_smul_complexSndCLM_mem_cthickening (i : ExpChartParams K β₀ δ) (r : ℝ) (hr : 0 ≤ r) {x : RealFourSpace} (hx : r * ‖x‖ ≤ 2 * i.1.2.2) :
    i.1.1.2 + r • complexSndCLM x ∈ cthickening β₀ K := by
  refine mem_cthickening_of_dist_le _ i.1.1.2 β₀ K i.2.1 ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith [norm_smul_complexSndCLM_le i r hr hx, i.2.2.2.2.1]

theorem mapsTo_expChart (i : ExpChartParams K β₀ δ) : MapsTo (expChart i) (chartDomain i) (closedBallProdCthickening K β₀ δ) := by
  intro x hx
  refine ⟨?_, add_smul_complexSndCLM_mem_cthickening i _ (div_nonneg i.2.2.2.1 (by linarith [one_le_scaleFactor i])) (div_scaleFactor_mul_norm_le_of_mem_chartDomain i hx)⟩
  rw [mem_closedBall_zero_iff, show (expChart i x).1 = i.1.1.1 * Complex.exp (scaledFstCLM i x) from rfl, norm_mul, Complex.norm_exp]
  refine le_trans ?_ (normMulExp_le i)
  unfold normMulExp
  gcongr
  exact re_scaledFstCLM_le_of_mem_chartDomain i hx

theorem mapsTo_expChartOnDivisor (i : ExpChartParams K β₀ δ) : MapsTo (expChartOnDivisor i) (chartDomain i) (closedBallProdCthickening K β₀ δ) := by
  intro x hx
  refine ⟨?_, add_smul_complexSndCLM_mem_cthickening i _ (div_nonneg i.2.2.2.1 (by linarith [one_le_scaleFactor i])) (div_scaleFactor_mul_norm_le_of_mem_chartDomain i hx)⟩
  rw [mem_closedBall_zero_iff, show (expChartOnDivisor i x).1 = 0 from rfl, norm_zero]
  exact (normMulExp_nonneg i).trans (normMulExp_le i)

theorem mapsTo_limitChartOnDivisor (i : ExpChartParams K β₀ δ) : MapsTo (limitChartOnDivisor i) (limitChartDomain i) (closedBallProdCthickening K β₀ δ) := by
  intro x hx
  refine ⟨?_, add_smul_complexSndCLM_mem_cthickening i _ i.2.2.2.1 (mul_norm_le_of_mem_limitChartDomain i hx)⟩
  rw [mem_closedBall_zero_iff, show (limitChartOnDivisor i x).1 = 0 from rfl, norm_zero]
  exact (normMulExp_nonneg i).trans (normMulExp_le i)
end
end MonopoleEquations.ExpChartDerivBounds
