import MonopoleEquations.ControlledCharts.LogSumSquaresTwoFormPositivity
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

lemma contDiffAt_pantsLogDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : ContDiffAt ℝ ∞ pantsLogDensity w := by
  have c1 : ContDiff ℝ ∞ (fun y : ℂ => (1 + ‖y‖ ^ 2 + ‖y - 1‖ ^ 2) / 2) :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).add ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const 2
  have hne : w * (w - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have c2 : ContDiffAt ℝ ∞ (fun y : ℂ => logNorm (y * (y - 1))) w :=
    ((contDiff_id.mul (contDiff_id.sub contDiff_const)).contDiffAt.norm ℝ hne).log (norm_ne_zero_iff.mpr hne)
  exact (c1.contDiffAt.log (by positivity)).sub (contDiffAt_const.mul c2)

lemma isSmoothNear_pantsLogDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : IsSmoothNear pantsLogDensity w := by
  have ho : IsOpen {y : ℂ | y ≠ 0 ∧ y ≠ 1} := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)
  exact Filter.eventually_of_mem (ho.mem_nhds ⟨h0, h1⟩) fun y hy => contDiffAt_pantsLogDensity hy.1 hy.2

lemma pantsLogDensity_conj (w : ℂ) : pantsLogDensity ((starRingEnd ℂ) w) = pantsLogDensity w := by
  have e1 : ‖(starRingEnd ℂ) w - 1‖ = ‖w - 1‖ := by
    rw [show (starRingEnd ℂ) w - 1 = (starRingEnd ℂ) (w - 1) by simp, Complex.norm_conj]
  have e2 : ‖(starRingEnd ℂ) w * ((starRingEnd ℂ) w - 1)‖ = ‖w * (w - 1)‖ := by
    rw [norm_mul, norm_mul, e1, Complex.norm_conj]
  simp only [pantsLogDensity, logNorm, e1, e2, Complex.norm_conj]

lemma pantsLogDensity_one_sub (w : ℂ) : pantsLogDensity (1 - w) = pantsLogDensity w := by
  have e1 : ‖1 - w - 1‖ = ‖w‖ := by rw [sub_sub_cancel_left, norm_neg]
  have e2 : ‖(1 - w) * (1 - w - 1)‖ = ‖w * (w - 1)‖ := by
    rw [norm_mul, norm_mul, e1, norm_sub_rev]; ring
  simp only [pantsLogDensity, logNorm, e1, e2, norm_sub_rev (1 : ℂ) w]
  ring_nf

lemma pantsLogDensity_inv_sub_logNorm {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : pantsLogDensity w⁻¹ - 4 * logNorm w = pantsLogDensity w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have hm : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have e1 : ‖w⁻¹ - 1‖ = ‖w - 1‖ / ‖w‖ := by
    rw [show w⁻¹ - 1 = (1 - w) / w by field_simp, norm_div, norm_sub_rev]
  have e2 : (1 + ‖w⁻¹‖ ^ 2 + ‖w⁻¹ - 1‖ ^ 2) / 2 = ((1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2) / ‖w‖ ^ 2 := by
    rw [e1, norm_inv]; field_simp; ring
  have e3 : ‖w⁻¹ * (w⁻¹ - 1)‖ = ‖w - 1‖ / ‖w‖ ^ 2 := by
    rw [norm_mul, e1, norm_inv]; field_simp
  simp only [pantsLogDensity, logNorm, e2, e3, norm_mul]
  rw [Real.log_div (by positivity) (by positivity), Real.log_div hm.ne' (by positivity), Real.log_pow,
    Real.log_mul hn.ne' hm.ne']
  push_cast; ring

def basisSections (i : Fin 3) (p : ComplexTwoSpace) : ℂ := (![1, p.1, p.1 - 1] : Fin 3 → ℂ) i
def fstMulFstSubOne (p : ComplexTwoSpace) : ℂ := p.1 * (p.1 - 1)

lemma pantsLogDensity_eq_log_sum_sq_basisSections (z : ComplexTwoSpace) : pantsLogDensity z.1 = (Real.log (∑ i, ‖basisSections i z‖ ^ 2) - 2 * logNorm (fstMulFstSubOne z)) - Real.log 2 := by
  simp only [pantsLogDensity, basisSections, fstMulFstSubOne, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, norm_one, one_pow]
  rw [Real.log_div (by positivity) (by norm_num)]; ring

lemma analyticAt_basisSections (i : Fin 3) (z : ComplexTwoSpace) : AnalyticAt ℂ (basisSections i) z := by
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_fst
  · exact analyticAt_fst.sub analyticAt_const

lemma sum_sum_pos_of_nonneg_of_pos {n : ℕ} {F : Fin n → Fin n → ℝ} (hF : ∀ i j, 0 ≤ F i j) (i j : Fin n) (h : 0 < F i j) :
    0 < ∑ i, ∑ j, F i j :=
  Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hF i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hF i j) ⟨j, Finset.mem_univ _, h⟩⟩

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

lemma sum_second_deriv_pantsLogDensity_pos {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : 0 < Laplacian.laplacian pantsLogDensity w := by
  have LA : ComplexSecondDerivCalculus := Fact.out
  have HA : HolomorphicMapCalculus := Fact.out
  have hz : realFourSpaceToComplexPair (complexPairToRealFourSpace (w, 0)) = (w, 0) := realFourSpaceToComplexPair_complexPairToRealFourSpace _
  have hzv : realFourSpaceToComplexPair (complexPairToRealFourSpace (1, 0)) = (1, 0) := realFourSpaceToComplexPair_complexPairToRealFourSpace _
  have O := (HA.inner_complexSecondDeriv_coord_eq_traceSecondDeriv (g := pantsLogDensity) (x := complexPairToRealFourSpace (w, 0))).1 (by rw [hz]; exact isSmoothNear_pantsLogDensity h0 h1) (complexPairToRealFourSpace (1, 0))
  have hne : ∃ i, basisSections i (realFourSpaceToComplexPair (complexPairToRealFourSpace (w, 0))) ≠ 0 := ⟨0, by rw [hz]; simp [basisSections]⟩
  have FS := HA.inner_complexSecondDeriv_log_sum_sq (h := basisSections) (x := complexPairToRealFourSpace (w, 0)) (fun i => analyticAt_basisSections i _) hne
  have hhp : AnalyticAt ℂ fstMulFstSubOne (realFourSpaceToComplexPair (complexPairToRealFourSpace (w, 0))) := analyticAt_fst.mul (analyticAt_fst.sub analyticAt_const)
  have hhp0 : fstMulFstSubOne (realFourSpaceToComplexPair (complexPairToRealFourSpace (w, 0))) ≠ 0 := by rw [hz]; exact mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have pl := (HA.complexSecondDeriv_of_analyticAt hhp).2.2.2.1 hhp0
  have sF := FS.1
  have sA : IsSmoothNear (fun y => Real.log (∑ i, ‖basisSections i (realFourSpaceToComplexPair y)‖ ^ 2) - 2 * logNorm (fstMulFstSubOne (realFourSpaceToComplexPair y))) (complexPairToRealFourSpace (w, 0)) :=
    (sF.and pl.1).mono fun y hy => hy.1.sub (contDiffAt_const.mul hy.2)
  have L1 : complexSecondDeriv (fun y => pantsLogDensity (realFourSpaceToComplexPair y).1) (complexPairToRealFourSpace (w, 0)) =
      complexSecondDeriv (fun y => Real.log (∑ i, ‖basisSections i (realFourSpaceToComplexPair y)‖ ^ 2)) (complexPairToRealFourSpace (w, 0)) := by
    rw [show (fun y => pantsLogDensity (realFourSpaceToComplexPair y).1) = fun y => (Real.log (∑ i, ‖basisSections i (realFourSpaceToComplexPair y)‖ ^ 2) - 2 * logNorm (fstMulFstSubOne (realFourSpaceToComplexPair y))) -
      Real.log 2 from funext fun y => pantsLogDensity_eq_log_sum_sq_basisSections (realFourSpaceToComplexPair y)]
    rw [(LA.complexSecondDeriv_add_sub sA (Filter.Eventually.of_forall fun _ => contDiffAt_const)).2]
    have hc : complexSecondDeriv (fun _ : RealFourSpace => Real.log 2) (complexPairToRealFourSpace (w, 0)) = 0 := by simpa using LA.complexSecondDeriv_const_add_linear (Real.log 2) 0 (complexPairToRealFourSpace (w, 0))
    rw [hc, sub_zero, complexSecondDeriv_sub_two_mul_logNorm sF hhp hhp0]
  rw [L1, FS.2 (complexPairToRealFourSpace (1, 0)), hz, hzv] at O
  have num : 0 < ∑ i, ∑ j, ‖basisSections i (w, 0) * fderiv ℂ (basisSections j) (w, 0) (1, 0) -
      basisSections j (w, 0) * fderiv ℂ (basisSections i) (w, 0) (1, 0)‖ ^ 2 := by
    refine sum_sum_pos_of_nonneg_of_pos (fun i j => by positivity) 0 1 ?_
    have d0 : fderiv ℂ (basisSections 0) (w, 0) (1, 0) = 0 := by
      rw [fderiv_apply_of_hasDerivAt_partial (z := (w, 0)) (analyticAt_basisSections 0 _).differentiableAt (hasDerivAt_const w (1 : ℂ)) (hasDerivAt_const (0 : ℂ) (1 : ℂ))]; ring
    have d1 : fderiv ℂ (basisSections 1) (w, 0) (1, 0) = 1 := by
      rw [fderiv_apply_of_hasDerivAt_partial (z := (w, 0)) (analyticAt_basisSections 1 _).differentiableAt (hasDerivAt_id' w) (hasDerivAt_const (0 : ℂ) w)]; ring
    rw [d0, d1]; simp [basisSections]
  have hS : 0 < ∑ i, ‖basisSections i (w, 0)‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_univ _, by simp [basisSections]⟩
  have := div_pos num (pow_pos hS 2)
  rw [O] at this
  simp at this
  linarith

end

end MonopoleEquations.NegInversionSymmetryInvariance
