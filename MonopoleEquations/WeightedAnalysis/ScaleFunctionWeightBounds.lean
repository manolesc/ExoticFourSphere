import MonopoleEquations.WeightedAnalysis.WeightedFieldScaledJetBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem scaleFunctions_bounds_near_origin (hG : ScaleFunctionsProperties) {z : ℂ} (hz : z ∈ originComplement) (hz1 : ‖z‖ ≤ 1) : 0 < ‖z‖ ∧ 1 ≤ slowWeight z ∧ lengthScale z ≤ 2 * ‖z‖ ∧
    ‖z‖ ≤ lengthScale z ∧ ‖z‖ ≤ doubledLengthScale z ∧ doubledLengthScale z ≤ 4 * ‖z‖ ∧ 1 ≤ coshWeight z ∧ coshWeight z ≤ 9 := by
  obtain ⟨-, -, hER, hOm, -⟩ := hG
  have hz0 : z ≠ 0 := hz
  have h2 : (2 : ℂ) * z ∈ originComplement := mul_ne_zero two_ne_zero hz0
  have hn2 : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by rw [norm_mul]; norm_num
  obtain ⟨a1, a2, -⟩ := hOm z hz
  obtain ⟨b1, b2, -⟩ := hOm _ h2
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : ∀ x : ℝ, |x| ≤ 1 → Real.cosh x ≤ 3 := fun x hx => by
    have h1 := Real.cosh_le_exp_half_sq x
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    have h3 : Real.exp (x ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hre := hc _ (le_trans (Complex.abs_re_le_norm z) hz1)
  have him := hc _ (le_trans (Complex.abs_im_le_norm z) hz1)
  have c1 := Real.one_le_cosh z.re
  have c2 := Real.one_le_cosh z.im
  refine ⟨hr, (hER z).2.2.1, a1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [min_eq_left hz1] at a2; exact a2
  · show ‖z‖ ≤ lengthScale (2 * z)
    refine le_trans ?_ b2; rw [hn2]; exact le_min (by linarith) hz1
  · show lengthScale (2 * z) ≤ 4 * ‖z‖
    rw [hn2] at b1; linarith
  · show 1 ≤ Real.cosh z.re * Real.cosh z.im; nlinarith
  · show Real.cosh z.re * Real.cosh z.im ≤ 9; nlinarith

theorem scaleFunctions_bounds_away_from_origin (hG : ScaleFunctionsProperties) (hM : WeightProperties) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    1 ≤ slowWeight z ∧ 1 / 2 ≤ lengthScale z ∧ lengthScale z ≤ 1 ∧ doubledLengthScale z = 1 ∧ 1 ≤ coshWeight z := by
  obtain ⟨-, -, hER, hOm, -⟩ := hG
  have hz0 : z ∈ originComplement := by
    show z ≠ 0; intro h; rw [h, norm_zero] at hz; norm_num at hz
  obtain ⟨-, a2, -⟩ := hOm z hz0
  refine ⟨(hER z).2.2.1, le_trans (le_min hz (by norm_num)) a2, (hER z).2.1, ((hM.2.2.2.2.2.1 z).2.2.2.2.2.1 hz), ?_⟩
  show 1 ≤ Real.cosh z.re * Real.cosh z.im
  nlinarith [Real.one_le_cosh z.re, Real.one_le_cosh z.im]

theorem coneExponentAt_bounds (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : 2 / 3 ≤ D.coneExponentAt s ∧ D.coneExponentAt s ≤ 1 :=
  ((hM.2.2.2.2.2.2 D hD).2.2.2.1 s).2

theorem weights_bounds_near_origin (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (hz1 : ‖z‖ ≤ 1) :
    D.baseConnectionWeight s z ≤ 4 * ‖z‖ ^ (1 / 10 - D.coneExponentAt s) ∧ (D.baseConnectionWeight s z)⁻¹ ≤ 6 * slowWeight z * ‖z‖ ^ (D.coneExponentAt s - 1 / 10) ∧
    D.fiberConnectionWeight s z ≤ 4 * ‖z‖ ^ (-(1 / 10) : ℝ) ∧ (D.fiberConnectionWeight s z)⁻¹ ≤ 6 * slowWeight z * ‖z‖ ^ (1 / 10 : ℝ) ∧
    D.spinorWeight s z ≤ 4 * ‖z‖ ^ (-(D.coneExponentAt s / 2)) ∧ (D.spinorWeight s z)⁻¹ ≤ 6 * slowWeight z * ‖z‖ ^ (D.coneExponentAt s / 2) := by
  obtain ⟨hr, hR, hL2, hLr, hla, hla4, hW, hW9⟩ := scaleFunctions_bounds_near_origin hG hz hz1
  obtain ⟨k1, k2⟩ := coneExponentAt_bounds hM D hD s
  have ta := weightFormula_bounds_near_origin hr hR hL2 hLr hla hla4 hW hW9 (by linarith) k2 (e := 1 / 10) (by norm_num) (by norm_num)
  have th := weightFormula_bounds_near_origin hr hR hL2 hLr hla hla4 hW hW9 (by linarith) k2 (e := D.coneExponentAt s - 1 / 10) (by linarith) (by linarith)
  have tf := weightFormula_bounds_near_origin hr hR hL2 hLr hla hla4 hW hW9 (by linarith) k2 (e := D.coneExponentAt s / 2) (by linarith) (by linarith)
  rw [show D.coneExponentAt s - 1 / 10 - D.coneExponentAt s = -(1 / 10) by ring, show D.coneExponentAt s - (D.coneExponentAt s - 1 / 10) = 1 / 10 by ring] at th
  rw [show D.coneExponentAt s / 2 - D.coneExponentAt s = -(D.coneExponentAt s / 2) by ring, show D.coneExponentAt s - D.coneExponentAt s / 2 = D.coneExponentAt s / 2 by ring] at tf
  exact ⟨ta.1, ta.2, th.1, th.2, tf.1, tf.2⟩

theorem weights_bounds_away_from_origin (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    coshWeight z * D.baseConnectionWeight s z ^ 2 ≤ 4 ∧ (D.baseConnectionWeight s z)⁻¹ ^ 2 ≤ slowWeight z ^ 2 * coshWeight z ∧
    coshWeight z * D.fiberConnectionWeight s z ^ 2 ≤ 4 ∧ (D.fiberConnectionWeight s z)⁻¹ ^ 2 ≤ slowWeight z ^ 2 * coshWeight z ∧
    coshWeight z * D.spinorWeight s z ^ 2 ≤ 4 ∧ (D.spinorWeight s z)⁻¹ ^ 2 ≤ slowWeight z ^ 2 * coshWeight z := by
  obtain ⟨hR, hL, hL1, hl, hW⟩ := scaleFunctions_bounds_away_from_origin hG hM hz
  obtain ⟨k1, k2⟩ := coneExponentAt_bounds hM D hD s
  have t := weightFormula_bounds_away_from_origin hR hL hL1 hW (by linarith) k2
  have e : ∀ e : ℝ, (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹ * doubledLengthScale z ^ e = (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹ := by
    intro e; rw [hl, Real.one_rpow, mul_one]
  have ha : D.baseConnectionWeight s z = (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹ := e _
  have hh : D.fiberConnectionWeight s z = (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹ := e _
  have hf : D.spinorWeight s z = (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹ := e _
  rw [ha, hh, hf]
  exact ⟨t.1, t.2, t.1, t.2, t.1, t.2⟩

theorem isWeightFamily_contDiffOn {m : ℝ → ℂ → ℝ} (hm : IsWeightFamily m) (t : ℝ) : ContDiffOn ℝ ∞ (m t) originComplement := by
  have := hm.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨Set.mem_univ t, hz⟩)
  exact this

theorem le_mul_sq_of_coeff_le {x C C' m : ℝ} (h : x ≤ C * m ^ 2) (hC : C ≤ C') : x ≤ C' * m ^ 2 :=
  le_trans h (mul_le_mul_of_nonneg_right hC (sq_nonneg m))

theorem weights_scaledJetNormSq_le_uniform (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (k : ℕ) : ∃ Cw, ∀ s, ∀ z ∈ originComplement, ∀ i ≤ k,
    scaledJetNormSq i (D.baseConnectionWeight s) z ≤ Cw * D.baseConnectionWeight s z ^ 2 ∧ scaledJetNormSq i (D.fiberConnectionWeight s) z ≤ Cw * D.fiberConnectionWeight s z ^ 2 ∧
    scaledJetNormSq i (D.spinorWeight s) z ≤ Cw * D.spinorWeight s z ^ 2 ∧ scaledJetNormSq i (fun w => (D.baseConnectionWeight s w)⁻¹) z ≤ Cw * ((D.baseConnectionWeight s z)⁻¹) ^ 2 ∧
    scaledJetNormSq i (fun w => (D.fiberConnectionWeight s w)⁻¹) z ≤ Cw * ((D.fiberConnectionWeight s z)⁻¹) ^ 2 ∧
    scaledJetNormSq i (fun w => (D.spinorWeight s w)⁻¹) z ≤ Cw * ((D.spinorWeight s z)⁻¹) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -, -, -, -, -, hia, hih, hif, -⟩ := hM.2.2.2.2.2.2 D hD
  obtain ⟨C1, h1⟩ := isWeightFamily_scaledJetNormSq_le_uniform hwa k
  obtain ⟨C2, h2⟩ := isWeightFamily_scaledJetNormSq_le_uniform hwh k
  obtain ⟨C3, h3⟩ := isWeightFamily_scaledJetNormSq_le_uniform hwf k
  obtain ⟨C4, h4⟩ := isWeightFamily_scaledJetNormSq_le_uniform hia k
  obtain ⟨C5, h5⟩ := isWeightFamily_scaledJetNormSq_le_uniform hih k
  obtain ⟨C6, h6⟩ := isWeightFamily_scaledJetNormSq_le_uniform hif k
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max C5 C6), fun s z hz i hi => ?_⟩
  have hc := abs_clampUnitInterval_le_one s
  obtain ⟨ea, eh, ef⟩ := weights_clampUnitInterval D s
  have g1 := h1 _ hc z hz i hi
  have g2 := h2 _ hc z hz i hi
  have g3 := h3 _ hc z hz i hi
  have g₄ := h4 _ hc z hz i hi
  have g5 := h5 _ hc z hz i hi
  have g6 := h6 _ hc z hz i hi
  simp only [ea, eh, ef] at g1 g2 g3 g₄ g5 g6
  refine ⟨le_mul_sq_of_coeff_le g1 ?_, le_mul_sq_of_coeff_le g2 ?_, le_mul_sq_of_coeff_le g3 ?_, le_mul_sq_of_coeff_le g₄ ?_, le_mul_sq_of_coeff_le g5 ?_, le_mul_sq_of_coeff_le g6 ?_⟩ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]
end WeightedFieldDecomposition
end MonopoleEquations
