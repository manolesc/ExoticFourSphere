import MonopoleEquations.ControlledCharts.CornerLogNormCoordinate
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

def complexCoordCutoff (h : ComplexTwoSpace →L[ℂ] ℂ) (m s3 : ℝ) (y : RealFourSpace) : ℝ := smoothStep (-m * logNormCoordinate h y - s3)

theorem fderiv_and_complexSecondDeriv_complexCoordCutoff (h : ComplexTwoSpace →L[ℂ] ℂ) {x : RealFourSpace} (hx : h (realFourSpaceToComplexPair x) ≠ 0) (m s3 : ℝ) :
    IsSmoothNear (complexCoordCutoff h m s3) x ∧
    (∀ v, fderiv ℝ (complexCoordCutoff h m s3) x v = deriv smoothStep (-m * logNormCoordinate h x - s3) * (-m * fderiv ℝ (logNormCoordinate h) x v)) ∧
    ∀ v, ⟪complexSecondDeriv (complexCoordCutoff h m s3) x v, v⟫ =
      deriv (deriv smoothStep) (-m * logNormCoordinate h x - s3) * (m ^ 2 * (‖h (realFourSpaceToComplexPair v)‖ ^ 2 / ‖h (realFourSpaceToComplexPair x)‖ ^ 2) / 2) := by
  obtain ⟨sl, ll, dl⟩ := isSmoothNear_and_complexSecondDeriv_eq_zero_logNormCoordinate h hx
  set u : RealFourSpace → ℝ := fun y => -m * logNormCoordinate h y - s3 with hu
  have s1 : IsSmoothNear (fun y => -m * logNormCoordinate h y) x := by
    filter_upwards [sl] with y hy; exact contDiffAt_const.mul hy
  have s2 : IsSmoothNear (fun _ : RealFourSpace => s3) x := Filter.Eventually.of_forall fun _ => contDiffAt_const
  have su : IsSmoothNear u x := by
    filter_upwards [s1, s2] with y h1 h2; exact h1.sub h2
  have ss : IsSmoothNear smoothStep (u x) := Filter.Eventually.of_forall fun _ => contDiff_smoothStep.contDiffAt
  have hb : complexCoordCutoff h m s3 = smoothStep ∘ u := rfl
  have fu : fderiv ℝ u x = -m • fderiv ℝ (logNormCoordinate h) x := by
    rw [hu, fderiv_sub_const, fderiv_const_mul (differentiableAt_of_isSmoothNear sl)]
  have lu : complexSecondDeriv u x = 0 := by
    rw [hu, ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub s1 s2).2, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_mul (-m) sl, ll]
    have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear s3 0 x
    simp only [ContinuousLinearMap.zero_apply, add_zero] at this
    rw [this]; simp
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · rw [hb]
    filter_upwards [su] with y hy; exact contDiff_smoothStep.contDiffAt.comp y hy
  · have hd : HasDerivAt smoothStep (deriv smoothStep (u x)) (u x) :=
      (contDiff_smoothStep.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hb, (hd.comp_hasFDerivAt x (differentiableAt_of_isSmoothNear su).hasFDerivAt).fderiv, fu]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  · rw [hb, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_comp su ss, lu, fu]
    simp only [smul_zero, zero_add, ContinuousLinearMap.smul_apply, real_inner_smul_left]
    rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply, ← dl v]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem weightedJetBound_complexCoordCutoff (h : ComplexTwoSpace →L[ℂ] ℂ) {x : RealFourSpace} (hx : h (realFourSpaceToComplexPair x) ≠ 0) {m s3 A K : ℝ} {N : RealFourSpace → ℝ}
    (hK : ∀ t, |deriv smoothStep t| ≤ K ∧ |deriv (deriv smoothStep) t| ≤ K) (hK0 : 0 ≤ K) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (ha : 0 < A + -m * logNormCoordinate h x) (hσ : 0 ≤ A + s3 + 1)
    (hNv : ∀ v, ‖h (realFourSpaceToComplexPair v)‖ ≤ ‖h (realFourSpaceToComplexPair x)‖ * (A + -m * logNormCoordinate h x) * N v) (hN0 : ∀ v, 0 ≤ N v) :
    WeightedJetBound (complexCoordCutoff h m s3) x N 1 (2 * K * (A + s3 + 1)) (2 * K * (A + s3 + 1) ^ 2) ∧
      (-m * logNormCoordinate h x < s3 → WeightedJetBound (complexCoordCutoff h m s3) x N 0 0 0) := by
  obtain ⟨sb, fb, lb⟩ := fderiv_and_complexSecondDeriv_complexCoordCutoff h hx m s3
  obtain ⟨-, -, dl⟩ := isSmoothNear_and_complexSecondDeriv_eq_zero_logNormCoordinate h hx
  set l := -m * logNormCoordinate h x with hl
  have hdd : 0 < ‖h (realFourSpaceToComplexPair x)‖ := norm_pos_iff.mpr hx
  obtain ⟨w1, w2⟩ := derivs_smoothStep_weighted_bound (s3 := s3) hK hK0 ha.le hσ
  have hr : ∀ v, ‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖ ≤ (A + l) * N v := by
    intro v; rw [div_le_iff₀ hdd]; calc _ ≤ _ := hNv v
      _ = _ := by ring
  have hr0 : ∀ v, 0 ≤ ‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖ := fun v => by positivity
  constructor
  · refine ⟨sb, ?_, fun v => ?_, fun v => ?_⟩
    · rw [complexCoordCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    · rw [fb v, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ m)]
      have h1 : |fderiv ℝ (logNormCoordinate h) x v| ≤ ‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖ := by
        apply abs_le_of_sq_le_sq _ (hr0 v)
        rw [div_pow, ← dl v]; nlinarith [sq_nonneg (fderiv ℝ (logNormCoordinate h) x (complexStructure v))]
      have h2 := le_trans h1 (hr v)
      have h3 : 0 ≤ |deriv smoothStep (l - s3)| := abs_nonneg _
      calc |deriv smoothStep (l - s3)| * (m * |fderiv ℝ (logNormCoordinate h) x v|)
          ≤ |deriv smoothStep (l - s3)| * (2 * ((A + l) * N v)) := by gcongr
        _ = 2 * (|deriv smoothStep (l - s3)| * (A + l)) * N v := by ring
        _ ≤ 2 * (K * (A + s3 + 1)) * N v := by have := hN0 v; gcongr
        _ = _ := by ring
    · rw [lb v, abs_mul]
      have h3 : 0 ≤ |deriv (deriv smoothStep) (l - s3)| := abs_nonneg _
      have h4 : (‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖) ^ 2 ≤ ((A + l) * N v) ^ 2 := pow_le_pow_left₀ (hr0 v) (hr v) 2
      have h5 : m ^ 2 ≤ 4 := by nlinarith
      rw [← div_pow, abs_of_nonneg (a := m ^ 2 * (‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖) ^ 2 / 2) (by positivity)]
      calc |deriv (deriv smoothStep) (l - s3)| * (m ^ 2 * (‖h (realFourSpaceToComplexPair v)‖ / ‖h (realFourSpaceToComplexPair x)‖) ^ 2 / 2)
          ≤ |deriv (deriv smoothStep) (l - s3)| * (4 * ((A + l) * N v) ^ 2 / 2) := by gcongr
        _ = 2 * (|deriv (deriv smoothStep) (l - s3)| * (A + l) ^ 2) * N v ^ 2 := by ring
        _ ≤ 2 * (K * (A + s3 + 1) ^ 2) * N v ^ 2 := by gcongr
        _ = _ := by ring
  · intro hlt
    obtain ⟨z0, z1, z2⟩ := smoothStep_and_derivs_eq_zero_of_neg (t := l - s3) (by linarith)
    refine ⟨sb, ?_, fun v => ?_, fun v => ?_⟩
    · rw [complexCoordCutoff, z0]; simp
    · rw [fb v, z1]; simp
    · rw [lb v, z2]; simp
end

theorem le_exp_neg_half_of_eq_neg_mul_log {t m l : ℝ} (ht : 0 < t) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hl : l = -m * Real.log t) (hl0 : 0 ≤ l) :
    t ≤ Real.exp (-l / 2) ∧ t ≤ 1 := by
  have h1 : Real.log t = -l / m := by rw [hl]; field_simp
  have h2 : t = Real.exp (-l / m) := by rw [← h1, Real.exp_log ht]
  have h3 : -l / m ≤ -l / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  constructor
  · rw [h2]; exact Real.exp_le_exp.mpr h3
  · rw [h2]; apply Real.exp_le_one_iff.mpr; linarith

theorem add_mul_exp_neg_half_le {A l : ℝ} (hA : 0 ≤ A) (hl : 0 ≤ l) : (A + l) * Real.exp (-l / 2) ≤ A + 2 := by
  have h1 : Real.exp (-l / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : l / 2 + 1 ≤ Real.exp (l / 2) := Real.add_one_le_exp _
  have h3 : Real.exp (-l / 2) * Real.exp (l / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have h4 : 0 < Real.exp (-l / 2) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

theorem exp_neg_half_mul_sq_le_div {c l : ℝ} (hc : 0 ≤ c) (hl : c ≤ l) (hl0 : 0 < l) :
    Real.exp (-l / 2) * (c + l) ^ 2 ≤ 192 / l := by
  have h1 : (l / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (l / 2) :=
    Real.pow_div_factorial_le_exp (x := l / 2) (by linarith) 3
  have h3 : Real.exp (-l / 2) * Real.exp (l / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have h4 : 0 < Real.exp (-l / 2) := Real.exp_pos _
  have h5 : (c + l) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
  have h6 : Real.exp (-l / 2) * (l ^ 3 / 48) ≤ 1 := by
    rw [← h3]; apply mul_le_mul_of_nonneg_left _ h4.le
    calc l ^ 3 / 48 = (l / 2) ^ 3 / (Nat.factorial 3 : ℝ) := by simp [Nat.factorial]; ring
      _ ≤ _ := h1
  rw [le_div_iff₀ hl0]
  calc Real.exp (-l / 2) * (c + l) ^ 2 * l ≤ Real.exp (-l / 2) * (4 * l ^ 2) * l := by gcongr
    _ = 192 * (Real.exp (-l / 2) * (l ^ 3 / 48)) := by ring
    _ ≤ 192 * 1 := by gcongr
    _ = 192 := by ring

end MonopoleEquations.CornerOverlapCorrection
