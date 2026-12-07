import MonopoleEquations.CollarDepthCharts.BoundedGeometryChartProperties
open scoped ContDiff Topology Real
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.SmoothRampCap
open MonopoleEquations.BubbleGluing

theorem smoothStep_one_sub (x : ℝ) : smoothStep (1 - x) = 1 - smoothStep x := by
  simp only [smoothStep, Real.smoothTransition, sub_sub_cancel]
  have h := Real.smoothTransition.pos_denom x
  have h' : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by rw [add_comm]; exact h.ne'
  field_simp
  ring

theorem intervalIntegrable_smoothStep (a b : ℝ) : IntervalIntegrable smoothStep volume a b :=
  Real.smoothTransition.continuous.intervalIntegrable a b

theorem ramp_one : ramp 1 = 1 / 2 := by
  have h1 : ∫ u in (0 : ℝ)..1, smoothStep (1 - u) = ∫ u in (0 : ℝ)..1, smoothStep u := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => smoothStep u) 1]; simp
  have h2 : ∫ u in (0 : ℝ)..1, smoothStep (1 - u) = 1 - ∫ u in (0 : ℝ)..1, smoothStep u := by
    simp_rw [smoothStep_one_sub]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_smoothStep 0 1)]; simp
  unfold ramp; linarith

theorem ramp_sub_ramp_eq_integral (s t : ℝ) : ramp t - ramp s = ∫ u in s..t, smoothStep u := by
  unfold ramp; rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_smoothStep _ _) (intervalIntegrable_smoothStep _ _)]

theorem ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  unfold ramp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => ?_)]
  · simp
  · rw [uIcc_of_ge ht] at hu; exact Real.smoothTransition.zero_of_nonpos hu.2

theorem ramp_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp t = t - 1 / 2 := by
  have h := ramp_sub_ramp_eq_integral 1 t
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu => ?_)] at h
  · simp at h; rw [ramp_one] at h; linarith
  · rw [uIcc_of_le ht] at hu; exact Real.smoothTransition.one_of_one_le hu.1

theorem hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (smoothStep t) t :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem deriv_ramp : deriv ramp = smoothStep := funext fun t => (hasDerivAt_ramp t).deriv

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv, deriv_ramp]
  exact ⟨fun t => (hasDerivAt_ramp t).differentiableAt, Real.smoothTransition.contDiff⟩

theorem ramp_sub_nonneg_and_le_sub {s t : ℝ} (h : s ≤ t) : 0 ≤ ramp t - ramp s ∧ ramp t - ramp s ≤ t - s := by
  rw [ramp_sub_ramp_eq_integral]
  refine ⟨intervalIntegral.integral_nonneg h fun u _ => Real.smoothTransition.nonneg u, ?_⟩
  have := intervalIntegral.integral_mono_on h (intervalIntegrable_smoothStep s t) (intervalIntegrable_const (c := (1 : ℝ)))
    fun u _ => Real.smoothTransition.le_one u
  simpa using this

theorem monotone_ramp : Monotone ramp := fun _ _ h => by linarith [(ramp_sub_nonneg_and_le_sub h).1]

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos h]
  · have := (ramp_sub_nonneg_and_le_sub h).1; rw [ramp_of_nonpos le_rfl] at this; linarith

theorem ramp_le_max (t : ℝ) : ramp t ≤ max t 0 := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos h]; exact le_max_right _ _
  · have := (ramp_sub_nonneg_and_le_sub h).2; rw [ramp_of_nonpos le_rfl] at this; linarith [le_max_left t 0]

theorem sub_half_le_ramp (t : ℝ) : t - 1 / 2 ≤ ramp t := by
  rcases le_total t 1 with h | h
  · have := (ramp_sub_nonneg_and_le_sub h).2; rw [ramp_one] at this; linarith
  · rw [ramp_of_one_le h]

theorem hasDerivAt_softCap (R q : ℝ) : HasDerivAt (softCap R) (1 - smoothStep (q - (R + 6))) q := by
  have h := (hasDerivAt_ramp (q - (R + 6))).comp q ((hasDerivAt_id q).sub_const (R + 6))
  have h2 : HasDerivAt (fun x => x - ramp (x - (R + 6))) (1 - smoothStep (q - (R + 6)) * 1) q :=
    (hasDerivAt_id' q).sub h
  rw [mul_one] at h2
  exact h2

theorem contDiff_softCap (R : ℝ) : ContDiff ℝ ∞ (softCap R) :=
  contDiff_id.sub (contDiff_ramp.comp (contDiff_id.sub contDiff_const))

theorem monotone_softCap (R : ℝ) : Monotone (softCap R) := fun q₁ q₂ h => by
  have := (ramp_sub_nonneg_and_le_sub (show q₁ - (R + 6) ≤ q₂ - (R + 6) by linarith)).2
  simp only [softCap]; linarith

theorem softCap_eq_self_of_le {R q : ℝ} (h : q ≤ R + 6) : softCap R q = q := by
  simp [softCap, ramp_of_nonpos (show q - (R + 6) ≤ 0 by linarith)]

theorem softCap_eq_of_add_seven_le {R q : ℝ} (h : R + 7 ≤ q) : softCap R q = R + 13 / 2 := by
  simp only [softCap, ramp_of_one_le (show 1 ≤ q - (R + 6) by linarith)]; ring

theorem softCap_le_self (R q : ℝ) : softCap R q ≤ q := by simp only [softCap]; linarith [ramp_nonneg (q - (R + 6))]

theorem softCap_le_add (R q : ℝ) : softCap R q ≤ R + 13 / 2 := by simp only [softCap]; linarith [sub_half_le_ramp (q - (R + 6))]

theorem softCap_nonneg {R q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) : 0 ≤ softCap R q := by
  have := ramp_le_max (q - (R + 6))
  simp only [softCap]
  rcases le_total (q - (R + 6)) 0 with h | h
  · rw [max_eq_right h] at this; linarith
  · rw [max_eq_left h] at this; linarith

theorem deriv_softCap_nonneg_and_le_one (R q : ℝ) : 0 ≤ deriv (softCap R) q ∧ deriv (softCap R) q ≤ 1 := by
  rw [(hasDerivAt_softCap R q).deriv]
  constructor <;> linarith [Real.smoothTransition.le_one (q - (R + 6)),
    Real.smoothTransition.nonneg (q - (R + 6))]

theorem softCap_properties : ∀ R, ContDiff ℝ ∞ (softCap R) ∧ Monotone (softCap R) ∧ ∀ q, (q ≤ R + 6 → softCap R q = q) ∧
    (R + 7 ≤ q → softCap R q = R + 13 / 2) ∧ softCap R q ≤ q ∧ softCap R q ≤ R + 13 / 2 ∧ (0 ≤ R → 0 ≤ q → 0 ≤ softCap R q) ∧
    0 ≤ deriv (softCap R) q ∧ deriv (softCap R) q ≤ 1 := fun R =>
  ⟨contDiff_softCap R, monotone_softCap R, fun q => ⟨softCap_eq_self_of_le, softCap_eq_of_add_seven_le, softCap_le_self R q, softCap_le_add R q,
    softCap_nonneg, (deriv_softCap_nonneg_and_le_one R q).1, (deriv_softCap_nonneg_and_le_one R q).2⟩⟩

theorem ramp_properties : ∀ t, (t ≤ 0 → ramp t = 0) ∧ (1 ≤ t → ramp t = t - 1 / 2) ∧ deriv ramp t = smoothStep t ∧ 0 ≤ ramp t ∧
    t - 1 / 2 ≤ ramp t ∧ ramp t ≤ max t 0 := fun t =>
  ⟨ramp_of_nonpos, ramp_of_one_le, (hasDerivAt_ramp t).deriv, ramp_nonneg t, sub_half_le_ramp t, ramp_le_max t⟩

end MonopoleEquations.SmoothRampCap
