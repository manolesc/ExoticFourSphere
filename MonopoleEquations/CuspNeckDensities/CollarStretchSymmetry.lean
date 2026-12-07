import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DeformedCoordinateInjectivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma arctanSinh_neg (x : ℝ) : TubeModelGeometry.arctanSinh (-x) = -TubeModelGeometry.arctanSinh x := by
  simp [TubeModelGeometry.arctanSinh, Real.sinh_neg, Real.arctan_neg]

lemma collarStretch_neg (s₀ A B u : ℝ) : collarStretch s₀ A B (-u) = -collarStretch s₀ A B u := by
  unfold collarStretch
  rw [abs_neg, Left.sign_neg, show 48 * -u / s₀ = -(48 * u / s₀) by ring, arctanSinh_neg]
  push_cast; ring

lemma collarStretch_eq_add_of_half_le {s₀ : ℝ} (hs : 0 < s₀) (A B : ℝ) {u : ℝ} (hu : s₀ / 2 ≤ u) : collarStretch s₀ A B u = u + B / 2 := by
  have h : 1 ≤ 4 * |u| / s₀ - 1 := by
    rw [abs_of_pos (by linarith), le_sub_iff_add_le, le_div_iff₀ hs]; linarith
  simp [collarStretch, Real.smoothTransition.one_of_one_le h, sign_pos (show 0 < u by linarith)]

lemma collarStretch_eq_sub_of_le_neg_half {s₀ : ℝ} (hs : 0 < s₀) (A B : ℝ) {u : ℝ} (hu : u ≤ -(s₀ / 2)) : collarStretch s₀ A B u = u - B / 2 := by
  have := collarStretch_eq_add_of_half_le hs A B (u := -u) (by linarith)
  rw [collarStretch_neg] at this; linarith

lemma round_intCast_mul_add_div_eq {P : ℝ} (hP : 0 < P) (n : ℤ) {r : ℝ} (h1 : -(P / 2) ≤ r) (h2 : r < P / 2) :
    round ((n * P + r) / P) = n := by
  rw [round_eq, Int.floor_eq_iff]
  have e : (n * P + r) / P = n + r / P := by field_simp
  rw [e]
  have a1 : -(1 / 2) ≤ r / P := by rw [le_div_iff₀ hP]; linarith
  have a2 : r / P < 1 / 2 := by rw [div_lt_iff₀ hP]; linarith
  constructor <;> linarith

lemma round_collarStretch_centeredRemainder_eq {s₀ P A B : ℝ} (hs : 0 < s₀) (hsP : s₀ ≤ P) (hP : 0 < P) (u : ℝ) (n : ℤ)
    (hn : |u - n * P| ≤ P / 2) :
    round (u / P) * (P + B) + collarStretch s₀ A B (centeredRemainder P u) = n * (P + B) + collarStretch s₀ A B (u - n * P) := by
  set m := round (u / P) with hm
  have hmP : |u - m * P| ≤ P / 2 := by
    have := abs_sub_round (u / P)
    rw [← hm] at this
    have e : u - m * P = P * (u / P - m) := by field_simp
    rw [e, abs_mul, abs_of_pos hP]
    nlinarith
  have hred : centeredRemainder P u = u - m * P := by simp [centeredRemainder, ← hm]; ring
  rw [hred]
  rw [abs_le] at hn hmP
  have d1 : ((m : ℝ) - n) * P ≤ P := by nlinarith
  have d2 : -P ≤ ((m : ℝ) - n) * P := by nlinarith
  have e1 : ((m : ℝ) - n) ≤ 1 := by
    by_contra hc; push Not at hc; nlinarith
  have e2 : -1 ≤ ((m : ℝ) - n) := by
    by_contra hc; push Not at hc; nlinarith
  have e1' : m - n ≤ 1 := by exact_mod_cast e1
  have e2' : -1 ≤ m - n := by exact_mod_cast e2
  obtain h | h | h : m = n ∨ m = n + 1 ∨ m = n - 1 := by omega
  · rw [h]
  · rw [h] at hmP ⊢
    push_cast at hmP ⊢
    have hu : u - n * P = P / 2 := by linarith [hmP.1, hn.2]
    rw [hu, show u - (n + 1) * P = -(P / 2) by linarith, collarStretch_eq_add_of_half_le hs A B (u := P / 2) (by linarith),
      collarStretch_eq_sub_of_le_neg_half hs A B (u := -(P / 2)) (by linarith)]
    ring
  · rw [h] at hmP ⊢
    push_cast at hmP ⊢
    have hu : u - n * P = -(P / 2) := by linarith [hmP.2, hn.1]
    rw [hu, show u - (n - 1) * P = P / 2 by linarith, collarStretch_eq_add_of_half_le hs A B (u := P / 2) (by linarith),
      collarStretch_eq_sub_of_le_neg_half hs A B (u := -(P / 2)) (by linarith)]
    ring

lemma periodicCollarStretch_eq {s₀ P s b B : ℝ} (hs : 0 < s₀) (hsP : s₀ ≤ P) (hP : 0 < P) (u : ℝ) (n : ℤ)
    (hn : |u - n * P| ≤ P / 2) :
    periodicCollarStretch s₀ P s b B u = (1 - b) * u + b * (n * (P + B) + collarStretch s₀ (P + B + 2 * s) B (u - n * P)) := by
  unfold periodicCollarStretch
  rw [round_collarStretch_centeredRemainder_eq hs hsP hP u n hn]

lemma periodicCollarStretch_neg {s₀ P s b B : ℝ} (hs : 0 < s₀) (hsP : s₀ ≤ P) (hP : 0 < P) (u : ℝ) :
    periodicCollarStretch s₀ P s b B (-u) = -periodicCollarStretch s₀ P s b B u := by
  set m := round (u / P) with hm
  have hmP : |u - m * P| ≤ P / 2 := by
    have := abs_sub_round (u / P)
    rw [← hm] at this
    have e : u - m * P = P * (u / P - m) := by field_simp
    rw [e, abs_mul, abs_of_pos hP]
    nlinarith
  have h2 : |-u - ((-m : ℤ) : ℝ) * P| ≤ P / 2 := by
    rw [show -u - ((-m : ℤ) : ℝ) * P = -(u - m * P) by push_cast; ring, abs_neg]; exact hmP
  rw [periodicCollarStretch_eq hs hsP hP (-u) (-m) h2, periodicCollarStretch_eq hs hsP hP u m hmP,
    show -u - ((-m : ℤ) : ℝ) * P = -(u - m * P) by push_cast; ring, collarStretch_neg]
  push_cast; ring

lemma periodicCollarStretch_mul_add_of_half_le {s₀ P s b B : ℝ} (hs : 0 < s₀) (hsP : s₀ ≤ P) (hP : 0 < P) (n : ℤ) {r : ℝ}
    (h1 : s₀ / 2 ≤ r) (h2 : r ≤ P / 2) :
    periodicCollarStretch s₀ P s b B (n * P + r) = n * P + r + b * (n * B + B / 2) := by
  rw [periodicCollarStretch_eq hs hsP hP _ n (by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith),
    add_sub_cancel_left, collarStretch_eq_add_of_half_le hs _ _ h1]
  ring

lemma periodicCollarStretch_mul_add_of_le_neg_half {s₀ P s b B : ℝ} (hs : 0 < s₀) (hsP : s₀ ≤ P) (hP : 0 < P) (n : ℤ) {r : ℝ}
    (h1 : -(P / 2) ≤ r) (h2 : r ≤ -(s₀ / 2)) :
    periodicCollarStretch s₀ P s b B (n * P + r) = n * P + r + b * (n * B - B / 2) := by
  rw [periodicCollarStretch_eq hs hsP hP _ n (by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith),
    add_sub_cancel_left, collarStretch_eq_sub_of_le_neg_half hs _ _ h2]
  ring

lemma periodicCollarStretch_zero (s₀ P s B u : ℝ) : periodicCollarStretch s₀ P s 0 B u = u := by simp [periodicCollarStretch]

lemma quasiPeriodicStep_eq_one {s₀ P : ℝ} (hs : 0 < s₀) (hP : 0 < P) {u : ℝ} (h1 : s₀ / 2 ≤ u) (h2 : u < P / 2) :
    quasiPeriodicStep s₀ P u = 1 := by
  have hr : round (u / P) = 0 := by
    have := round_intCast_mul_add_div_eq hP 0 (r := u) (by linarith) h2
    simpa using this
  have hred : centeredRemainder P u = u := by simp [centeredRemainder, hr]
  have h : 1 ≤ (48 * u / s₀ + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have : 24 ≤ 48 * u / s₀ := by rw [le_div_iff₀ hs]; linarith
    linarith
  simp [quasiPeriodicStep, hr, hred, Real.smoothTransition.one_of_one_le h]

lemma quasiPeriodicStep_eq_zero {s₀ P : ℝ} (hs : 0 < s₀) (hP : 0 < P) {u : ℝ} (h1 : -(P / 2) ≤ u) (h2 : u ≤ -(s₀ / 2)) :
    quasiPeriodicStep s₀ P u = 0 := by
  have hr : round (u / P) = 0 := by
    have := round_intCast_mul_add_div_eq hP 0 (r := u) h1 (by linarith)
    simpa using this
  have hred : centeredRemainder P u = u := by simp [centeredRemainder, hr]
  have h : (48 * u / s₀ + 1) / 2 ≤ 0 := by
    have : 48 * u / s₀ ≤ -24 := by rw [div_le_iff₀ hs]; linarith
    linarith
  simp [quasiPeriodicStep, hr, hred, Real.smoothTransition.zero_of_nonpos h]

lemma angularTwist_add_int_mul_two_pi (t : TwistFunctions) (θ : ℝ) (k : ℤ) : t.angularTwist (θ + 2 * π * k) = t.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + 2 * π * (n + 1) = θ + 2 * π * n + 2 * π by ring, t.angularTwist_add_two_pi, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have := t.angularTwist_add_two_pi (θ + 2 * π * (-(n : ℝ) - 1))
    rw [show θ + 2 * π * (-(n : ℝ) - 1) + 2 * π = θ + 2 * π * -(n : ℝ) by ring, ih] at this
    linarith

lemma angularTwist_eq_zero_of_abs_le (t : TwistFunctions) {θ : ℝ} (h : |θ| ≤ 2) : t.angularTwist θ = 0 := by
  rw [abs_le] at h
  exact t.angularTwist_eq_zero θ (by linarith [Real.pi_gt_three]) h.2

lemma angularTwist_add_int_mul_two_pi_of_abs_le (t : TwistFunctions) {θ : ℝ} (h : |θ| ≤ 2) (k : ℤ) : t.angularTwist (θ + 2 * π * k) = k := by
  rw [angularTwist_add_int_mul_two_pi, angularTwist_eq_zero_of_abs_le t h, zero_add]

lemma twistCoordinate_neg_conj (η : ℂ) : twistCoordinate (-conj η) = (conj (twistCoordinate η))⁻¹ := by
  unfold twistCoordinate
  rw [map_div₀, inv_div]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
  rw [← neg_div_neg_eq]; congr 1 <;> ring

lemma logNorm_inv_conj (w : ℂ) : logNorm (conj w)⁻¹ = -logNorm w := by
  simp [logNorm, norm_inv, Real.log_inv]

lemma triangularEndDepthSum_inv_conj (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg (conj w)⁻¹ = c.triangularEndDepthSum .horizontalNeg w := by
  simp only [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical, logNorm_inv_conj]
  simp
  ring_nf

end MonopoleEquations.DeformedCoordinateInjectivity
