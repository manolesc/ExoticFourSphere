import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretch
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma smoothTransition_one_sub (x : ℝ) : Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := Real.smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), div_self h.ne']

lemma hasDerivAt_smoothTransition (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma contDiff_arctanSinh : ContDiff ℝ ∞ TubeModelGeometry.arctanSinh := by
  unfold TubeModelGeometry.arctanSinh
  exact Real.contDiff_arctan.comp Real.contDiff_sinh

lemma hasDerivAt_arctanSinh (x : ℝ) : HasDerivAt TubeModelGeometry.arctanSinh (1 / (1 + Real.sinh x ^ 2) * Real.cosh x) x :=
  (Real.hasDerivAt_sinh x).arctan

lemma one_div_one_add_sinh_sq_mul_cosh_pos (x : ℝ) : 0 < 1 / (1 + Real.sinh x ^ 2) * Real.cosh x := by
  have := Real.cosh_pos x
  positivity

lemma arctanSinh_neg (x : ℝ) : TubeModelGeometry.arctanSinh (-x) = -TubeModelGeometry.arctanSinh x := by
  simp [TubeModelGeometry.arctanSinh, Real.sinh_neg, Real.arctan_neg]

lemma monotone_arctanSinh : Monotone TubeModelGeometry.arctanSinh := fun _ _ h =>
  Real.arctan_strictMono.monotone (Real.sinh_strictMono.monotone h)

lemma arctanSinh_lt_pi_div_two (x : ℝ) : TubeModelGeometry.arctanSinh x < π / 2 := Real.arctan_lt_pi_div_two _

lemma arctanSinh_pos {x : ℝ} (hx : 0 < x) : 0 < TubeModelGeometry.arctanSinh x := Real.arctan_pos.2 (Real.sinh_pos_iff.2 hx)

def scaledArctanSinh (s₀ A u : ℝ) : ℝ := A / π * TubeModelGeometry.arctanSinh (48 * u / s₀)
def arctanSinhLinearBlend (s₀ A B u : ℝ) : ℝ := (1 - Real.smoothTransition (4 * u / s₀ - 1)) * scaledArctanSinh s₀ A u +
  Real.smoothTransition (4 * u / s₀ - 1) * (u + B / 2)

variable {s₀ : ℝ}

lemma collarStretch_eq_scaledArctanSinh_of_abs_le (hs : 0 < s₀) (A B : ℝ) {u : ℝ} (hu : |u| ≤ s₀ / 4) : collarStretch s₀ A B u = scaledArctanSinh s₀ A u := by
  have h : 4 * |u| / s₀ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hs]; linarith
  simp [collarStretch, scaledArctanSinh, Real.smoothTransition.zero_of_nonpos h]

lemma collarStretch_eq_arctanSinhLinearBlend_of_pos (A B : ℝ) {u : ℝ} (hu : 0 < u) : collarStretch s₀ A B u = arctanSinhLinearBlend s₀ A B u := by
  simp [collarStretch, arctanSinhLinearBlend, scaledArctanSinh, abs_of_pos hu, sign_pos hu]

lemma collarStretch_neg (A B u : ℝ) : collarStretch s₀ A B (-u) = -collarStretch s₀ A B u := by
  unfold collarStretch
  rw [abs_neg, Left.sign_neg, show 48 * -u / s₀ = -(48 * u / s₀) by ring, arctanSinh_neg]
  push_cast; ring

lemma collarStretch_eq_neg_arctanSinhLinearBlend_of_neg (A B : ℝ) {u : ℝ} (hu : u < 0) : collarStretch s₀ A B u = -arctanSinhLinearBlend s₀ A B (-u) := by
  rw [← collarStretch_eq_arctanSinhLinearBlend_of_pos A B (neg_pos.2 hu), collarStretch_neg, neg_neg]

lemma collarStretch_eq_add_of_le (hs : 0 < s₀) (A B : ℝ) {u : ℝ} (hu : s₀ / 2 ≤ u) : collarStretch s₀ A B u = u + B / 2 := by
  have h : 1 ≤ 4 * u / s₀ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hs]; linarith
  rw [collarStretch_eq_arctanSinhLinearBlend_of_pos A B (by linarith)]
  simp [arctanSinhLinearBlend, Real.smoothTransition.one_of_one_le h]

lemma collarStretch_eq_sub_of_le_neg (hs : 0 < s₀) (A B : ℝ) {u : ℝ} (hu : u ≤ -(s₀ / 2)) : collarStretch s₀ A B u = u - B / 2 := by
  have := collarStretch_eq_add_of_le hs A B (u := -u) (by linarith)
  rw [collarStretch_neg] at this; linarith

end MonopoleEquations.CollarStretch
