import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.RegularizedMaxConstruction

def symmetricTransition (x : ℝ) : ℝ := Real.smoothTransition ((x + 1) / 2)

lemma contDiff_symmetricTransition : ContDiff ℝ ∞ symmetricTransition :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.add contDiff_const).div_const 2)

lemma continuous_symmetricTransition : Continuous symmetricTransition := contDiff_symmetricTransition.continuous

lemma differentiable_symmetricTransition : Differentiable ℝ symmetricTransition := contDiff_symmetricTransition.differentiable (by simp)

lemma symmetricTransition_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : symmetricTransition x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma symmetricTransition_of_one_le {x : ℝ} (hx : 1 ≤ x) : symmetricTransition x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma symmetricTransition_nonneg (x : ℝ) : 0 ≤ symmetricTransition x := Real.smoothTransition.nonneg _

lemma symmetricTransition_le_one (x : ℝ) : symmetricTransition x ≤ 1 := Real.smoothTransition.le_one _

lemma monotone_symmetricTransition : Monotone symmetricTransition := fun a b h => Real.smoothTransition.monotone (by linarith)

lemma symmetricTransition_neg (x : ℝ) : symmetricTransition (-x) = 1 - symmetricTransition x := by
  have h1 : (-x + 1) / 2 = 1 - (x + 1) / 2 := by ring
  simp only [symmetricTransition, h1]
  set y := (x + 1) / 2
  have hd := Real.smoothTransition.pos_denom y
  have hd' : 0 < expNegInvGlue (1 - y) + expNegInvGlue y := by linarith
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  field_simp
  ring

def transitionIntegral (s : ℝ) : ℝ := ∫ x in (-1 : ℝ)..s, symmetricTransition x

lemma hasDerivAt_transitionIntegral (s : ℝ) : HasDerivAt transitionIntegral (symmetricTransition s) s :=
  (continuous_symmetricTransition.integral_hasStrictDerivAt (-1) s).hasDerivAt

lemma deriv_transitionIntegral : deriv transitionIntegral = symmetricTransition := funext fun s => (hasDerivAt_transitionIntegral s).deriv

lemma differentiable_transitionIntegral : Differentiable ℝ transitionIntegral := fun s => (hasDerivAt_transitionIntegral s).differentiableAt

lemma contDiff_transitionIntegral : ContDiff ℝ ∞ transitionIntegral :=
  contDiff_infty_iff_deriv.2 ⟨differentiable_transitionIntegral, by rw [deriv_transitionIntegral]; exact contDiff_symmetricTransition⟩

lemma transitionIntegral_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : transitionIntegral s = 0 := by
  have : ∫ x in (-1 : ℝ)..s, symmetricTransition x = ∫ _ in (-1 : ℝ)..s, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_ge hs] at hx; exact symmetricTransition_of_le_neg_one hx.2
  unfold transitionIntegral; rw [this]; simp

lemma hasDerivAt_transitionIntegral_sub_neg_sub_id (x : ℝ) : HasDerivAt (fun y => transitionIntegral y - transitionIntegral (-y) - y) 0 x := by
  have h := ((hasDerivAt_transitionIntegral x).sub ((hasDerivAt_transitionIntegral (-x)).comp x (hasDerivAt_neg x))).sub
    (hasDerivAt_id x)
  exact h.congr_deriv (by rw [symmetricTransition_neg]; ring)

lemma transitionIntegral_sub_neg_sub_eq (x y : ℝ) : transitionIntegral x - transitionIntegral (-x) - x = transitionIntegral y - transitionIntegral (-y) - y := by
  have hd : Differentiable ℝ (fun y => transitionIntegral y - transitionIntegral (-y) - y) :=
    fun x => (hasDerivAt_transitionIntegral_sub_neg_sub_id x).differentiableAt
  have h0 : ∀ x, deriv (fun y => transitionIntegral y - transitionIntegral (-y) - y) x = 0 := fun x => (hasDerivAt_transitionIntegral_sub_neg_sub_id x).deriv
  rcases le_total x y with h | h
  · exact le_antisymm (monotone_of_deriv_nonneg hd (fun x => (h0 x).ge) h)
      (antitone_of_deriv_nonpos hd (fun x => (h0 x).le) h)
  · exact le_antisymm (antitone_of_deriv_nonpos hd (fun x => (h0 x).le) h)
      (monotone_of_deriv_nonneg hd (fun x => (h0 x).ge) h)

lemma transitionIntegral_sub_transitionIntegral_neg (x : ℝ) : transitionIntegral x - transitionIntegral (-x) = x := by
  have h := transitionIntegral_sub_neg_sub_eq 1 (-1)
  have h2 := transitionIntegral_sub_neg_sub_eq x 1
  rw [neg_neg] at h
  linarith

lemma transitionIntegral_of_one_le {s : ℝ} (hs : 1 ≤ s) : transitionIntegral s = s := by
  have := transitionIntegral_sub_transitionIntegral_neg s
  rw [transitionIntegral_of_le_neg_one (by linarith : -s ≤ -1)] at this
  linarith

lemma transitionIntegral_one : transitionIntegral 1 = 1 := transitionIntegral_of_one_le le_rfl

lemma transitionIntegral_monotone : Monotone transitionIntegral :=
  monotone_of_deriv_nonneg differentiable_transitionIntegral fun x => by rw [deriv_transitionIntegral]; exact symmetricTransition_nonneg x

lemma antitone_transitionIntegral_sub_id : Antitone fun x => transitionIntegral x - x := by
  have h : ∀ x, HasDerivAt (fun x => transitionIntegral x - x) (symmetricTransition x - 1) x :=
    fun x => (hasDerivAt_transitionIntegral x).sub (hasDerivAt_id x)
  exact antitone_of_deriv_nonpos (fun x => (h x).differentiableAt)
    fun x => by rw [(h x).deriv]; linarith [symmetricTransition_le_one x]

lemma convexOn_transitionIntegral : ConvexOn ℝ univ transitionIntegral :=
  Monotone.convexOn_univ_of_deriv differentiable_transitionIntegral (by rw [deriv_transitionIntegral]; exact monotone_symmetricTransition)

lemma transitionIntegral_nonneg_and_self_le (x : ℝ) : 0 ≤ transitionIntegral x ∧ x ≤ transitionIntegral x := by
  constructor
  · rcases le_total x (-1) with h | h
    · rw [transitionIntegral_of_le_neg_one h]
    · have := transitionIntegral_monotone h; rwa [transitionIntegral_of_le_neg_one le_rfl] at this
  · rcases le_total x 1 with h | h
    · have := antitone_transitionIntegral_sub_id h; simp only [transitionIntegral_one, sub_self] at this; linarith
    · rw [transitionIntegral_of_one_le h]

lemma two_mul_transitionIntegral_le (x : ℝ) : 2 * transitionIntegral x ≤ |x| + x + 1 := by
  rcases le_total x (-1) with h | h
  · rw [transitionIntegral_of_le_neg_one h]; linarith [abs_nonneg x, neg_abs_le x]
  rcases le_total 1 x with h' | h'
  · rw [transitionIntegral_of_one_le h', abs_of_nonneg (by linarith)]; linarith
  have ha : 0 ≤ (1 - x) / 2 := by linarith
  have hb : 0 ≤ (1 + x) / 2 := by linarith
  have := convexOn_transitionIntegral.2 (mem_univ (-1)) (mem_univ 1) ha hb (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - x) / 2 * -1 + (1 + x) / 2 * 1 = x by ring, transitionIntegral_of_le_neg_one le_rfl, transitionIntegral_one] at this
  linarith [abs_nonneg x]

end MonopoleEquations.RegularizedMaxConstruction
