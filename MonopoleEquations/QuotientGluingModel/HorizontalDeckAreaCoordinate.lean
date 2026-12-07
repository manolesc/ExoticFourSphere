import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import FourManifoldQuotient.EtaleQuotientGluing.LocalCoordAtOneNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

variable {g : GluingData}

lemma areaCoord_strictMono (g : GluingData) : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

lemma continuous_areaCoord (g : GluingData) : Continuous g.areaCoord := g.contDiff_areaCoord.continuous

lemma areaCoord_zero (g : GluingData) : g.areaCoord 0 = 0 := by
  have := g.areaCoord_neg 0; rw [neg_zero] at this; linarith

lemma areaCoord_depth_div_two (g : GluingData) : g.areaCoord (g.depth / 2) = 1 / 2 := by
  have h := g.areaCoord_add_depth (-(g.depth / 2))
  rw [g.areaCoord_neg, show -(g.depth / 2) + g.depth = g.depth / 2 by ring] at h
  linarith

lemma areaCoord_nat_mul_depth (g : GluingData) (n : ℕ) : g.areaCoord (n * g.depth) = n := by
  induction n with
  | zero => simp [areaCoord_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, g.areaCoord_add_depth, ih]

lemma areaCoord_surjective (g : GluingData) : Function.Surjective g.areaCoord := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_ge |y|
  have h1 : g.areaCoord (-(n * g.depth)) = -n := by rw [g.areaCoord_neg, areaCoord_nat_mul_depth]
  have h2 := areaCoord_nat_mul_depth g n
  have hy : y ∈ Icc (g.areaCoord (-(n * g.depth))) (g.areaCoord (n * g.depth)) := by
    rw [h1, h2]; constructor <;> linarith [le_abs_self y, neg_abs_le y]
  exact intermediate_value_univ _ _ (continuous_areaCoord g) hy

def areaCoordInv (g : GluingData) : ℝ → ℝ := Function.invFun g.areaCoord

lemma areaCoord_areaCoordInv (g : GluingData) (y : ℝ) : g.areaCoord (areaCoordInv g y) = y := Function.invFun_eq (areaCoord_surjective g y)

lemma areaCoordInv_areaCoord (g : GluingData) (x : ℝ) : areaCoordInv g (g.areaCoord x) = x :=
  Function.leftInverse_invFun (areaCoord_strictMono g).injective x

lemma continuous_areaCoordInv (g : GluingData) : Continuous (areaCoordInv g) := by
  have e : areaCoordInv g = ⇑(StrictMono.orderIsoOfSurjective g.areaCoord (areaCoord_strictMono g) (areaCoord_surjective g)).symm := by
    funext y; apply (areaCoord_strictMono g).injective
    rw [areaCoord_areaCoordInv]
    exact ((StrictMono.orderIsoOfSurjective g.areaCoord (areaCoord_strictMono g) (areaCoord_surjective g)).apply_symm_apply y).symm
  rw [e]; exact OrderIso.continuous _

lemma areaCoord_lt_areaCoord_iff (g : GluingData) {a b : ℝ} : g.areaCoord a < g.areaCoord b ↔ a < b := (areaCoord_strictMono g).lt_iff_lt
lemma areaCoord_le_areaCoord_iff (g : GluingData) {a b : ℝ} : g.areaCoord a ≤ g.areaCoord b ↔ a ≤ b := (areaCoord_strictMono g).le_iff_le

lemma areaCoord_pos_iff (g : GluingData) {a : ℝ} : 0 < g.areaCoord a ↔ 0 < a := by
  have := areaCoord_lt_areaCoord_iff g (a := 0) (b := a); rwa [areaCoord_zero] at this

lemma one_lt_of_one_div_eight_lt_areaCoord {a : ℝ} (h : 1 / 8 < g.areaCoord a) : 1 < a := by
  by_contra hc; push Not at hc
  have ha : 0 < a := (areaCoord_pos_iff g).mp (by linarith)
  have := g.abs_areaCoord_le_of_abs_le_one a (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at this; linarith

lemma angularTwist_zero : g.twists.angularTwist 0 = 0 := g.twists.angularTwist_eq_zero 0 (by linarith [Real.pi_gt_three]) (by norm_num)

lemma lt_fourteen_div_five_of_angularTwist_lt_one {θ : ℝ} (h : g.twists.angularTwist θ < 1) : θ < 14 / 5 := by
  by_contra hc; push Not at hc
  have h1 := g.twists.monotone_angularTwist hc
  have h2 : g.twists.angularTwist (14 / 5) = 1 := by
    have := g.twists.angularTwist_add_two_pi (14 / 5 - 2 * π)
    rw [show 14 / 5 - 2 * π + 2 * π = (14 / 5 : ℝ) by ring,
      g.twists.angularTwist_eq_zero _ le_rfl (by linarith [Real.pi_gt_three])] at this
    linarith
  linarith

lemma two_sub_two_mul_pi_lt_of_neg_one_lt_angularTwist {θ : ℝ} (h : -1 < g.twists.angularTwist θ) : 2 - 2 * π < θ := by
  by_contra hc; push Not at hc
  have h1 := g.twists.monotone_angularTwist hc
  have h2 : g.twists.angularTwist (2 - 2 * π) = -1 := by
    have := g.twists.angularTwist_add_two_pi (2 - 2 * π)
    rw [show 2 - 2 * π + 2 * π = (2 : ℝ) by ring,
      g.twists.angularTwist_eq_zero 2 (by linarith [Real.pi_gt_three]) le_rfl] at this
    linarith
  linarith

lemma cos_neg_of_angularTwist_mem_Ioo_of_ne_zero {θ : ℝ} (h1 : -1 < g.twists.angularTwist θ) (h2 : g.twists.angularTwist θ < 1)
    (h0 : g.twists.angularTwist θ ≠ 0) : Real.cos θ < 0 := by
  have a := two_sub_two_mul_pi_lt_of_neg_one_lt_angularTwist h1
  have b := lt_fourteen_div_five_of_angularTwist_lt_one h2
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  by_cases hθ : 2 < θ
  · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  · have hθ' : θ < 14 / 5 - 2 * π := by
      by_contra hc; push Not at hc hθ
      exact h0 (g.twists.angularTwist_eq_zero θ hc hθ)
    rw [← Real.cos_add_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

lemma eq_zero_and_eq_zero_of_exp_eq_one {x θ : ℝ} (h1 : -1 < g.twists.angularTwist θ) (h2 : g.twists.angularTwist θ < 1)
    (h : exp (x + θ * I) = 1) : x = 0 ∧ θ = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp at hre him
  have a := two_sub_two_mul_pi_lt_of_neg_one_lt_angularTwist h1
  have b := lt_fourteen_div_five_of_angularTwist_lt_one h2
  have hp := Real.pi_gt_three
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have hn2 : (-1 : ℝ) < n := by
    by_contra hc; push Not at hc; nlinarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hn1
    have : -1 < n := by exact_mod_cast hn2
    omega
  subst hn0
  simp at him
  exact ⟨hre, him⟩

end HorizontalDeckPairFamily
end MonopoleEquations
