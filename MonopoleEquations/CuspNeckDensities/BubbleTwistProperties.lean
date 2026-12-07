import MonopoleEquations.CuspNeckDensities.BubbleTwistSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace BubbleTwistSmoothness
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem isSmoothDiffeomorphFamily_bubbleTwist (t : TwistFunctions) : IsSmoothDiffeomorphFamily univ (bubbleTwist t.radialTwist) (fun a => bubbleTwist t.radialTwist (-a)) where
  contDiffOn_map := (contDiff_bubbleTwist t).contDiffOn
  contDiffOn_inv := by
    have : ContDiff ℝ ∞ (fun q : ℝ × ℂ => ((-q.1, q.2) : ℝ × ℂ)) := by fun_prop
    exact ((contDiff_bubbleTwist t).comp this).contDiffOn
  left_inv := fun a _ x => bubbleTwist_neg_bubbleTwist t a x
  right_inv := fun a _ x => by have := bubbleTwist_neg_bubbleTwist t (-a) x; rwa [neg_neg] at this

theorem contDiff_ofReal_realExp : ContDiff ℝ ∞ (fun x : ℝ => (Real.exp x : ℂ)) :=
  ofRealCLM.contDiff.comp Real.contDiff_exp

theorem ofReal_exp_mul_ofReal_exp_neg (l : ℝ) : (Real.exp (2 * l) : ℂ) * (Real.exp (-(2 * l)) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]

theorem ofReal_exp_neg_mul_ofReal_exp (l : ℝ) : (Real.exp (-(2 * l)) : ℂ) * (Real.exp (2 * l) : ℂ) = 1 := by
  rw [mul_comm, ofReal_exp_mul_ofReal_exp_neg]

theorem scaledBubbleTwist_neg_apply_scaledBubbleTwist (t : TwistFunctions) (l a : ℝ) (ζ : ℂ) : scaledBubbleTwist t.radialTwist l (-a) (scaledBubbleTwist t.radialTwist l a ζ) = ζ := by
  unfold scaledBubbleTwist
  rw [← mul_assoc, ofReal_exp_mul_ofReal_exp_neg, one_mul, bubbleTwist_neg_bubbleTwist, ← mul_assoc, ofReal_exp_neg_mul_ofReal_exp, one_mul]

theorem isSmoothDiffeomorphFamily_scaledBubbleTwist (t : TwistFunctions) :
    IsSmoothDiffeomorphFamily univ (fun p : ℝ × ℝ => scaledBubbleTwist t.radialTwist p.1 p.2) (fun p => scaledBubbleTwist t.radialTwist p.1 (-p.2)) where
  contDiffOn_map := by
    have h0 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (Real.exp (2 * q.1.1) : ℂ)) :=
      contDiff_ofReal_realExp.comp (by fun_prop)
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => ((q.1.2, (Real.exp (2 * q.1.1) : ℂ) * q.2) : ℝ × ℂ)) :=
      ContDiff.prodMk (f := fun q : (ℝ × ℝ) × ℂ => q.1.2) (by fun_prop) (h0.mul contDiff_snd)
    have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (Real.exp (-(2 * q.1.1)) : ℂ)) :=
      contDiff_ofReal_realExp.comp (by fun_prop)
    exact (h2.mul ((contDiff_bubbleTwist t).comp h1)).contDiffOn
  contDiffOn_inv := by
    have h0 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (Real.exp (2 * q.1.1) : ℂ)) :=
      contDiff_ofReal_realExp.comp (by fun_prop)
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => ((-q.1.2, (Real.exp (2 * q.1.1) : ℂ) * q.2) : ℝ × ℂ)) :=
      ContDiff.prodMk (f := fun q : (ℝ × ℝ) × ℂ => -q.1.2) (by fun_prop) (h0.mul contDiff_snd)
    have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (Real.exp (-(2 * q.1.1)) : ℂ)) :=
      contDiff_ofReal_realExp.comp (by fun_prop)
    exact (h2.mul ((contDiff_bubbleTwist t).comp h1)).contDiffOn
  left_inv := fun p _ ζ => scaledBubbleTwist_neg_apply_scaledBubbleTwist t p.1 p.2 ζ
  right_inv := fun p _ ζ => by have := scaledBubbleTwist_neg_apply_scaledBubbleTwist t p.1 (-p.2) ζ; rwa [neg_neg] at this

end BubbleTwistSmoothness

namespace SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleTwistSmoothness

theorem bubbleTwistProperties : BubbleTwistProperties := fun t => ⟨isSmoothDiffeomorphFamily_bubbleTwist t, isSmoothDiffeomorphFamily_scaledBubbleTwist t, fun a η =>
  ⟨bubbleTwist_zero t η, bubbleTwist_eq_self_of_abs_logNorm_le_one t a η, bubbleTwist_eq_self_of_three_le_norm t a η, norm_bubbleTwist_lt_three t a η, two_mul_bubbleTwist_add_one_eq_zero_iff t a η, two_mul_bubbleTwist_sub_one_eq_zero_iff t a η, twistCoordinate_bubbleTwist t a η⟩⟩

instance instFactBubbleTwistProperties : Fact BubbleTwistProperties := ⟨bubbleTwistProperties⟩

end SurfaceDegenerationHypotheses
end MonopoleEquations
