import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open MeasureTheory Set Metric Filter intervalIntegral
open scoped Topology Interval

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_intervalIntegral_of_contDiff_one {Φ : E × ℝ → G} (hΦ : ContDiff ℝ 1 Φ)
    (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in a..b, Φ (x, t))
      (∫ t in a..b, (fderiv ℝ Φ (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  set Φ' : E × ℝ → E →L[ℝ] G := fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    with hΦ'
  have hΦc : Continuous Φ := hΦ.continuous
  have hΦ'c : Continuous Φ' := (hΦ.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ closedBall x₀ 1 ×ˢ uIcc a b, ‖Φ' p‖ ≤ C :=
    ((isCompact_closedBall x₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
      hΦ'c.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => Φ (x, t)) (F' := fun x t => Φ' (x, t)) (bound := fun _ => C)
    (ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hΦc.comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · exact (hΦc.comp (Continuous.prodMk_right x₀)).intervalIntegrable _ _
  · exact (hΦ'c.comp (Continuous.prodMk_right x₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => hC (x, t) ⟨?_, ?_⟩
    · exact ball_subset_closedBall hx
    · exact uIoc_subset_uIcc ht
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ x _ => ?_
    exact ((hΦ.differentiable one_ne_zero) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x t)

theorem contDiff_intervalIntegral {n : ℕ∞} {Φ : E × ℝ → G} (hΦ : ContDiff ℝ n Φ) (a b : ℝ) :
    ContDiff ℝ n (fun x => ∫ t in a..b, Φ (x, t)) := by
  induction n using ENat.nat_induction generalizing Φ with
  | zero =>
    rw [WithTop.coe_zero, contDiff_zero] at hΦ ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => Φ (x, t)) hΦ a b
  | succ n ih =>
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, WithTop.coe_add,
      WithTop.coe_natCast, WithTop.coe_one] at hΦ ⊢
    have h1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
    have A : ∀ x, HasFDerivAt (fun x => ∫ t in a..b, Φ (x, t))
        (∫ t in a..b, (fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      fun x => hasFDerivAt_intervalIntegral_of_contDiff_one h1 a b x
    rw [contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (A x).differentiableAt, by simp, fun y => ?_⟩
    have hcont : Continuous fun p : E × ℝ =>
        (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
      (hΦ.continuous_fderiv (by simp)).clm_comp continuous_const
    have B : (fun x => fderiv ℝ (fun x => ∫ t in a..b, Φ (x, t)) x y) =
        fun x => ∫ t in a..b, fderiv ℝ Φ (x, t) (y, 0) := by
      ext x
      rw [(A x).fderiv, ContinuousLinearMap.intervalIntegral_apply]
      · simp
      · exact (hcont.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
    rw [B]
    exact ih (Φ := fun p => fderiv ℝ Φ p (y, 0)) ((contDiff_succ_iff_fderiv_apply.mp hΦ).2.2 (y, 0))
  | top ih =>
    rw [contDiff_infty] at hΦ ⊢
    exact fun n => ih n (hΦ n)

theorem contDiff_intervalIntegral_of_contDiff_uncurry {n : ℕ∞} {Φ : E → ℝ → G}
    (hΦ : ContDiff ℝ n (Function.uncurry Φ)) (a b : ℝ) :
    ContDiff ℝ n (fun x => ∫ t in a..b, Φ x t) :=
  contDiff_intervalIntegral (Φ := Function.uncurry Φ) hΦ a b

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
