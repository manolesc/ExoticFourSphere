import MonopoleEquations.BubbleTreeModels.RootChartIntegralConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

set_option maxHeartbeats 1600000 in
theorem continuous_leftRightMulCLM_one : Continuous fun p : ℍ => leftRightMulCLM p 1 := by
  refine continuous_clm_apply.2 fun v => ?_
  refine (PiLp.continuous_toLp 2 _).comp (f := fun p m => leftRightMulCLM p 1 v m) (continuous_pi fun m => ?_)
  simp only [leftRightMulCLM, piLpCLM_apply, sum_apply, smul_apply, piLpProj_apply, leftRightMulMatrix]
  refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ continuous_const
  have hc : Continuous fun p : ℍ => quaternionCoords p m := by
    fin_cases m
    exacts [Quaternion.continuous_re, Quaternion.continuous_imI, Quaternion.continuous_imJ,
      Quaternion.continuous_imK]
  exact hc.comp (by fun_prop)

theorem leftRightMulCLM_comp_star_eq_id [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = ContinuousLinearMap.id ℝ RealFourSpace ∧
    leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = ContinuousLinearMap.id ℝ RealFourSpace := by
  have h := (Fact.out : LeftRightMulIsDoubleCover)
  have e1 : ∀ p : ℍ, ‖p‖ = 1 → p * star p = 1 ∧ star p * p = 1 := fun p hp => by
    have : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp, mul_one]
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, this]; simp
  constructor
  · have := h.1 p q (star p) (star q)
    rw [(e1 p hp).1, (e1 q hq).1, h.2.1] at this
    exact this.symm
  · have := h.1 (star p) (star q) p q
    rw [(e1 p hp).2, (e1 q hq).2, h.2.1] at this
    exact this.symm

theorem isInvertible_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2

theorem isInvertible_smul {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) {c : ℝ} (hc : c ≠ 0) : (c • L).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • L.inverse) ?_ ?_
  · ext1 v; simp [h.self_apply_inverse, smul_smul, hc]
  · ext1 v; simp [h.inverse_apply_self, smul_smul, hc]

theorem continuous_gaugeGroup_coe_apply_zero : Continuous fun u : GaugeGroup 1 0 => u.1.1 0 :=
  (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)

end SampleFunctionalConvergence
end MonopoleEquations
