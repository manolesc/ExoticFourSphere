import MonopoleEquations.CuspNeckDensities.NeckPotential
import MonopoleEquations.AreaEstimates.InteractionProfileNeckRescale
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem exists_inv_le_traceSecondDeriv_densityOfHolomorphicCoord [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact ProfileFunctionProperties] [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions]
    [Fact UniformDerivBoundsClosedUnderComp] (hS : P.StandardHypotheses) : ∃ C : ℝ, 1 ≤ C ∧ ∀ l ζ X ε l', IsNeckCentre P l ζ X ε → l / 3 ≤ l' → l' ≤ 3 * l →
    ∀ ξ ∈ ball (0 : ℂ) 1, IsSmoothNear (densityOfHolomorphicCoord P l l' X ε) (holomorphicCoordAtModulus P l l' X ε ξ) ∧
      C⁻¹ ≤ Laplacian.laplacian (densityOfHolomorphicCoord P l l' X ε) (holomorphicCoordAtModulus P l l' X ε ξ) := by
  obtain ⟨c, c0, hc⟩ := TotalInteractionProfile.lineNeckRescale_le_mul (G := P.profile) (Gi := P.profileInv) hS.isAdmissible.isNeckCoordinate
  have k := constant_bounds hS
  have a4 := le_thickRadius hS
  obtain ⟨r0, r1, -⟩ := neckRadiusRatio_bounds hS
  have hA : 0 < P.constants.lengthOffset := by linarith [k.2.2.2.1]
  have a40 : 0 < P.thickRadius := by linarith
  have M0 : 0 < P.constants.lengthOffset / P.thickRadius + 4 / c := by positivity
  refine ⟨max 1 ((P.constants.lengthOffset / P.thickRadius + 4 / c) ^ 2 / neckRadiusRatio P ^ 2), le_max_left _ _,
    fun l ζ X ε l' hc' hl1 hl2 ξ hξ => ?_⟩
  have hl := hc'.baseModulus_le hS
  have l0 : 0 < l := by linarith
  have l'0 : 0 < l' := by linarith
  obtain ⟨e0, e1, e2, -⟩ := hc'.radius_bounds hS
  have eps0 : 0 < ε := by linarith
  obtain ⟨u1, -⟩ := abs_re_le_one_and_abs_im_lt_one_of_mem_ball hξ
  obtain ⟨x1, x2⟩ := hc'.depth_sub_radius_mul_bounds hS u1
  obtain ⟨hlo, hhi⟩ := abs_le.mp u1
  have ev1 : -ε ≤ ε * ξ.re := by nlinarith
  have ev2 : ε * ξ.re ≤ ε := by nlinarith
  have hz : lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * (holomorphicCoordAtModulus P l l' X ε ξ).re =
      lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * ξ.re) := lineNeckRescale_sub_re_holomorphicCoordAtModulus eps0.ne' ξ
  have hm : (0 : ℝ) ≤ min (2 * l) (2 * l') / 4 := by
    have := le_min (show (0 : ℝ) ≤ 2 * l by linarith) (show (0 : ℝ) ≤ 2 * l' by linarith); linarith
  have lam0 : 0 ≤ lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * ξ.re) :=
    le_lineNeckRescale hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm (by linarith)
  have lam1 : lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * ξ.re) ≤ 2 * l' - 0 :=
    lineNeckRescale_le_sub hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hm (by linarith)
  obtain ⟨sF, b1, b2⟩ := TotalInteractionProfile.inv_sq_le_deriv_deriv_totalInteractionProfile_of_mem_Icc hA l'0 lam0 (by linarith)
  have hU : densityOfHolomorphicCoord P l l' X ε = fun y : ℂ => (fun v => TotalInteractionProfile.totalInteractionProfile P.constants.lengthOffset l' v + 2 * Real.log ε)
      (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * y.re) := by
    funext y; rfl
  have sF' : IsSmoothNear (fun v => TotalInteractionProfile.totalInteractionProfile P.constants.lengthOffset l' v + 2 * Real.log ε)
      (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * (holomorphicCoordAtModulus P l l' X ε ξ).re) := by
    rw [hz]; exact TotalInteractionProfile.isSmoothNear_add_const _ sF
  obtain ⟨sm, lap⟩ := TotalInteractionProfile.isSmoothNear_and_traceSecondDeriv_comp_re _ (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X) ε (holomorphicCoordAtModulus P l l' X ε ξ) sF'
  have key : Laplacian.laplacian (densityOfHolomorphicCoord P l l' X ε) (holomorphicCoordAtModulus P l l' X ε ξ) =
      ε ^ 2 * deriv (deriv (TotalInteractionProfile.totalInteractionProfile P.constants.lengthOffset l')) (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * ξ.re)) := by
    rw [(@Fact.out CarriesHolomorphicallySpec _).traceIteratedFDeriv_eq_traceSecondDeriv, hU]
    refine lap.trans ?_
    rw [hz, deriv_add_const']
  refine ⟨by rw [hU]; exact sm, ?_⟩
  rw [key]
  have hY := hc'.radius_eq
  have hAX : ∀ Y : ℝ, P.thickRadius ≤ Y → P.constants.lengthOffset ≤ P.constants.lengthOffset / P.thickRadius * Y := fun Y hY => by
    rw [div_mul_eq_mul_div, le_div_iff₀ a40]; nlinarith
  rcases le_total X (2 * l - X) with h | h
  · rw [min_eq_left h] at hY
    have eX : ε ≤ X := by
      have : neckRadiusRatio P * X ≤ 1 * X := by gcongr <;> linarith [hc'.thickRadius_le_depth]
      linarith
    have n1 := hc (2 * l) (2 * l') (X - ε * ξ.re) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have n2 : 2 / c * (X - ε * ξ.re) ≤ 4 / c * X := by
      have : 0 < 2 / c := by positivity
      have : 2 / c * (X - ε * ξ.re) ≤ 2 / c * (2 * X) := by gcongr; linarith
      linarith [show 2 / c * (2 * X) = 4 / c * X by ring]
    have n3 := hAX X hc'.thickRadius_le_depth
    exact TotalInteractionProfile.inv_max_one_sq_div_le_sq_mul r0 M0 (by linarith) hY (by linarith) (by linarith) b1
  · rw [min_eq_right h] at hY
    have eX : ε ≤ 2 * l - X := by
      have : neckRadiusRatio P * (2 * l - X) ≤ 1 * (2 * l - X) := by gcongr <;> linarith [hc'.depth_le_two_mul_sub_thickRadius]
      linarith
    have s := lineNeckRescale_sub_left hS.isAdmissible.isNeckCoordinate (show 0 < 2 * l by linarith) (show 0 < 2 * l' by linarith) (X - ε * ξ.re)
    have n1 := hc (2 * l) (2 * l') (2 * l - (X - ε * ξ.re)) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rw [s] at n1
    have n2 : 2 / c * (2 * l - (X - ε * ξ.re)) ≤ 4 / c * (2 * l - X) := by
      have : 0 < 2 / c := by positivity
      have : 2 / c * (2 * l - (X - ε * ξ.re)) ≤ 2 / c * (2 * (2 * l - X)) := by gcongr; linarith
      linarith [show 2 / c * (2 * (2 * l - X)) = 4 / c * (2 * l - X) by ring]
    have n3 := hAX (2 * l - X) (by linarith [hc'.depth_le_two_mul_sub_thickRadius])
    exact TotalInteractionProfile.inv_max_one_sq_div_le_sq_mul r0 M0 (by linarith) hY (by linarith) (by linarith) b2

end MonopoleEquations.LongNeckCharts
