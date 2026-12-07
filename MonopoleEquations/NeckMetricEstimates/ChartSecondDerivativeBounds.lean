import MonopoleEquations.NeckMetricEstimates.ChartDensityLowerBound
import MonopoleEquations.NeckMetricEstimates.QuadraticLowerBound
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

variable {A CB : ℝ}

theorem ChartPointData.abs_inner_coframeComplexSecondDeriv_le [Fact CoframeComplexSecondDerivCalculus] (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (Φ : RealFourSpace → RealFourSpace)
    (hprim : IsCoordinatePrimitive (d.baseChartBubblingData.coframe 0) Φ x) (g : ℂ → ℝ) (hg : IsSmoothNear g d.point) (C : ℝ)
    (hC : ‖coframeComplexSecondDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x‖ ≤ C) (v : RealFourSpace) :
    |⟪coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) (fun y => g (realFourSpaceToComplexPair y).2) x v, v⟫| ≤ C * ‖secondComplexCoord v‖ ^ 2 := by
  have hsm : IsSmoothNear (fun y => g (realFourSpaceToComplexPair y).2) x := isSmoothNear_comp_realFourSpaceToComplexPair_snd (by rw [hx]; exact hg)
  have hsym := ((Fact.out : CoframeComplexSecondDerivCalculus).selfAdjoint_and_comm_complexStructure hprim hsm).1
  rw [(d.coframeComplexSecondDeriv_and_coframeDeriv_eq_boundedCoframe x hx g).1] at hsym ⊢
  refine (abs_inner_apply_self_le_norm_mul_sq_secondComplexCoord _ hsym (fun t ht => (d.boundedCoframe_derivs_apply_eq_zero_of_secondComplexCoord_eq_zero x hx g t ht).1) v).trans ?_
  exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

theorem ChartPointData.abs_coframeDeriv_apply_le (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (g : ℂ → ℝ) (C : ℝ)
    (hC : ‖coframeDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x‖ ≤ C) (w : RealFourSpace) :
    |coframeDeriv (d.baseChartBubblingData.coframe 0) (fun y => g (realFourSpaceToComplexPair y).2) x w| ≤ C * ‖secondComplexCoord w‖ := by
  rw [(d.coframeComplexSecondDeriv_and_coframeDeriv_eq_boundedCoframe x hx g).2]
  refine (abs_apply_le_norm_mul_norm_secondComplexCoord _ (fun t ht => (d.boundedCoframe_derivs_apply_eq_zero_of_secondComplexCoord_eq_zero x hx g t ht).2) w).trans ?_
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

theorem height_eq_neg_proj_zero : (BubblingData.height : RealFourSpace → ℝ) = ⇑(-(EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) := by
  funext y; simp [BubblingData.height]

theorem fderiv_height (x : RealFourSpace) : fderiv ℝ BubblingData.height x = -(EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) := by
  rw [height_eq_neg_proj_zero, ContinuousLinearMap.fderiv]

theorem isSmoothNear_height (x : RealFourSpace) : IsSmoothNear BubblingData.height x := by
  rw [height_eq_neg_proj_zero]; exact IsSmoothNearCalculus.isSmoothNear_of_contDiff (ContinuousLinearMap.contDiff _) x

theorem isSmoothNear_prodMk {f g : RealFourSpace → ℝ} {x : RealFourSpace} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with y h1 h2
  exact h1.prodMk h2

theorem ChartPointData.inner_complexSymmProduct_height_of_secondComplexCoord_eq_zero (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (v : RealFourSpace) (hv : secondComplexCoord v = 0) :
    ⟪complexSymmProduct (coframeDeriv (d.baseChartBubblingData.coframe 0) BubblingData.height x) (coframeDeriv (d.baseChartBubblingData.coframe 0) BubblingData.height x) v, v⟫ = ((v 0) ^ 2 + (v 1) ^ 2) / 2 := by
  have hi : ∀ t, secondComplexCoord t = 0 → (d.baseChartBubblingData.coframe 0 x).inverse t = t := by
    intro t ht
    rw [d.baseChartBubblingData_coframe_zero_eq]
    exact shearCoframe_inverse_apply_of_secondComplexCoord_eq_zero _ _ (d.inj _ (hx ▸ d.point_mem_ball)) t ht
  rw [complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply]
  simp only [coframeDeriv, ContinuousLinearMap.comp_apply, hi v hv, hi _ (secondComplexCoord_complexStructure_eq_zero v hv)]
  simp only [fderiv_height, complexStructure_apply]
  simp
  ring

end MidRegionPositivity
end MonopoleEquations
