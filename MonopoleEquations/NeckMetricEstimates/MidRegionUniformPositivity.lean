import MonopoleEquations.NeckMetricEstimates.ChartSecondDerivativeBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

variable {A CB : ℝ}

theorem inner_complexSymmProduct_self (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α α v, v⟫ = ((α v) ^ 2 + (α (complexStructure v)) ^ 2) / 2 := by
  rw [complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply]; ring

theorem inner_complexSymmProduct_apply_self (α β : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) :
    ⟪complexSymmProduct α β v, v⟫ = (α v * β v + α (complexStructure v) * β (complexStructure v)) / 2 := by
  rw [complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply]; ring

theorem inner_complexSymmProduct_sq_le_mul (α β : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α β v, v⟫ ^ 2 ≤ ⟪complexSymmProduct α α v, v⟫ * ⟪complexSymmProduct β β v, v⟫ := by
  rw [inner_complexSymmProduct_apply_self, inner_complexSymmProduct_self, inner_complexSymmProduct_self]
  nlinarith [sq_nonneg (α v * β (complexStructure v) - α (complexStructure v) * β v)]

theorem sq_add_sq_pos_of_secondComplexCoord_eq_zero (v : RealFourSpace) (hv : v ≠ 0) (h2 : secondComplexCoord v = 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra hc
  have hc' : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := le_of_not_gt hc
  have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  apply eq_of_complexCoords_eq v 0
  · rw [firstComplexCoord_apply, a0, a1, map_zero]; rfl
  · rw [h2, map_zero]

theorem min_mul_add_exp_mul_le (c0 CB U0 X Y : ℝ) (hc0 : 0 < c0) (hCB : 0 < CB) (hU0 : U0 ≤ CB) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * (Y + Real.exp U0 * X) ≤ X / (4 * CB) + c0 / 2 * Y := by
  have e1 := mul_le_mul_of_nonneg_right (min_le_left (c0 / 2) (Real.exp (-CB) / (4 * CB))) hY
  have e2 : min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * Real.exp U0 ≤ 1 / (4 * CB) := by
    have h1 := mul_le_mul (min_le_right (c0 / 2) (Real.exp (-CB) / (4 * CB)))
      (Real.exp_le_exp.mpr hU0) (Real.exp_pos _).le (by positivity)
    have h2 : Real.exp (-CB) / (4 * CB) * Real.exp CB = 1 / (4 * CB) := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
    linarith
  have e3 := mul_le_mul_of_nonneg_right e2 hX
  have e4 : 1 / (4 * CB) * X = X / (4 * CB) := by ring
  have e5 : min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * (Y + Real.exp U0 * X) =
    min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * Y + min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * Real.exp U0 * X := by
    ring
  linarith

set_option maxHeartbeats 1000000 in
theorem ChartPointData.isUniformlyPositive [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace)
    (hx : (realFourSpaceToComplexPair x).2 = d.point) (hNum : d.bubblingData.NumericalHypotheses) (hRg : d.bubblingData.IsAdmissibleHeightDepth p (BubblingData.height x) (d.bubblingData.baseData.depth (d.chartMap d.point)))
    (hκ : 0 < d.bubblingData.kappa) (hL1 : 1 < d.bubblingData.gluing.depth) (hroot : 36 * (A + CB) ≤ d.bubblingData.kappa * √d.bubblingData.gluing.depth)
    (c0 C0 C1 C2 : ℝ) (hc0 : 0 < c0) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hP : IsSmoothNear (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, d.baseChartBubblingData.baseDepth x))
    (hPaa : c0 / BubblingData.height x ^ 2 ≤ fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) (1, 0) (1, 0))
    (hPa : |fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) (1, 0)| ≤ C0 / BubblingData.height x)
    (hPb : |fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) (0, 1)| ≤ C0 / d.bubblingData.gluing.depth)
    (hPab : |fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) (1, 0) (0, 1)| ≤ C0 / (d.bubblingData.gluing.depth * BubblingData.height x))
    (hPbb : |fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) (0, 1) (0, 1)| ≤ C0 / d.bubblingData.gluing.depth)
    (hB1 : ‖coframeComplexSecondDeriv d.boundedCoframe (fun y => (d.localMap (d.parameter, (realFourSpaceToComplexPair y).2)).re) x‖ ≤ C1)
    (hB2 : ‖coframeComplexSecondDeriv d.boundedCoframe (fun y => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x‖ ≤ C2)
    (hB3 : ‖coframeDeriv d.boundedCoframe (fun y => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x‖ ≤ C2)
    (hah : 0 < BubblingData.height x)
    (s1 : C0 * C1 / BubblingData.height x ≤ 1 / (16 * CB)) (s2 : C0 * C2 / d.bubblingData.gluing.depth ≤ 1 / (16 * CB))
    (s3 : C0 * C2 ^ 2 / d.bubblingData.gluing.depth ≤ 1 / (16 * CB)) (s4 : 2 * (C0 / d.bubblingData.gluing.depth) ^ 2 * C2 ^ 2 / c0 ≤ 1 / (16 * CB)) :
    d.baseChartBubblingData.IsUniformlyPositive p 0 x (min (c0 / 2) (Real.exp (-CB) / (4 * CB))) := by
  have hPt := d.isRegularPoint_of_isAdmissibleHeightDepth hCB p x hx hRg
  obtain ⟨⟨ph0, hph0, hα, hprim⟩, -, -, -, -, -, -, -, -, hherm, hJ⟩ :=
    (Fact.out : CoframeSpec) d.baseChartBubblingData p 0 x hNum hPt
  have heta := d.widthShiftedCoframe_eq_coframe hCB p x hx hκ hL1 hroot
  have hHm := d.blendedMetricMatrix_eq_complexSecondDerivMatrix hCB p x hx hκ hL1 hroot
  have hCB0 : 0 < CB := by linarith
  have hL0 : 0 < d.bubblingData.gluing.depth := by linarith
  set θ := d.baseChartBubblingData.coframe 0 with hθ
  set U : RealFourSpace → ℝ := fun y => d.chartDensity (d.parameter, (realFourSpaceToComplexPair y).2) with hU
  set bb : RealFourSpace → ℝ := fun y => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2) with hbb
  have hsmU : IsSmoothNear U x := isSmoothNear_comp_realFourSpaceToComplexPair_snd (by rw [hx]; exact isSmoothNear_slice (d.adaptedChart.jetBound.2.2.1 (d.parameter, d.point) ⟨d.parameter_mem, d.point_mem_ball⟩).1)
  have hsmb : IsSmoothNear bb x := isSmoothNear_comp_realFourSpaceToComplexPair_snd (by rw [hx]; exact d.isSmoothNear_depth_chartMap hCB)
  have hsmQ : IsSmoothNear (fun y => d.baseChartBubblingData.potentialPerturbation p (BubblingData.height y, bb y)) x := isSmoothNear_comp hP (isSmoothNear_prodMk (isSmoothNear_height x) hsmb)
  have hu : d.baseChartBubblingData.complexSecondDerivMatrix p 0 x = coframeComplexSecondDeriv θ U x + coframeComplexSecondDeriv θ (fun y => d.baseChartBubblingData.potentialPerturbation p (BubblingData.height y, bb y)) x :=
    (Fact.out : CoframeComplexSecondDerivCalculus).map_add hprim hsmU hsmQ
  have hc2 := (Fact.out : CoframeComplexSecondDerivCalculus).comp_binary_eq (P := d.baseChartBubblingData.potentialPerturbation p) hprim (isSmoothNear_height x) hsmb hP
  have hg1 : IsSmoothNear (fun w => (d.localMap (d.parameter, w)).re) d.point := by
    have := IsSmoothNearCalculus.isSmoothNear_continuousLinearMap_comp (isSmoothNear_slice (d.adaptedChart.jetBound.2.1 (d.parameter, d.point) ⟨d.parameter_mem, d.point_mem_ball⟩).1) Complex.reCLM
    simpa using this
  have key : ∀ v, ‖secondComplexCoord v‖ ^ 2 / (4 * CB) +
      c0 / 2 * (⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ / BubblingData.height x ^ 2) ≤ ⟪d.baseChartBubblingData.complexSecondDerivMatrix p 0 x v, v⟫ := by
    intro v
    have hTU := d.sq_norm_div_le_inner_coframeComplexSecondDeriv_chartDensity hCB x hx ph0 hprim v
    have hla : |⟪coframeComplexSecondDeriv θ BubblingData.height x v, v⟫| ≤ C1 * ‖secondComplexCoord v‖ ^ 2 := by
      rw [d.coframeComplexSecondDeriv_height_eq_re_localMap x hx ph0 hph0 hα hprim]
      exact d.abs_inner_coframeComplexSecondDeriv_le x hx _ hprim (fun w => (d.localMap (d.parameter, w)).re) hg1 C1 hB1 v
    have hlb : |⟪coframeComplexSecondDeriv θ bb x v, v⟫| ≤ C2 * ‖secondComplexCoord v‖ ^ 2 :=
      d.abs_inner_coframeComplexSecondDeriv_le x hx _ hprim (fun w => d.bubblingData.baseData.depth (d.chartMap w)) (d.isSmoothNear_depth_chartMap hCB) C2 hB2 v
    have hdb : ∀ w, |coframeDeriv θ bb x w| ≤ C2 * ‖secondComplexCoord w‖ := d.abs_coframeDeriv_apply_le x hx (fun w => d.bubblingData.baseData.depth (d.chartMap w)) C2 hB3
    have hMaa : 0 ≤ ⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ := by rw [inner_complexSymmProduct_self]; positivity
    have hMbb0 : 0 ≤ ⟪complexSymmProduct (coframeDeriv θ bb x) (coframeDeriv θ bb x) v, v⟫ := by rw [inner_complexSymmProduct_self]; positivity
    have hMbb : ⟪complexSymmProduct (coframeDeriv θ bb x) (coframeDeriv θ bb x) v, v⟫ ≤ C2 ^ 2 * ‖secondComplexCoord v‖ ^ 2 := by
      rw [inner_complexSymmProduct_self]
      have h1 : (coframeDeriv θ bb x v) ^ 2 ≤ (C2 * ‖secondComplexCoord v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdb v) 2
      have h2 : (coframeDeriv θ bb x (complexStructure v)) ^ 2 ≤ (C2 * ‖secondComplexCoord v‖) ^ 2 := by
        rw [← sq_abs, ← norm_secondComplexCoord_complexStructure v]; exact pow_le_pow_left₀ (abs_nonneg _) (hdb _) 2
      nlinarith
    have hexp : ⟪d.baseChartBubblingData.complexSecondDerivMatrix p 0 x v, v⟫ = ⟪coframeComplexSecondDeriv θ U x v, v⟫ +
        fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, bb x) (1, 0) * ⟪coframeComplexSecondDeriv θ BubblingData.height x v, v⟫ +
        fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, bb x) (0, 1) * ⟪coframeComplexSecondDeriv θ bb x v, v⟫ +
        fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, bb x) (1, 0) (1, 0) *
          ⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ +
        2 * fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, bb x) (1, 0) (0, 1) *
          ⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ bb x) v, v⟫ +
        fderiv ℝ (fderiv ℝ (d.baseChartBubblingData.potentialPerturbation p)) (BubblingData.height x, bb x) (0, 1) (0, 1) *
          ⟪complexSymmProduct (coframeDeriv θ bb x) (coframeDeriv θ bb x) v, v⟫ := by
      rw [hu, hc2]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        inner_add_left, real_inner_smul_left]
      ring
    rw [hexp]
    exact quadratic_lower_bound_of_coeff_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sq_nonneg _) hMaa hMbb0 hMbb (inner_complexSymmProduct_sq_le_mul _ _ v)
      hTU hla hlb hPaa hPa hPb hPab hPbb hah hL0 hc0 hCB0 hC0 hC1 hC2 (sq_nonneg _) s1 s2 s3 s4
  have hcmp : ∀ v, d.baseChartBubblingData.comparisonForm p 0 x v = ⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ / BubblingData.height x ^ 2 +
      Real.exp (d.chartDensity (d.parameter, (realFourSpaceToComplexPair x).2)) * ‖secondComplexCoord v‖ ^ 2 := by
    intro v; unfold BubblingData.comparisonForm; rw [heta]; rfl
  have hU0 : d.chartDensity (d.parameter, (realFourSpaceToComplexPair x).2) ≤ CB := by
    have := (d.adaptedChart.jetBound.2.2.1 (d.parameter, d.point) ⟨d.parameter_mem, d.point_mem_ball⟩).2 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [hx]; exact (le_abs_self _).trans this
  have hMaa : ∀ v, 0 ≤ ⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ := fun v => by rw [inner_complexSymmProduct_self]; positivity
  have hcle : ∀ v, min (c0 / 2) (Real.exp (-CB) / (4 * CB)) * d.baseChartBubblingData.comparisonForm p 0 x v ≤ ⟪d.baseChartBubblingData.complexSecondDerivMatrix p 0 x v, v⟫ := by
    intro v
    rw [hcmp]
    refine le_trans ?_ (key v)
    exact min_mul_add_exp_mul_le c0 CB _ _ _ hc0 hCB0 hU0 (sq_nonneg _) (div_nonneg (hMaa v) (sq_nonneg _))
  have hpos : ∀ v, v ≠ 0 → 0 < ⟪d.baseChartBubblingData.complexSecondDerivMatrix p 0 x v, v⟫ := by
    intro v hv
    refine lt_of_lt_of_le ?_ (key v)
    by_cases h2 : secondComplexCoord v = 0
    · have hm := d.inner_complexSymmProduct_height_of_secondComplexCoord_eq_zero x hx v h2
      have h01 : 0 < v 0 ^ 2 + v 1 ^ 2 := sq_add_sq_pos_of_secondComplexCoord_eq_zero v hv h2
      rw [hm, h2, norm_zero]
      have : 0 < c0 / 2 * ((v 0 ^ 2 + v 1 ^ 2) / 2 / BubblingData.height x ^ 2) := by
        apply mul_pos (by linarith)
        apply div_pos (by linarith) (by positivity)
      have h0 : (0 : ℝ) ^ 2 / (4 * CB) = 0 := by simp
      linarith
    · have hn : 0 < ‖secondComplexCoord v‖ := norm_pos_iff.mpr h2
      have h1 : 0 < ‖secondComplexCoord v‖ ^ 2 / (4 * CB) := by positivity
      have h3 : 0 ≤ c0 / 2 * (⟪complexSymmProduct (coframeDeriv θ BubblingData.height x) (coframeDeriv θ BubblingData.height x) v, v⟫ / BubblingData.height x ^ 2) :=
        mul_nonneg (by linarith) (div_nonneg (hMaa v) (sq_nonneg _))
      linarith
  have hHpos : d.baseChartBubblingData.complexSecondDerivMatrix p 0 x ∈ posDefComplexLinearOperators :=
    ⟨⟨fun v w => by rw [← hHm]; exact hherm v w, hpos⟩, fun v => by rw [← hHm]; exact hJ v⟩
  refine ⟨by rw [hHm]; exact hHpos, fun v => by rw [hHm]; exact hcle v, Or.inl ⟨hHpos, heta, hcle⟩⟩

end MidRegionPositivity
end MonopoleEquations
