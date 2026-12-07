import MonopoleEquations.QuasiCharts.ThreeHalvesPowerTransition
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace FillingChartTransition
open TubeModelGeometry

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ := Complex.ofRealCLM ∘L piLpProj ℝ 0 + Complex.I • (Complex.ofRealCLM ∘L piLpProj ℝ 2)

theorem evenCoordsToComplexCLM_apply (v : RealFourSpace) : evenCoordsToComplexCLM v = evenCoordsToComplex v := by
  apply Complex.ext <;> simp [evenCoordsToComplexCLM, evenCoordsToComplex]

theorem evenCoordsToComplex_eq_evenCoordsToComplexCLM : (evenCoordsToComplex : RealFourSpace → ℂ) = evenCoordsToComplexCLM := funext fun v => (evenCoordsToComplexCLM_apply v).symm

theorem isOpen_explicitNeighborhood (U0 : ℂ) : IsOpen (explicitNeighborhood U0) := by
  have hc : Continuous (evenCoordsToComplex : RealFourSpace → ℂ) := by rw [evenCoordsToComplex_eq_evenCoordsToComplexCLM]; exact evenCoordsToComplexCLM.continuous
  exact (isOpen_lt ((hc.div_const U0).sub continuous_const).norm continuous_const).inter
    (isOpen_lt hc.norm continuous_const)

theorem mem_explicitNeighborhood_self {y : RealFourSpace} (hy0 : evenCoordsToComplex y ≠ 0) (hy : ‖evenCoordsToComplex y‖ < 1 / 16) : y ∈ explicitNeighborhood (evenCoordsToComplex y) := by
  refine ⟨?_, hy⟩; rw [div_self hy0, sub_self, norm_zero]; norm_num

theorem contDiffAt_logRatio {U0 : ℂ} (hU0 : U0 ≠ 0) {y' : RealFourSpace} (hy' : y' ∈ explicitNeighborhood U0) : ContDiffAt ℝ ∞ (logRatio U0) y' := by
  have hsl := (div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem hU0 hy').1
  have h1 : ContDiff ℝ ∞ (fun y' : RealFourSpace => evenCoordsToComplex y' / U0) := by rw [evenCoordsToComplex_eq_evenCoordsToComplexCLM]; exact evenCoordsToComplexCLM.contDiff.div_const U0
  exact ((Complex.contDiffAt_log hsl).restrict_scalars ℝ).comp y' h1.contDiffAt

theorem contDiffAt_sqrtRatioPhase {U0 : ℂ} (hU0 : U0 ≠ 0) {y' : RealFourSpace} (hy' : y' ∈ explicitNeighborhood U0) : ContDiffAt ℝ ∞ (sqrtRatioPhase U0) y' := by
  have he := contDiffAt_logRatio hU0 hy'
  have hre0 : ContDiffAt ℝ ∞ (fun y' => (logRatio U0 y').re) y' := Complex.reCLM.contDiff.contDiffAt.comp y' he
  have him0 : ContDiffAt ℝ ∞ (fun y' => (logRatio U0 y').im) y' := Complex.imCLM.contDiff.contDiffAt.comp y' he
  have hre : ContDiffAt ℝ ∞ (fun y' => ((logRatio U0 y').re / 2 : ℝ)) y' := hre0.div_const (2 : ℝ)
  have him : ContDiffAt ℝ ∞ (fun y' => (3 / 2 * (logRatio U0 y').im : ℝ)) y' := contDiffAt_const.mul him0
  have hin : ContDiffAt ℝ ∞ (fun y' => (((logRatio U0 y').re / 2 : ℝ) : ℂ) +
      ((3 / 2 * (logRatio U0 y').im : ℝ) : ℂ) * Complex.I) y' :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y' hre).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y' him).mul contDiffAt_const)
  exact (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp y' hin

theorem contDiffOn_logChartToAdaptedChart (k : ℤ) {U0 : ℂ} (hU0 : U0 ≠ 0) (z0 : ℂ) (x y : RealFourSpace) :
    ContDiffOn ℝ ∞ (logChartToAdaptedChart k U0 z0 x y) (explicitNeighborhood U0) := by
  have hm : ∀ y' ∈ explicitNeighborhood U0, ContDiffAt ℝ ∞ (fun y' => z0 * sqrtRatioPhase U0 y') y' := fun y' hy' =>
    contDiffAt_const.mul (contDiffAt_sqrtRatioPhase hU0 hy')
  apply contDiffOn_toLp
  intro j; fin_cases j
  · exact fun y' hy' => (Complex.reCLM.contDiff.contDiffAt.comp y' (hm y' hy')).contDiffWithinAt
  · intro y' hy'
    have := Complex.imCLM.contDiff.contDiffAt.comp y' (contDiffAt_logRatio hU0 hy')
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_const.add (((piLpProj ℝ (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.contDiffAt.sub contDiffAt_const))
      |>.add (contDiffAt_const.mul this)
  · exact fun y' hy' => (Complex.imCLM.contDiff.contDiffAt.comp y' (hm y' hy')).contDiffWithinAt
  · intro y' _
    show ContDiffWithinAt ℝ ∞ (fun y' : RealFourSpace => x 3 + (y' 3 - y 3)) _ _
    exact (contDiffAt_const.add
      ((piLpProj ℝ (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.contDiffAt.sub contDiffAt_const)).contDiffWithinAt

theorem hasDerivAt_threeHalvesPowerMap {U0 z0 U : ℂ} (hU0 : U0 ≠ 0) (hU : U ≠ 0) (hsl : U / U0 ∈ Complex.slitPlane) :
    HasDerivAt (threeHalvesPowerMap U0 z0) (threeHalvesPowerMap U0 z0 U * (3 / 2) / U) U := by
  have h1 : HasDerivAt (fun U => U / U0) (1 / U0) U := (hasDerivAt_id U).div_const U0
  have h2 := ((Complex.hasDerivAt_log hsl).comp U h1).const_mul (3 / 2 : ℂ)
  have h4 := h2.cexp.const_mul (2 * (‖U0‖ : ℂ) * z0)
  refine HasDerivAt.congr_deriv (f := threeHalvesPowerMap U0 z0) h4 ?_
  simp only [Function.comp_apply, threeHalvesPowerMap]
  field_simp

theorem fderiv_chartTransition_apply {U0 z0 : ℂ} (hU0 : U0 ≠ 0) (x y : RealFourSpace) {y' : RealFourSpace} (hy' : y' ∈ explicitNeighborhood U0) (v : RealFourSpace) :
    fderiv ℝ (chartTransition U0 z0 x y) y' v = WithLp.toLp 2 ![(threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') * (3 / 2) / evenCoordsToComplex y' * evenCoordsToComplex v).re, v 1,
      (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') * (3 / 2) / evenCoordsToComplex y' * evenCoordsToComplex v).im, v 3] := by
  obtain ⟨hsl, -, hy0, -⟩ := div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem hU0 hy'
  have hD := hasDerivAt_threeHalvesPowerMap (z0 := z0) hU0 hy0 hsl
  set c := threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') * (3 / 2) / evenCoordsToComplex y'
  set M : RealFourSpace →L[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) ∘L evenCoordsToComplexCLM
  have hW : HasFDerivAt (fun y' => threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')) M y' := by
    have h1 := hD.hasFDerivAt.restrictScalars ℝ
    rw [← evenCoordsToComplexCLM_apply] at h1
    have := h1.comp y' evenCoordsToComplexCLM.hasFDerivAt
    have e : (fun y' => threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')) = threeHalvesPowerMap U0 z0 ∘ ⇑evenCoordsToComplexCLM := funext fun v => by simp [evenCoordsToComplexCLM_apply]
    rw [e]; exact this
  have h0 := Complex.reCLM.hasFDerivAt.comp y' hW
  have h2 := Complex.imCLM.hasFDerivAt.comp y' hW
  have h1 : HasFDerivAt (fun y' : RealFourSpace => x 1 + (y' 1 - y 1)) (piLpProj ℝ (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ) y' :=
    ((piLpProj ℝ (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.sub_const (y 1)).const_add (x 1)
  have h3 : HasFDerivAt (fun y' : RealFourSpace => x 3 + (y' 3 - y 3)) (piLpProj ℝ (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ) y' :=
    ((piLpProj ℝ (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.sub_const (y 3)).const_add (x 3)
  let F : Fin 4 → RealFourSpace → ℝ := ![fun y' => (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')).re, fun y' => x 1 + (y' 1 - y 1),
    fun y' => (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')).im, fun y' => x 3 + (y' 3 - y 3)]
  have hF : HasFDerivAt (fun y' i => F i y') (ContinuousLinearMap.pi
      ![Complex.reCLM ∘L M, piLpProj ℝ (1 : Fin 4), Complex.imCLM ∘L M, piLpProj ℝ (3 : Fin 4)]) y' := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hT := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp y' hF
  have hGG : chartTransition U0 z0 x y = WithLp.toLp 2 ∘ fun y' i => F i y' := by
    funext y''
    show WithLp.toLp 2 _ = WithLp.toLp 2 _
    congr 1; funext i; fin_cases i <;> rfl
  rw [hGG, hT.fderiv]
  ext i; fin_cases i <;> simp [M, evenCoordsToComplexCLM_apply, mul_comm]

end FillingChartTransition
end MonopoleEquations
