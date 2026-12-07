import MonopoleEquations.QuasiCharts.QuasiChartFrameBoundsInnerRegion
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

def coshAddFactor (T t : ℝ) : ℝ := (1 + T) / 2 * Real.exp t + (1 - T) / 2 * Real.exp (-t)

theorem coshAddFactor_eq (T t : ℝ) : coshAddFactor T t = Real.cosh t + T * Real.sinh t := by
  rw [coshAddFactor, Real.cosh_eq, Real.sinh_eq]; ring

theorem cosh_add_eq_mul_coshAddFactor (a t : ℝ) : Real.cosh (a + t) = Real.cosh a * coshAddFactor (Real.tanh a) t := by
  rw [coshAddFactor_eq, Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos a).ne'
  field_simp

theorem exp_neg_one_le_coshAddFactor (T t : ℝ) (hT : |T| ≤ 1) (ht : |t| ≤ 1) : Real.exp (-1) ≤ coshAddFactor T t := by
  have h1 : Real.exp (-1) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith [neg_abs_le t])
  have h2 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith [le_abs_self t])
  have := abs_le.1 hT
  rw [coshAddFactor]; nlinarith

theorem coshAddFactor_pos (T t : ℝ) (hT : |T| < 1) : 0 < coshAddFactor T t := by
  have := abs_lt.1 hT
  rw [coshAddFactor]; have := Real.exp_pos t; have := Real.exp_pos (-t); nlinarith

theorem norm_piLpProj_le_one (i : Fin 4) : ‖(piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using abs_apply_le_norm v i)

theorem fderiv_modelCoordinate_of_quarter_lt_norm (hZ : IsRadialChange) {w : ℂ} (hw : 1 / 4 < ‖w‖) : fderiv ℝ modelCoordinate w = 1 := by
  have : modelCoordinate =ᶠ[𝓝 w] fun w => w := by
    filter_upwards [(continuous_norm.tendsto w).eventually (lt_mem_nhds hw)] with w' hw'
    exact hZ.eq_self_of_le_norm w' hw'.le
  rw [this.fderiv_eq, fderiv_id']; rfl

theorem continuousLinearMap_inverse_one : (1 : ℂ →L[ℝ] ℂ).inverse = 1 :=
  ContinuousLinearMap.inverse_eq (by ext; simp) (by ext; simp)

theorem quasiChartFrame_eq_of_two_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (K : ℝ) {z : ℂ} (hz : 2 < ‖z‖) {ξ : RealFourSpace} (hξ : ‖ξ‖ < 1) :
    quasiChartFrame K z ξ = (quasiChartRadius K)⁻¹ • evenPlaneExtendCLM 1 + (smulCoordOneProjCLM ((quasiChartRadius K)⁻¹ * (coshAddFactor (Real.tanh z.re) (quasiChartRadius K * ξ 0))⁻¹) +
      smulCoordThreeProjCLM ((quasiChartRadius K)⁻¹ * (coshAddFactor (Real.tanh z.im) (quasiChartRadius K * ξ 2))⁻¹)) := by
  have hw := sub_quasiChartRadius_le_norm_quasiChartPlaneCoord K z hξ
  have hr := quasiChartRadius_le_invTubeRadius_div K
  unfold invTubeRadius at hr
  have hw1 : 1 ≤ ‖quasiChartPlaneCoord K z ξ‖ := by linarith
  have hzt := hZ.eq_self_of_le_norm _ (by linarith : 1 / 4 ≤ ‖quasiChartPlaneCoord K z ξ‖)
  obtain ⟨hs, hP, hQ⟩ := hM.eq_of_one_le_norm _ hw1
  have hre : (quasiChartPlaneCoord K z ξ).re = z.re + quasiChartRadius K * ξ 0 := by simp [quasiChartPlaneCoord]
  have him : (quasiChartPlaneCoord K z ξ).im = z.im + quasiChartRadius K * ξ 2 := by simp [quasiChartPlaneCoord]
  rw [quasiChartFrame_eq_evenPlaneExtend_add, scaledInvModelCoordinateDeriv, invScaledCoshReWeight, invScaledCoshImWeight, fderiv_modelCoordinate_of_quarter_lt_norm hZ (by linarith), hzt, hs, hP, hQ, hre, him, continuousLinearMap_inverse_one,
    cosh_add_eq_mul_coshAddFactor, cosh_add_eq_mul_coshAddFactor, neg_zero, Real.exp_zero, mul_one, map_smul]
  have h1 := (Real.cosh_pos z.re).ne'
  have h2 := (Real.cosh_pos z.im).ne'
  have h3 := (coshAddFactor_pos (Real.tanh z.re) (quasiChartRadius K * ξ 0) (Real.abs_tanh_lt_one _)).ne'
  have h4 := (coshAddFactor_pos (Real.tanh z.im) (quasiChartRadius K * ξ 2) (Real.abs_tanh_lt_one _)).ne'
  have h5 := (quasiChartRadius_pos K).ne'
  congr 3 <;> field_simp

theorem hasUniformDerivBounds_quasiChartFrame_of_two_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (hAlg : UniformDerivBoundsClosedUnderAlgebra) (hFun : UniformDerivBoundsSpecialFunctions) (K : ℝ) {κ : Type}
    (z : κ → ℂ) (hz : ∀ i, 2 < ‖z i‖) :
    HasUniformDerivBounds 12 (fun _ : κ => ball (0 : RealFourSpace) 1) 1 (fun i => quasiChartFrame K (z i)) := by
  set S : κ → Set RealFourSpace := fun _ => ball (0 : RealFourSpace) 1
  have hr1 := quasiChartRadius_le_one K
  have hr0 := quasiChartRadius_pos K
  have hnL : ∀ j : Fin 4, ‖quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 := by
    intro j; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [norm_piLpProj_le_one j, norm_nonneg (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)]
  have hnx : ∀ j : Fin 4, ∀ x ∈ ball (0 : RealFourSpace) 1, |quasiChartRadius K * x j| ≤ 1 := by
    intro j x hx
    have := abs_apply_le_norm x j; have := mem_ball_zero_iff.1 hx
    rw [abs_mul, abs_of_pos hr0]; nlinarith [abs_nonneg (x j)]
  have hL : ∀ (j : Fin 4) (s : ℝ), |s| = 1 →
      HasUniformDerivBounds 12 S 1 (fun i x => (0 : ℝ) + (s • quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)) x) := by
    intro j s hs
    refine hasUniformDerivBounds_affine hAlg (fun _ => (0 : ℝ)) (fun _ => s • quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)) 1 (fun i => ⟨?_, ?_⟩)
    · rw [norm_smul, Real.norm_eq_abs, hs, one_mul]; exact hnL j
    · intro x hx
      simp only [zero_add, ContinuousLinearMap.smul_apply, piLpProj_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, hs, one_mul]
      have := hnx j x hx; rwa [abs_mul] at this
  have hE : ∀ (j : Fin 4) (s : ℝ), |s| = 1 →
      HasUniformDerivBounds 12 S 1 (fun i x => Real.exp ((0 : ℝ) + (s • quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)) x)) :=
    fun j s hs => (hFun 12 S 1 1 one_pos).2.1 _ (hL j s hs)
  have hC : ∀ (T : κ → ℝ) (s : ℝ), (∀ i, |T i| ≤ 1) → |s| = 1 →
      HasUniformDerivBounds 12 S 1 (fun i _ => (1 + s * T i) / 2) := by
    intro T s hT hs
    refine hasUniformDerivBounds_const hAlg _ 1 (fun i => ?_)
    have := abs_le.1 (hT i)
    have h2 : |s * T i| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hT i
    have := abs_le.1 h2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hH : ∀ (T : κ → ℝ) (j : Fin 4), (∀ i, |T i| < 1) →
      HasUniformDerivBounds 12 S 1 (fun i x => ((1 + (1 : ℝ) * T i) / 2 * Real.exp ((0 : ℝ) + ((1 : ℝ) • quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)) x) +
        (1 + (-1 : ℝ) * T i) / 2 * Real.exp ((0 : ℝ) + ((-1 : ℝ) • quasiChartRadius K • (piLpProj ℝ j : RealFourSpace →L[ℝ] ℝ)) x))⁻¹) := by
    intro T j hT
    have hs := hasUniformDerivBounds_add hAlg (hasUniformDerivBounds_mul hAlg (hC T 1 (fun i => (hT i).le) (by simp)) (hE j 1 (by simp)))
      (hasUniformDerivBounds_mul hAlg (hC T (-1) (fun i => (hT i).le) (by simp)) (hE j (-1) (by simp)))
    refine ((hFun 12 S 1 (Real.exp (-1)) (Real.exp_pos _)).1 _ hs ?_).2.1
    intro i x hx
    have := exp_neg_one_le_coshAddFactor (T i) (quasiChartRadius K * x j) (hT i).le (hnx j x hx)
    simpa [coshAddFactor, sub_eq_add_neg] using this
  have hR := hH (fun i => Real.tanh (z i).re) 0 (fun i => Real.abs_tanh_lt_one _)
  have hI := hH (fun i => Real.tanh (z i).im) 2 (fun i => Real.abs_tanh_lt_one _)
  have hq := hasUniformDerivBounds_const hAlg (k := 12) (S := S) (fun _ => (quasiChartRadius K)⁻¹) ((quasiChartRadius K)⁻¹) (fun i => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)])
  have hsum := hasUniformDerivBounds_add hAlg (hasUniformDerivBounds_const hAlg (k := 12) (S := S) (fun _ => (quasiChartRadius K)⁻¹ • evenPlaneExtendCLM 1) _ (fun i => le_rfl))
    (hasUniformDerivBounds_add hAlg (hasUniformDerivBounds_map hAlg smulCoordOneProjCLM (hasUniformDerivBounds_mul hAlg hq hR)) (hasUniformDerivBounds_map hAlg smulCoordThreeProjCLM (hasUniformDerivBounds_mul hAlg hq hI)))
  refine hasUniformDerivBounds_congr hAlg hsum (fun i x hx => ?_)
  filter_upwards [isOpen_ball.mem_nhds hx] with ξ hξ
  rw [quasiChartFrame_eq_of_two_lt_norm hZ hM K (hz i) (mem_ball_zero_iff.1 hξ)]
  simp [coshAddFactor, sub_eq_add_neg]

theorem hasUniformDerivBounds_quasiChartFrame (hZ : IsRadialChange) (hM : IsModelMetric) (hAlg : UniformDerivBoundsClosedUnderAlgebra) (hComp : UniformDerivBoundsClosedUnderComp) (hFun : UniformDerivBoundsSpecialFunctions) (K : ℝ) :
    HasUniformDerivBounds 12 (fun _ : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} => ball (0 : RealFourSpace) 1) 1 (fun i => quasiChartFrame K i.1) := by
  have hs := (hAlg (ι := {z : ℂ // invTubeRadius / 4 ≤ ‖z‖}) (E := RealFourSpace) (A := RealFourSpace →L[ℝ] RealFourSpace) (B := RealFourSpace →L[ℝ] RealFourSpace)
    (D := RealFourSpace →L[ℝ] RealFourSpace) 12 (fun _ => ball (0 : RealFourSpace) 1) 1 1).2.2.2.2.2.2.1 (fun i => quasiChartFrame K i.1) (fun i => ‖i.1‖ ≤ 2)
    (fun _ => zero_le_one)
  have h1 := hasUniformDerivBounds_quasiChartFrame_of_norm_le_two hZ hM hAlg hComp K (κ := {i : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} // ‖i.1‖ ≤ 2}) (fun i => i.1.1)
    (fun i => ⟨i.1.2, i.2⟩)
  have h2 := hasUniformDerivBounds_quasiChartFrame_of_two_lt_norm hZ hM hAlg hFun K (κ := {i : {z : ℂ // invTubeRadius / 4 ≤ ‖z‖} // ¬ ‖i.1‖ ≤ 2}) (fun i => i.1.1)
    (fun i => lt_of_not_ge i.2)
  exact hs h1 h2

end QuasiChartConstruction
end MonopoleEquations
