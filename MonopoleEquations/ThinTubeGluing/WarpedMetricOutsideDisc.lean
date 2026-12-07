import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.RadialAndCylinderGauges.HyperbolicProductSeedDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricOutsideDisc
open PlanarFieldEquations

def outsideUnitDisc : Set ℂ := {z | 1 < ‖z‖}

theorem isOpen_outsideUnitDisc : IsOpen outsideUnitDisc := isOpen_lt continuous_const continuous_norm

theorem radialCutoff_eq_zero_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : radialCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem warpedMetric_zero_eq_of_mem_outsideUnitDisc {w : ℂ} (hw : w ∈ outsideUnitDisc) :
    (warpedMetric 0).logConformalFactor w = hyperbolicPlaneProductMetric.logConformalFactor w ∧ (warpedMetric 0).firstFiberWarp w = hyperbolicPlaneProductMetric.firstFiberWarp w ∧ (warpedMetric 0).secondFiberWarp w = hyperbolicPlaneProductMetric.secondFiberWarp w := by
  have h := radialCutoff_eq_zero_of_one_le_norm (le_of_lt (show 1 < ‖w‖ from hw))
  simp [warpedMetric, hyperbolicPlaneProductMetric, h]

theorem warpedMetric_zero_eventuallyEq {z : ℂ} (hz : z ∈ outsideUnitDisc) :
    ∀ᶠ w in 𝓝 z, (warpedMetric 0).logConformalFactor w = hyperbolicPlaneProductMetric.logConformalFactor w ∧ (warpedMetric 0).firstFiberWarp w = hyperbolicPlaneProductMetric.firstFiberWarp w ∧ (warpedMetric 0).secondFiberWarp w = hyperbolicPlaneProductMetric.secondFiberWarp w := by
  filter_upwards [isOpen_outsideUnitDisc.mem_nhds hz] with w hw using warpedMetric_zero_eq_of_mem_outsideUnitDisc hw

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem derivAlongReal_congr {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongReal f z = derivAlongReal g z := by
  unfold derivAlongReal; rw [h.fderiv_eq]
theorem derivAlongImag_congr {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongImag f z = derivAlongImag g z := by
  unfold derivAlongImag; rw [h.fderiv_eq]
end

theorem warpedMetric_zero_isSmoothPositiveOn [Fact InterpolatedMetricFamilyProperties] : (warpedMetric 0).IsSmoothPositiveOn outsideUnitDisc := by
  have h := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 ⟨le_refl _, zero_le_one⟩).1
  have sub : outsideUnitDisc ⊆ puncturedPlane := fun z hz => by
    show z ≠ 0
    intro h0; rw [h0] at hz; simp [outsideUnitDisc] at hz; linarith
  exact ⟨isOpen_outsideUnitDisc, h.contDiffOn_logConformalFactor.mono sub, h.contDiffOn_firstFiberWarp.mono sub, h.contDiffOn_secondFiberWarp.mono sub, fun z hz => h.fiberWarps_pos z (sub hz)⟩

theorem derivAlong_warpedMetric_zero {z : ℂ} (hz : z ∈ outsideUnitDisc) :
    derivAlongReal (warpedMetric 0).logConformalFactor z = 0 ∧ derivAlongImag (warpedMetric 0).logConformalFactor z = 0 ∧ derivAlongReal (logFirstFiberWarp (warpedMetric 0)) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp (warpedMetric 0)) z = 0 ∧
    derivAlongReal (logSecondFiberWarp (warpedMetric 0)) z = 0 ∧ derivAlongImag (logSecondFiberWarp (warpedMetric 0)) z = Real.tanh z.im := by
  have hσ : (warpedMetric 0).logConformalFactor =ᶠ[𝓝 z] hyperbolicPlaneProductMetric.logConformalFactor := (warpedMetric_zero_eventuallyEq hz).mono fun w hw => hw.1
  have hP : logFirstFiberWarp (warpedMetric 0) =ᶠ[𝓝 z] logFirstFiberWarp hyperbolicPlaneProductMetric := (warpedMetric_zero_eventuallyEq hz).mono fun w hw => by simp only [logFirstFiberWarp, hw.2.1]
  have hQ : logSecondFiberWarp (warpedMetric 0) =ᶠ[𝓝 z] logSecondFiberWarp hyperbolicPlaneProductMetric := (warpedMetric_zero_eventuallyEq hz).mono fun w hw => by simp only [logSecondFiberWarp, hw.2.2]
  rw [derivAlongReal_congr hσ, derivAlongImag_congr hσ, derivAlongReal_congr hP, derivAlongImag_congr hP, derivAlongReal_congr hQ, derivAlongImag_congr hQ,
    (HyperbolicProductSeedField.derivAlong_logConformalFactor z).1, (HyperbolicProductSeedField.derivAlong_logConformalFactor z).2, (HyperbolicProductSeedField.derivAlong_logFirstFiberWarp z).1, (HyperbolicProductSeedField.derivAlong_logFirstFiberWarp z).2,
    (HyperbolicProductSeedField.derivAlong_logSecondFiberWarp z).1, (HyperbolicProductSeedField.derivAlong_logSecondFiberWarp z).2]
  simp

end WarpedMetricOutsideDisc
end MonopoleEquations
