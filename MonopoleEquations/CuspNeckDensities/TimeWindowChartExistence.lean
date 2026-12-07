import MonopoleEquations.CuspNeckDensities.NeckChartUniformDerivBounds
import MonopoleEquations.CuspNeckDensities.NeckChartComplexCoordDeriv
import MonopoleEquations.CuspNeckDensities.NeckLatticeCandidates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem jetBoundedOn_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ℝ) (hC : 0 ≤ C) (S : Set E) : JetBoundedOn 15 C S (fun _ : E => (0 : F)) :=
  fun x _ => ⟨Filter.Eventually.of_forall fun _ => contDiffAt_const, fun j _ => by
    rw [iteratedFDeriv_fun_zero]; simpa using hC⟩

theorem jetBoundedOn_of_isOpen_of_eqOn_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ℝ) (hC : 0 ≤ C) (S : Set E) (hS : IsOpen S) (f : E → F) (hf : ∀ x ∈ S, f x = 0) : JetBoundedOn 15 C S f := by
  have hloc : ∀ x ∈ S, f =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hS.mem_nhds hx] with y hy using hf y hy
  intro x hx
  refine ⟨?_, fun j _ => ?_⟩
  · filter_upwards [hS.mem_nhds hx] with y hy
    exact contDiffAt_const.congr_of_eventuallyEq (hloc y hy)
  · rw [((hloc x hx).iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]; simpa using hC

theorem exists_hasTimeWindowChart [hCa : Fact CarriesHolomorphicallySpec] [Fact TraceSecondDerivRules] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] [Fact NeckRescalingFamilyProperties]
    [Fact NeckRescaleProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties]
    (P : LengthIndependentData) (hP : P.StandardHypotheses) : ∃ C, 1 ≤ C ∧ ∀ t, P.InScaleRange t → ∀ τ₀ ≤ (-3 : ℝ), ∀ x₀ : ℂ, P.thickRadius ≤ x₀.re →
      x₀.re ≤ P.baseModulus - P.thickRadius → P.HasTimeWindowChart t C τ₀ x₀ (C * P.rampedModulus τ₀) := by
  have hG := hP.isAdmissible.isNeckCoordinate
  obtain ⟨CZ, hCZ, hZ⟩ := exists_bound_iteratedFDeriv_of_hasUniformDerivBounds (hasUniformDerivBounds_normalizedDepthOffset_add_im hG (A := P.constants.lengthOffset))
  obtain ⟨CU, hCU, hU⟩ := exists_bound_iteratedFDeriv_of_hasUniformDerivBounds (hasUniformDerivBounds_rescaledChartDensity hG (A := P.constants.lengthOffset))
  obtain ⟨Cp, hCp, hp⟩ := exists_inv_le_traceSecondDeriv_rescaledChartDensity hG P.constants.lengthOffset
  obtain ⟨Cl, hCl, hl⟩ := exists_norm_le_mul_norm_fderiv_chartComplexCoord hG
  set C := max (max 1 (max CZ CU)) (max Cp Cl) with hCdef
  have h1 : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hZC : CZ ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hUC : CU ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hpC : Cp ≤ C := le_max_of_le_right (le_max_left _ _)
  have hlC : Cl ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, h1, fun t ht τ₀ hτ x₀ hx1 hx2 => ?_⟩
  have h : ChartHypotheses P τ₀ x₀ := ⟨hP, hτ, hx1, hx2⟩
  have hw : ∀ σ ∈ Icc (τ₀ - 1) (τ₀ + 1), |σ - τ₀| ≤ 1 := fun σ hσ =>
    abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  let ix : ∀ σ ∈ Icc (τ₀ - 1) (τ₀ + 1), ∀ ξ ∈ ball (0 : ℂ) 1, AdmissibleChartPoint P.constants.lengthOffset := fun σ hσ ξ hξ =>
    ⟨chartPointData P τ₀ x₀ σ ξ, chartPointData_isAdmissible h (hw σ hσ) (mem_ball_zero_iff.mp hξ).le⟩
  have be0 : ∀ ξ ∈ ball (0 : ℂ) 1, P.cuspDepthOfData (chartMap P τ₀ x₀ ξ) = 0 := fun ξ hξ =>
    cuspDepth_chartMap h (mem_ball_zero_iff.mp hξ).le
  have bex : P.cuspDepthOfData x₀ = 0 := by rw [← chartMap_zero h]; exact be0 0 (mem_ball_self one_pos)
  refine ⟨chartMap P τ₀ x₀, chartComplexCoordinate P τ₀ x₀, fun _ => 0, chartDensity P τ₀ x₀, fun _ => 0, chartTwistAngle P τ₀ x₀, ?_⟩
  refine
    { map_zero_eq_center := chartMap_zero h
      mapsTo_ball := fun ξ hξ => chartMap_mem_offPunctures h (mem_ball_zero_iff.mp hξ).le
      contDiffOn_phaseCorrection := ?_
      coord_eq_self_at_base := fun ξ hξ => chartComplexCoordinate_center_eq_of_norm_le_one h (mem_ball_zero_iff.mp hξ).le
      jetBoundedOn := ⟨?_, jetBoundedOn_zero C (by linarith) _, ?_, jetBoundedOn_zero C (by linarith) _⟩
      norm_le_mul_norm_fderiv_coord := fun σ hσ ξ hξ v => (hl (ix σ hσ ξ hξ) v).trans
        (mul_le_mul_of_nonneg_right hlC (norm_nonneg _))
      carriesHolomorphicallyAt := fun σ hσ ξ hξ => carriesHolomorphicallyAt_fibreData_chartMap h t (hw σ hσ) (mem_ball_zero_iff.mp hξ)
      exists_smooth_potential_pos := fun σ hσ ξ hξ => by
        obtain ⟨Ut, a, b, c⟩ := hp (ix σ hσ ξ hξ) (mem_ball_zero_iff.mp hξ)
        exact ⟨Ut, a, b, (inv_anti₀ hCp hpC).trans c⟩
      exists_analyticAt_harmonic := fun σ hσ ξ hξ => ⟨fun _ => 0, analyticAt_const, by
        filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
        rw [be0 y hy]; simp⟩
      jetBoundedOn_log_cuspDepth := ⟨jetBoundedOn_of_isOpen_of_eqOn_zero C (by linarith) _ isOpen_ball _ fun ξ hξ => by rw [be0 ξ hξ, bex]; ring, fun ξ hξ => by
        have e : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (chartMap P τ₀ x₀ ξ))) =ᶠ[𝓝 ξ] fun _ => Real.log P.constants.lengthOffset := by
          filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
          rw [be0 y hy, add_zero]
        rw [e.fderiv_eq, fderiv_const_apply]; simp⟩
      exists_finset_card_le_multiplicity := fun ξ => by
        obtain ⟨T, hT, hT'⟩ := exists_finset_of_chartMap_eq_add_latticePoint h ξ
        refine ⟨T, hT.trans ?_, hT'⟩
        have : 0 ≤ chartModulus P τ₀ := by linarith [baseModulus_le_chartModulus h, (thickRadius_bounds h).2.2.1]
        calc chartModulus P τ₀ = 1 * P.rampedModulus τ₀ := by rw [one_mul]; rfl
          _ ≤ C * P.rampedModulus τ₀ := mul_le_mul_of_nonneg_right h1 this }
  · have : ContDiff ℝ ∞ (chartTwistAngle P τ₀ x₀) :=
      contDiff_const.mul (P.twists.contDiff_areaTwist.comp ((Complex.reCLM.contDiff.comp (contDiff_chartMap h)).div_const _))
    exact this.contDiffOn
  · rintro ⟨σ, ξ⟩ ⟨hσ, hξ⟩
    obtain ⟨a, b⟩ := hZ (ix σ hσ ξ hξ)
    exact ⟨a, fun j hj => (b j hj).trans hZC⟩
  · rintro ⟨σ, ξ⟩ ⟨hσ, hξ⟩
    obtain ⟨a, b⟩ := hU (ix σ hσ ξ hξ)
    exact ⟨a, fun j hj => (b j hj).trans hUC⟩

end MonopoleEquations.NeckCollarCharts
