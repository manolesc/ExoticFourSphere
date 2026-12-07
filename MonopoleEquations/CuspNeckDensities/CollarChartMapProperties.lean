import MonopoleEquations.CuspNeckDensities.CollarChartConstruction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem selfInteractionTerm_add_farInteractionTerm_eq (A t L N ρ : ℝ) (hA : 1 ≤ A) (ht : t = (2 * L + 2 * A)⁻¹) (hN : 0 < N) (hρ : 0 < ρ) :
    selfInteractionTerm A t (2 * N) + farInteractionTerm A t (2 * N) + 2 * Real.log ρ = -2 * Real.log ((A + 2 * N) / ρ) + 2 * Real.log A +
      regularizedLogSincProfile (t * (A + 2 * N)) - regularizedLogSincProfile (t * A) + logSincProfile (1 - t * (A + 2 * N)) - logSincProfile (1 - t * A) := by
  unfold selfInteractionTerm farInteractionTerm
  have h1 : A + 2 * N ≠ 0 := by positivity
  have h2 : A ≠ 0 := by positivity
  rw [Real.log_div h1 h2, Real.log_div h1 hρ.ne']
  ring

theorem selfInteractionTerm_add_farInteractionTerm_sub_eq [hP : Fact ProfileFunctionProperties] (A t L N ρ : ℝ) (hA : 1 ≤ A) (ht : t = (2 * L + 2 * A)⁻¹) (hN : 0 < N)
    (hNL : N < L) (hρ : 0 < ρ) :
    selfInteractionTerm A t (2 * (L - N)) + farInteractionTerm A t (2 * (L - N)) + 2 * Real.log ρ = -2 * Real.log ((A + 2 * N) / ρ) +
      2 * Real.log A + regularizedLogSincProfile (t * (A + 2 * N)) - regularizedLogSincProfile (t * A) + logSincProfile (1 - t * (A + 2 * N)) - logSincProfile (1 - t * A) := by
  have hL : 0 < L := by linarith
  have hD : 0 < 2 * L + 2 * A := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have e1 : t * (A + 2 * (L - N)) = 1 - t * (A + 2 * N) := by rw [ht]; field_simp; ring
  have hy : t * (A + 2 * N) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [ht, inv_mul_lt_one₀ hD]; linarith
  have hy' : 1 - t * (A + 2 * N) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : A + 2 * N ≠ 0 := by positivity
  have h1' : A + 2 * (L - N) ≠ 0 := by nlinarith
  have h2 : A ≠ 0 := by positivity
  have l1 : Real.log ((A + 2 * (L - N)) / A) = Real.log (A + 2 * (L - N)) - Real.log A := Real.log_div h1' h2
  have l2 : Real.log (1 - t * (A + 2 * N)) = Real.log t + Real.log (A + 2 * (L - N)) := by
    rw [← e1, Real.log_mul ht0.ne' h1']
  have l3 : Real.log (t * (A + 2 * N)) = Real.log t + Real.log (A + 2 * N) := Real.log_mul ht0.ne' h1
  have l4 : Real.log ((A + 2 * N) / ρ) = Real.log (A + 2 * N) - Real.log ρ := Real.log_div h1 hρ.ne'
  unfold selfInteractionTerm farInteractionTerm
  rw [e1, show 1 - (1 - t * (A + 2 * N)) = t * (A + 2 * N) by ring, hP.out.profile_eq_neg_two_log_add _ hy, hP.out.profile_eq_neg_two_log_add _ hy',
    l1, l2, l3, l4]
  ring

section
variable [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] [Fact PunctureEstimatesHold] {P : LengthIndependentData} {τ₀ : ℝ} {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀)
include h

theorem thickRadius_half_le_norm_latticeReduce_chartMap {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : P.thickRadius / 2 ≤ ‖latticeReduce P.baseModulus (chartMap P τ₀ x₀ ξ)‖ := by
  have h1 := re_chartMap_mem_margin h hξ; have h2 := thickRadius_bounds h
  exact le_norm_latticeReduce _ _ _ (by linarith) h1.1 h1.2

theorem chartMap_mem_offPunctures {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : chartMap P τ₀ x₀ ξ ∈ offPunctures P.baseModulus := by
  have hb := thickRadius_bounds h
  have hp := ((Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)).puncturePos_bounds
  have hr := thickRadius_half_le_norm_latticeReduce_chartMap h hξ
  have hs : |puncturePos P.baseModulus| ≤ 1 := by
    have : Real.exp (-(2 * P.baseModulus)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, Real.exp_pos (-(2 * P.baseModulus))]
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at hr <;> simp at hr <;> linarith

theorem cuspDepth_chartMap {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : P.cuspDepthOfData (chartMap P τ₀ x₀ ξ) = 0 := by
  by_contra hne
  have := (h.standardHypotheses.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero _ (chartMap_mem_offPunctures h hξ) hne).1
  have := thickRadius_half_le_norm_latticeReduce_chartMap h hξ; have := (thickRadius_bounds h)
  have : Real.exp (-(2 * P.baseModulus)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem rampedModulus_bounds_of_abs_sub_le_one {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) : chartModulus P τ₀ / 3 ≤ P.rampedModulus σ ∧ P.rampedModulus σ ≤ 3 * chartModulus P τ₀ := by
  have e := rampedModulus_eq_modulusAtTime h (x₀ := x₀) hσ
  have := modulusAtTime_pointTime_bounds ⟨chartPointData P τ₀ x₀ σ 0, chartPointData_isAdmissible h hσ (by simp)⟩
  simp only [chartPointData] at this
  rw [e]; exact ⟨by simpa [chartPointData, modulusAtTime] using this.1, by simpa [chartPointData, modulusAtTime] using this.2⟩

theorem complexCoordinate_chartMap_eq {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    P.complexCoordinate σ P.baseBound (chartMap P τ₀ x₀ y) = P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y) ∧
    P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y) =
      neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re +
        (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).im * I ∧
    P.thickRadius / 2 ≤ (P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y)).re ∧
    (P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y)).re ≤ P.rampedModulus σ - P.thickRadius / 2 := by
  have hb := thickRadius_bounds h; have hl := baseModulus_le_chartModulus h; have hw := rampedModulus_bounds_of_abs_sub_le_one h (x₀ := x₀) hσ; have hz := re_chartCentre_add_mem_margin h hy
  have hσ2 : σ ≤ -2 := by linarith [(abs_le.mp hσ).2, h.centreTime_le_neg_three]
  set z := chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y
  have e2 := modulusChange_eq_neckRescale P h.standardHypotheses (l₁ := chartModulus P τ₀) (l₂ := P.rampedModulus σ) (by linarith) (by linarith) z (by linarith)
    (by linarith)
  have r := neckRescale_mem_margin h.standardHypotheses.isAdmissible.isNeckCoordinate (A := chartModulus P τ₀) (A' := P.rampedModulus σ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hz.1 hz.2
  have hre : (P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) z).re = neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) z.re := by rw [e2]; simp
  refine ⟨?_, e2, by rw [hre]; exact r.1, by rw [hre]; exact r.2⟩
  rw [(h.standardHypotheses.coordinateFamilySpec.complexCoordinate_eq_of_small_time σ P.baseBound (by linarith) _).1 (by linarith)]
  have g := (h.standardHypotheses.modulusChangeSpec.modulusChange_comp (chartModulus P τ₀) P.baseModulus (P.rampedModulus σ) (by linarith) (by linarith) (by linarith) z).1
  have g' : P.modulusChange P.baseModulus (P.rampedModulus σ) (chartMap P τ₀ x₀ y) = P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) z := g
  have hrd := le_norm_latticeReduce (P.rampedModulus σ) (P.thickRadius / 2) (P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) z) (by linarith) (by rw [hre]; exact r.1)
    (by rw [hre]; exact r.2)
  rw [(h.standardHypotheses.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate (P.rampedModulus σ) 1 (by linarith) _).2.1 (fun hlt => absurd hlt (by rw [g']; linarith)), g']

end
end MonopoleEquations.NeckCollarCharts
