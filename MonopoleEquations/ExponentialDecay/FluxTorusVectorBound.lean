import MonopoleEquations.ExponentialDecay.FluxCurvatureIdentity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem two_pi_mul_abs_torusVector_inr_le [Fact FieldEquationsCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities]
    {t₀ t' τ M E : ℝ} {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (ht0 : 1 ≤ t₀) (ht' : 2 < t') (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hc : WeightedConfiguration τ y c) (hint : IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane) (hM : ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤ M)
    (hEi : IntegrableOn (fun z => Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z) puncturedPlane)
    (hE : ∫ z in puncturedPlane, Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z ≤ E) (b : Fin 2) :
    2 * Real.pi * |torusVector y (.inr b)| ≤ (M + doubletCouplings t₀ t' (.inr b) * E) / 2 := by
  obtain ⟨-, hchiP, -, -, -, hmz, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨hsmooth, -, -, -, hzz⟩ := hmz τ hτ
  obtain ⟨-, -, -, -, -, hcref, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨hcrefS, -, hcrefZ⟩ := hcref τ hτ y
  set m := warpedMetric τ with hm
  set α : GaugeAlgebraBasisIndex 2 2 := .inr b with hα
  set v := c - referenceConfiguration τ y with hv
  have hvW : WeightedVariation τ v := hc
  have hcv : c = referenceConfiguration τ y + v := by rw [hv]; abel
  have hcS : ContDiffOn ℝ ∞ c puncturedPlane := by rw [hcv]; exact hcrefS.add hvW.contDiffOn
  set tα := doubletCouplings t₀ t' (.inr b : GaugeFactor 2 2) with htα
  have htα0 : 0 < tα := doubletCouplings_pos ht0 ht' _
  set aT : ℂ → ℝ := fun z => potentialRe m c z α with haT
  set aH : ℂ → ℝ := fun z => potentialIm m c z α with haH
  have hT : ContDiffOn ℝ ∞ aT puncturedPlane := by
    have : aT = fun z => Real.exp (m.logConformalFactor z) * connectionCoord 0 α (c z) := by funext z; exact potentialRe_apply m c z α
    rw [this]; exact contDiffOn_exp_mul_connectionCoord hsmooth hcS 0 α
  have hH : ContDiffOn ℝ ∞ aH puncturedPlane := by
    have : aH = fun z => Real.exp (m.logConformalFactor z) * connectionCoord 2 α (c z) := by funext z; exact potentialIm_apply m c z α
    rw [this]; exact contDiffOn_exp_mul_connectionCoord hsmooth hcS 2 α
  have hTs : ∀ z, aT z = potentialRe m (referenceConfiguration τ y) z α + Real.exp (m.logConformalFactor z) * (v z).fst 0 α := by
    intro z; simp only [haT]; rw [hcv, potentialRe_add]; simp [potentialRe_apply, connectionCoord_apply]
  have hHs : ∀ z, aH z = potentialIm m (referenceConfiguration τ y) z α + Real.exp (m.logConformalFactor z) * (v z).fst 2 α := by
    intro z; simp only [haH]; rw [hcv, potentialIm_add]; simp [potentialIm_apply, connectionCoord_apply]
  obtain ⟨C0, hC0⟩ := hvW.exists_weightedBounds 0
  set Ct := 2 * max C0 0 with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  have htip : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      |aT z - z.im / ‖z‖ ^ 2 * torusVector y α| + |aH z + z.re / ‖z‖ ^ 2 * torusVector y α| ≤
        Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖ := by
    intro z hz h12
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨-, -, hchi1, -⟩ := hchiP z
    obtain ⟨-, -, he, -⟩ := hzz z
    have hexp := he hz h12
    obtain ⟨-, -, hAt, hAh, -⟩ := hcrefZ z (mem_puncturedPlane hz)
    have hA := hC0.base_bound_near_origin z hz (by linarith)
    simp only [iteratedFDerivNorm, pow_zero, one_mul, norm_iteratedFDeriv_zero] at hA
    have hv0 : |(v z).fst 0 α| ≤ max C0 0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ) := by
      calc |(v z).fst 0 α| = ‖(v z).fst 0 α‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(v z).fst 0‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖((v z).fst 0, (v z).fst 2)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        _ ≤ C0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ) := hA
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have hv2 : |(v z).fst 2 α| ≤ max C0 0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ) := by
      calc |(v z).fst 2 α| = ‖(v z).fst 2 α‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(v z).fst 2‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖((v z).fst 0, (v z).fst 2)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        _ ≤ C0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ) := hA
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have e1 : aT z - z.im / ‖z‖ ^ 2 * torusVector y α = Real.exp (m.logConformalFactor z) * (v z).fst 0 α := by
      rw [hTs, hAt, hchi1 h12]; simp
    have e2 : aH z + z.re / ‖z‖ ^ 2 * torusVector y α = Real.exp (m.logConformalFactor z) * (v z).fst 2 α := by
      rw [hHs, hAh, hchi1 h12]; simp
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp]
    have k := rpow_sub_one_mul_rpow_eq_div (k := coneExponent τ) (C := max C0 0) hn
    have hp : 0 ≤ ‖z‖ ^ (coneExponent τ - 1) := by positivity
    calc ‖z‖ ^ (coneExponent τ - 1) * |(v z).fst 0 α| + ‖z‖ ^ (coneExponent τ - 1) * |(v z).fst 2 α|
        ≤ ‖z‖ ^ (coneExponent τ - 1) * (max C0 0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ)) +
          ‖z‖ ^ (coneExponent τ - 1) * (max C0 0 * ‖z‖ ^ (1 / 10 + 0 - coneExponent τ)) := by gcongr
      _ = Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖ := by rw [k, hCt]; ring
  have hS : MeasurableSet {z : ℂ | 1 ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  have hSO : {z : ℂ | 1 ≤ ‖z‖} ⊆ puncturedPlane := fun z (hz : 1 ≤ ‖z‖) =>
    mem_puncturedPlane (by intro h; rw [h, norm_zero] at hz; linarith)
  have hfarT : ∀ z : ℂ, 1 ≤ ‖z‖ → |aT z| + |aH z| ≤ 2 * ‖v z‖ := by
    intro z hz
    obtain ⟨-, -, -, hchi0, -⟩ := hchiP z
    obtain ⟨hσ, -, -⟩ := (hzz z).1 hz
    obtain ⟨-, -, hAt, hAh, -⟩ := hcrefZ z (hSO hz)
    rw [hTs, hHs, hAt, hAh, hchi0 hz, hσ]
    have h0 := abs_fst_apply_le_norm 0 α (v z)
    have h2 := abs_fst_apply_le_norm 2 α (v z)
    simp only [zero_mul, zero_div, zero_smul, neg_zero, Real.exp_zero, one_mul, PiLp.zero_apply, zero_add]
    linarith
  have hW1 : ∀ z : ℂ, 0 < coshWeight z := fun z => mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hfarI1 : IntegrableOn (fun z => coshWeight z * ‖v z‖ ^ 2) {z : ℂ | 1 ≤ ‖z‖} := by
    have := hC0.bound_away_from_origin.1.mono_set (fun z (hz : 1 ≤ ‖z‖) => (show (1 / 2 : ℝ) ≤ ‖z‖ by linarith))
    refine this.congr_fun (fun z _ => ?_) hS
    simp [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
  have hfarI2 : IntegrableOn (fun z => 1 / coshWeight z) {z : ℂ | 1 ≤ ‖z‖} := by
    refine (hEi.mono_set hSO).congr_fun (fun z (hz : 1 ≤ ‖z‖) => ?_) hS
    obtain ⟨hσ, hP, hQ⟩ := (hzz z).1 hz
    simp [WarpedMetric.fiberWarpProduct, hσ, hP, hQ, coshWeight]
  have hfar : IntegrableOn (fun z => |aT z| + |aH z|) {z : ℂ | 1 ≤ ‖z‖} := by
    refine Integrable.mono' (hfarI1.add hfarI2) ?_ ?_
    · exact (((hT.continuousOn.abs).add hH.continuousOn.abs).mono hSO).aestronglyMeasurable hS
    · refine ae_restrict_of_forall_mem hS (fun z (hz : 1 ≤ ‖z‖) => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (hfarT z hz).trans (two_mul_le_mul_sq_add_inv (hW1 z))
  set g : ℂ → ℝ := fun z => (defectVolumeDensity t₀ t' τ c z + tα * (Real.exp (2 * m.logConformalFactor z) / m.fiberWarpProduct z)) / 2 with hg
  have hgI : IntegrableOn g puncturedPlane := (hint.add (hEi.const_mul tα)).div_const 2
  have hgB : ∫ z in puncturedPlane, g z ≤ (M + tα * E) / 2 := by
    simp only [hg]
    rw [integral_div, integral_add hint (hEi.const_mul tα), integral_const_mul]
    have := mul_le_mul_of_nonneg_left hE htα0.le
    linarith
  have hF : ∀ z ∈ puncturedPlane, |derivAlongReal aH z - derivAlongImag aT z| ≤ g z := by
    intro z hz
    have hdc : DifferentiableAt ℝ c z := (hcS.differentiableOn (by simp)).differentiableAt (puncturedPlane_mem_nhds hz)
    obtain ⟨-, -, -, -, -, hfM, -⟩ := (Fact.out : FieldEquationsCoordFormulas) m puncturedPlane hsmooth (doubletCouplings t₀ t') c z hz hdc
    have hfα := congrArg (fun ξ : GaugeAlgebra => ξ α) hfM
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hα, bracket_apply_inr, mul_zero, sub_zero] at hfα
    have hth := derivAlongReal_sub_derivAlongImag_eq_curvatureReIm_inr hsmooth hcS b hz
    set f := antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 α with hf
    have hF' : derivAlongReal aH z - derivAlongImag aT z = Real.exp (2 * m.logConformalFactor z) * f := by
      rw [hth, ← hfα]
    have hWp : 0 < m.fiberWarpProduct z := mul_pos (hsmooth.fiberWarps_pos z hz).1 (hsmooth.fiberWarps_pos z hz).2
    have hd : f ^ 2 / tα ≤ planarDefectDensity t₀ t' m c z := sq_antiSelfDualFieldStrength_div_le_defectDensity ht0 ht' m c z α
    rw [hF', abs_mul, abs_of_pos (Real.exp_pos _)]
    have ha := abs_le_half_weighted_sq_add_div (a := f) hWp htα0
    have hvol : Real.exp (2 * m.logConformalFactor z) * (m.fiberWarpProduct z * f ^ 2 / tα) ≤
        planarDefectDensity t₀ t' m c z * (Real.exp (2 * m.logConformalFactor z) * m.fiberWarpProduct z) := by
      calc Real.exp (2 * m.logConformalFactor z) * (m.fiberWarpProduct z * f ^ 2 / tα) = (Real.exp (2 * m.logConformalFactor z) * m.fiberWarpProduct z) * (f ^ 2 / tα) := by
            ring
        _ ≤ (Real.exp (2 * m.logConformalFactor z) * m.fiberWarpProduct z) * planarDefectDensity t₀ t' m c z := by gcongr
        _ = _ := by ring
    have hexp : 0 ≤ Real.exp (2 * m.logConformalFactor z) := (Real.exp_pos _).le
    simp only [hg, defectVolumeDensity, WarpedMetric.volumeDensity]
    calc Real.exp (2 * m.logConformalFactor z) * |f| ≤ Real.exp (2 * m.logConformalFactor z) * ((m.fiberWarpProduct z * f ^ 2 / tα + tα / m.fiberWarpProduct z) / 2) := by
          gcongr
      _ = (Real.exp (2 * m.logConformalFactor z) * (m.fiberWarpProduct z * f ^ 2 / tα) + tα * (Real.exp (2 * m.logConformalFactor z) / m.fiberWarpProduct z)) / 2 := by ring
      _ ≤ _ := by linarith
  exact two_pi_mul_abs_flux_le hCt0 hT hH htip hfar hgI hgB hF

end FluxCutoffIntegration
end MonopoleEquations
