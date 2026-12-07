import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.RadialAndCylinderGauges.CutoffFieldEstimate
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations AnnularCutoffEstimates

theorem seedKernelTrivial [Fact SeedLinearizationCoercive] [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] : SeedKernelTrivial := by
  intro t₀ t' h1 h2 v hv hker hbd hfar z0 hz0
  obtain ⟨μ, hμ, hcoer⟩ := (Fact.out : SeedLinearizationCoercive) t₀ t' h1 h2
  have hsd : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  have hL : LinearizationCoordFormulas := Fact.out
  obtain ⟨Cv, hCv⟩ := hbd
  obtain ⟨CF, hF1, -⟩ := hfar
  have hI : IntegrableOn (fun z => ‖v z‖ ^ 2 * coshWeight z) {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    refine hF1.congr_fun (fun z _ => ?_) (measurableSet_le measurable_const measurable_norm)
    simp [iteratedFDerivNorm, norm_iteratedFDeriv_zero, mul_comm]
  obtain ⟨C, -, hC⟩ := exists_bound_abs_deriv_smoothStepDown
  by_contra hne
  have hz0' : z0 ≠ 0 := hz0
  set c0 := ‖v z0‖ / 2 with hc0
  have hc0p : 0 < c0 := by have := norm_pos_iff.2 hne; positivity
  have hcont : ContinuousAt v z0 :=
    hv.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hz0')
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousAt_iff.1 hcont c0 hc0p
  set r0 := ‖z0‖ with hr0d
  have hr0 : 0 < r0 := norm_pos_iff.2 hz0'
  set δ' := min δ (r0 / 2) with hδ'd
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hball : ∀ z ∈ ball z0 δ', r0 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r0 + r0 / 2 ∧ c0 ≤ ‖v z‖ := by
    intro z hz
    have hd : dist z z0 < δ' := hz
    have hd1 : dist z z0 < δ := lt_of_lt_of_le hd (min_le_left _ _)
    have hd2 : dist z z0 < r0 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
    rw [dist_eq_norm] at hd2
    have e1 := norm_sub_norm_le z0 z
    have e2 := norm_sub_norm_le z z0
    rw [norm_sub_rev] at e1
    have hv1 := hδv hd1
    rw [dist_eq_norm] at hv1
    have e3 := norm_sub_norm_le (v z0) (v z)
    rw [norm_sub_rev] at e3
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 1 (max (-Real.log (r0 / 2)) (r0 + r0 / 2)))
  have hvol_pos : 0 < volume.real (ball z0 δ') := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z0 hδ').ne' measure_ball_lt_top.ne
  have hpos : 0 < μ * (c0 ^ 2 * volume.real (ball z0 δ')) := by positivity
  have hT : Tendsto (fun n : ℕ => ∫ z in {z : ℂ | (n : ℝ) ≤ ‖z‖}, ‖v z‖ ^ 2 * coshWeight z) atTop (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z => ‖v z‖ ^ 2 * coshWeight z)
      (s := fun n : ℕ => {z : ℂ | (n : ℝ) ≤ ‖z‖})
      (fun n => measurableSet_le measurable_const measurable_norm)
      (fun a b hab z hz => show ((a : ℕ) : ℝ) ≤ ‖z‖ from le_trans (Nat.cast_le.2 hab) (show ((b : ℕ) : ℝ) ≤ ‖z‖ from hz))
      ⟨1, hI.mono_set fun z hz => le_trans (by norm_num) (show ((1 : ℕ) : ℝ) ≤ ‖z‖ from hz)⟩
    have e : (⋂ n : ℕ, {z : ℂ | (n : ℝ) ≤ ‖z‖}) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt _
    rwa [e, setIntegral_empty] at this
  have hF : Tendsto (fun n : ℕ => 4 * symbolBoundConstant * C ^ 2 * (Cv ^ 2 * Real.cosh 1 ^ 2 *
      (2 * volume.real (ball (0 : ℂ) 1) / (n : ℝ)) + ∫ z in {z : ℂ | (n : ℝ) ≤ ‖z‖}, ‖v z‖ ^ 2 * coshWeight z))
      atTop (𝓝 0) := by
    have := (((tendsto_const_div_atTop_nhds_zero_nat (2 * volume.real (ball (0 : ℂ) 1))).const_mul
      (Cv ^ 2 * Real.cosh 1 ^ 2)).add hT).const_mul (4 * symbolBoundConstant * C ^ 2)
    simpa using this
  obtain ⟨N, hNlt, hNge⟩ := ((hF.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop N0)).exists
  have hNr : (N0 : ℝ) ≤ N := Nat.cast_le.2 hNge
  have hm1 := lt_of_le_of_lt (le_max_left _ _) hN0
  have hm2 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hm3 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hexp : Real.exp (-(N : ℝ)) ≤ r0 / 2 := by
    rw [← Real.exp_log (by positivity : 0 < r0 / 2)]; exact Real.exp_le_exp.2 (by linarith)
  have hlow : c0 ^ 2 * volume.real (ball z0 δ') ≤ ∫ z, ‖cutoffField N v z‖ ^ 2 * coshWeight z := by
    have hint := integrable_norm_cutoffField_sq_mul_coshWeight hNp hv
    refine le_trans ?_ (setIntegral_le_integral (s := ball z0 δ') hint
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (coshWeight_nonneg z)))
    refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne (fun z hz => ?_)
      hint.integrableOn
    obtain ⟨a1, a2, a3⟩ := hball z hz
    have hb : annularCutoff N z = 1 := annularCutoff_eq_one_of_mem_annulus hNp (le_trans hexp a1) (by linarith)
    simp only [cutoffField, hb, one_smul]
    have := one_le_coshWeight z
    have : c0 ^ 2 ≤ ‖v z‖ ^ 2 := pow_le_pow_left₀ hc0p.le a3 2
    nlinarith [sq_nonneg (‖v z‖)]
  have hup := integral_linearizedEquations_cutoffField_le hL hsd (doubletCouplings t₀ t') hv hker hCv hI hC hN1
  have hco := hcoer (cutoffField N v) (contDiff_cutoffField hNp hv) (hasCompactSupport_cutoffField v)
  have : μ * (c0 ^ 2 * volume.real (ball z0 δ')) ≤ μ * ∫ z, ‖cutoffField N v z‖ ^ 2 * coshWeight z :=
    mul_le_mul_of_nonneg_left hlow hμ.le
  linarith

instance instFactSeedKernelTrivial [Fact SeedLinearizationCoercive] [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] :
    Fact SeedKernelTrivial := ⟨seedKernelTrivial⟩

end MonopoleEquations
