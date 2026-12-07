import MonopoleEquations.RadialAndCylinderGauges.InterpolatedGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeInterpolation
open PlanarFieldEquations

theorem iteratedFDerivNorm_eq_zero_of_eventuallyEq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ)
    (h : f =ᶠ[𝓝 z] fun _ => 0) (j : ℕ) : iteratedFDerivNorm j f z = 0 := by
  show ‖iteratedFDeriv ℝ j f z‖ = 0
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]; simp

theorem allDerivsWeightedL2AwayFromOrigin_of_eq_zero_of_norm_gt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (r₀ : ℝ)
    (hr : r₀ < 1 / 2) (hf : ∀ z : ℂ, r₀ < ‖z‖ → f z = 0) : AllDerivsWeightedL2AwayFromOrigin f := by
  intro j
  refine ⟨0, ?_⟩
  have hO : IsOpen {z : ℂ | r₀ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hz : Set.EqOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j f z ^ 2) (fun _ => (0 : ℝ))
      {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    intro z hz
    have hz' : r₀ < ‖z‖ := lt_of_lt_of_le hr hz
    have : iteratedFDerivNorm j f z = 0 := by
      apply iteratedFDerivNorm_eq_zero_of_eventuallyEq_zero
      filter_upwards [hO.mem_nhds hz'] with v hv
      exact hf v hv
    simp [this]
  have hm : MeasurableSet {z : ℂ | 1 / 2 ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  constructor
  · exact (integrableOn_zero).congr_fun (fun z hz' => (hz hz').symm) hm
  · rw [setIntegral_congr_fun hm hz]; simp

end GaugeInterpolation
open GaugeInterpolation PlanarFieldEquations

theorem existsTemporalGaugeNearOrigin [Fact ExistsTemporalGauge] [Fact WeightedVariationCharacterization] [Fact WeightedAlgebraMapProperties] [Fact CylinderCoverProperties] [Fact ScaledDerivBigOIffExpBound]
    [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] : ExistsTemporalGaugeNearOrigin := by
  intro τ hτ y c hc
  obtain ⟨hcsm, hceq, -, -, -, -, -, -, -, -, -, -, -, -, C, hC, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  obtain ⟨hP1, hQ, -, hS, hT, -⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨-, -, -, -, hsmC, hperC⟩ := hQ c
  have hfC : ContDiff ℝ ∞ (toCylinderFrame c) := hsmC hcsm
  have ha : ContDiff ℝ ∞ (potentialRe (cylinderMetric τ) (toCylinderFrame c)) := contDiff_potentialRe_cylinderMetric τ _ hfC
  have hper : ∀ w : ℂ, w.re < -1 → potentialRe (cylinderMetric τ) (toCylinderFrame c) w =
      InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) (potentialRe (cylinderMetric τ) (toCylinderFrame c) (w + ↑Real.pi * Complex.I)) := by
    intro w _
    have h1 := (hperC hceq) w
    have h2 := (hP1 τ hτ w).1
    simp only [potentialRe]
    rw [h1, fieldSymmetryAction_one_one_fst_apply, h2, map_smul]
  obtain ⟨gT, hgT, hgc, ⟨C', hC'⟩, hgper⟩ :=
    (Fact.out : ExistsTemporalGauge) (-2) (-1) (1 / 10) (potentialRe (cylinderMetric τ) (toCylinderFrame c)) C (by norm_num) (by norm_num) ha.contDiffOn hC
  have hgper' := hgper (star imaginaryUnitGauge) (Unitary.star_mem imaginaryUnitGauge_mem_unitary) Real.pi hper
  have hK : ∀ w : ℂ, w.re ≤ -2 → ‖gT w - 1‖ ≤ C' 0 * Real.exp (1 / 10 * w.re) := by
    intro w hw
    have := hC' 0 w hw
    rwa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcen, -⟩ := (Fact.out : ActionKernelProperties)
  have hGi : IsSmoothUnitaryGauge Set.univ (normalizedInterpolatedGauge (C' 0) gT) := normalizedInterpolatedGauge_isSmoothUnitaryGauge hK hgT
  have hGe : ∀ w, normalizedInterpolatedGauge (C' 0) gT w * imaginaryUnitGauge = imaginaryUnitGauge * normalizedInterpolatedGauge (C' 0) gT (w + ↑Real.pi * Complex.I) := normalizedInterpolatedGauge_mul_imaginaryUnitGauge_eq hgper' hcen
  obtain ⟨hgG, hgE, hgL⟩ := hS (normalizedInterpolatedGauge (C' 0) gT) hGi hGe
  have hgexp : (fun w => normalizedInterpolatedGauge (C' 0) gT (Complex.log (Complex.exp w))) = normalizedInterpolatedGauge (C' 0) gT := funext hgL
  have hO : ∀ s : ℝ, IsOpen {v : ℂ | v.re < s} := fun s => isOpen_lt Complex.continuous_re continuous_const
  have hs2 := transitionPoint_le_neg_ten (C' 0)
  refine ⟨fun z => normalizedInterpolatedGauge (C' 0) gT (Complex.log z), ⟨?_, hgG.mem_unitary⟩, ?_, transitionPoint (C' 0) - 1 / 2, ?_⟩
  · refine ((Fact.out : WeightedAlgebraMapProperties) y).2.2 1 _ hgG.contDiffOn hgE ?_ ?_
    · refine ⟨Real.exp (transitionPoint (C' 0) - 1), Real.exp_pos _, ?_⟩
      have hsm : ContDiffOn ℝ ∞ (fun z => normalizedInterpolatedGauge (C' 0) gT (Complex.log z) - 1)
          (puncturedDisc (2 * Real.exp (transitionPoint (C' 0) - 1))) :=
        (hgG.contDiffOn.sub contDiffOn_const).mono (fun z hz => hz.2)
      refine ((Fact.out : ScaledDerivBigOIffExpBound) (GaugeAmbientAlgebra 2 2) (1 / 10) _ _ (Real.exp_pos _) hsm).2 ⟨C', ?_⟩
      intro j w hw
      rw [Real.log_exp] at hw
      have hfun : (fun w => normalizedInterpolatedGauge (C' 0) gT (Complex.log (Complex.exp w)) - 1) =ᶠ[𝓝 w] (fun w => gT w - 1) := by
        filter_upwards [(hO _).mem_nhds (show w.re < transitionPoint (C' 0) - 1 / 2 by linarith)] with v hv
        rw [hgL v, normalizedInterpolatedGauge_eq_of_le_transitionPoint_sub hgT hv.le]
      have := hC' j w (by linarith)
      show ‖iteratedFDeriv ℝ j _ w‖ ≤ _
      rwa [(hfun.iteratedFDeriv ℝ j).eq_of_nhds]
    · refine allDerivsWeightedL2AwayFromOrigin_of_eq_zero_of_norm_gt _ (Real.exp (transitionPoint (C' 0))) ?_ ?_
      · calc Real.exp (transitionPoint (C' 0)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
          _ < 1 / 2 := Real.exp_neg_one_lt_half
      · intro z hz
        have hz0 : 0 < ‖z‖ := lt_trans (Real.exp_pos _) hz
        have : transitionPoint (C' 0) ≤ (Complex.log z).re := by
          rw [Complex.log_re]
          exact ((Real.lt_log_iff_exp_lt hz0).2 hz).le
        simp only [normalizedInterpolatedGauge_eq_one_of_transitionPoint_le this, sub_self]
  · intro z hz
    apply normalizedInterpolatedGauge_eq_one_of_transitionPoint_le
    rw [Complex.log_re]
    have := Real.log_nonneg hz
    linarith
  · intro w hw
    rw [hT τ hτ _ c hgG hcsm, hgexp]
    obtain ⟨-, -, -, hAt⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric τ) Set.univ (cylinderMetric_isSmoothPositiveOn_univ τ hτ) (normalizedInterpolatedGauge (C' 0) gT) hGi (toCylinderFrame c)
      hfC.contDiffOn
    rw [(hAt w (Set.mem_univ _)).1]
    have hev : normalizedInterpolatedGauge (C' 0) gT =ᶠ[𝓝 w] gT := by
      filter_upwards [(hO _).mem_nhds hw] with v hv
      exact normalizedInterpolatedGauge_eq_of_le_transitionPoint_sub hgT hv.le
    have := hgc w (by linarith)
    unfold gaugeTransformComponent at this
    unfold derivAlongReal
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact this

instance instFactExistsTemporalGaugeNearOrigin
    [Fact ExistsTemporalGauge] [Fact WeightedVariationCharacterization] [Fact WeightedAlgebraMapProperties] [Fact CylinderCoverProperties] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] :
    Fact ExistsTemporalGaugeNearOrigin := ⟨existsTemporalGaugeNearOrigin⟩

end MonopoleEquations
