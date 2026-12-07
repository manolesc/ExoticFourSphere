import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
open scoped Topology
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolarCoordIntegral
open WeightedPuncturedPlane ModelDeformationComplex

theorem polarPoint_eq_polarCoord_symm (r θ : ℝ) : polarPoint r θ = Complex.polarCoord.symm (r, θ) := by
  rw [Complex.polarCoord_symm_apply, polarPoint, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [polarPoint_eq_polarCoord_symm, Complex.norm_polarCoord_symm]; exact abs_of_nonneg hr

theorem polarPoint_mem_puncturedPlane {r : ℝ} (hr : 0 < r) (θ : ℝ) : polarPoint r θ ∈ originComplement := by
  intro h
  have h0 : polarPoint r θ = 0 := h
  have := norm_polarPoint hr.le θ
  rw [h0, norm_zero] at this
  exact hr.ne this

theorem polarPoint_sub_pi (r θ : ℝ) : polarPoint r (θ - Real.pi) = -polarPoint r θ := by
  simp only [polarPoint]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  unfold polarPoint; fun_prop

end PolarCoordIntegral
end MonopoleEquations

namespace MonopoleEquations
namespace PolarCoordIntegral
open WeightedPuncturedPlane ModelDeformationComplex

theorem continuousOn_integral_polarPoint {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) :
    ContinuousOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun p : (Ioi (0 : ℝ)) × ℝ => f (polarPoint p.1 p.2)) := by
    refine hf.comp_continuous ?_ ?_
    · exact continuous_polarPoint.comp (continuous_subtype_val.prodMap continuous_id)
    · intro p; exact polarPoint_mem_puncturedPlane p.1.2 p.2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (r : Ioi (0 : ℝ)) θ => f (polarPoint r θ)) h 0 Real.pi

theorem integral_mul_polarPoint_eq_two_mul_of_even {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) (hev : ∀ z, f (-z) = f z) {r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-Real.pi) Real.pi, r * f (polarPoint r θ) = 2 * (r * ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)) := by
  have hc : Continuous (fun θ : ℝ => f (polarPoint r θ)) :=
    hf.comp_continuous (continuous_polarPoint.comp (continuous_const.prodMk continuous_id)) (fun θ => polarPoint_mem_puncturedPlane hr θ)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have h2 : ∫ θ in (-Real.pi)..0, f (polarPoint r θ) = ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ) := by
    have := intervalIntegral.integral_comp_sub_right (fun θ => f (polarPoint r θ)) (a := 0) (b := Real.pi) Real.pi
    simp only [zero_sub, sub_self] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [polarPoint_sub_pi, hev]
  rw [h2]; ring

theorem integrableOn_mul_polarPoint {f : ℂ → ℝ} (hf : ContinuousOn f originComplement) {R : ℝ}
    (hint : IntegrableOn f (Metric.ball 0 R)) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (polarPoint p.1 p.2)) (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) := by
  set S : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi with hSdef
  have hmeasS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hg : Integrable ((Metric.ball (0 : ℂ) R).indicator f) := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hint
  have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * f (polarPoint p.1 p.2)) S :=
    continuous_fst.continuousOn.mul (hf.comp continuous_polarPoint.continuousOn fun p hp => polarPoint_mem_puncturedPlane hp.1.1 _)
  refine ⟨hcont.aestronglyMeasurable hmeasS, ?_⟩
  have hl := Complex.lintegral_comp_polarCoord_symm (fun z => ‖(Metric.ball (0 : ℂ) R).indicator f z‖ₑ)
  have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • ‖(Metric.ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p)‖ₑ =
      S.indicator (fun p : ℝ × ℝ => ‖p.1 * f (polarPoint p.1 p.2)‖ₑ) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    rw [← polarPoint_eq_polarCoord_symm]
    by_cases hR : p.1 < R
    · have hpS : p ∈ S := ⟨⟨hp1, hR⟩, hp.2⟩
      have hb : polarPoint p.1 p.2 ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_polarPoint hp1.le]; exact hR
      rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hb, enorm_mul, Real.enorm_eq_ofReal hp1.le,
        smul_eq_mul]
    · have hpS : p ∉ S := fun h => hR h.1.2
      have hb : polarPoint p.1 p.2 ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_polarPoint hp1.le]; exact hR
      rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hb, enorm_zero, smul_zero]
  have h1 : ∫⁻ p in S, ‖p.1 * f (polarPoint p.1 p.2)‖ₑ = ∫⁻ z, ‖(Metric.ball (0 : ℂ) R).indicator f z‖ₑ := by
    rw [← hl, setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
      lintegral_indicator hmeasS, Measure.restrict_restrict hmeasS, Set.inter_eq_left.2 hST]
  rw [HasFiniteIntegral, h1]
  exact hg.2

theorem integral_ball_eq_integral_polarPoint (f : ℂ → ℝ) (R : ℝ) :
    ∫ z in Metric.ball 0 R, f z = ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (polarPoint p.1 p.2) := by
  set S : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi with hSdef
  have hmeasS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hpt : ∀ p ∈ polarCoord.target, p.1 • (Metric.ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p) =
      S.indicator (fun p : ℝ × ℝ => p.1 * f (polarPoint p.1 p.2)) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    rw [← polarPoint_eq_polarCoord_symm]
    by_cases hR : p.1 < R
    · have hpS : p ∈ S := ⟨⟨hp1, hR⟩, hp.2⟩
      have hb : polarPoint p.1 p.2 ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_polarPoint hp1.le]; exact hR
      rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hb, smul_eq_mul]
    · have hpS : p ∉ S := fun h => hR h.1.2
      have hb : polarPoint p.1 p.2 ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_polarPoint hp1.le]; exact hR
      rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hb, smul_zero]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hpt, setIntegral_indicator hmeasS,
    Set.inter_eq_right.2 hST]

end PolarCoordIntegral
open PolarCoordIntegral WeightedPuncturedPlane ModelDeformationComplex

theorem evenPolarIntegral : EvenPolarIntegral := by
  intro f hf hev R hR hint
  have hH := integrableOn_mul_polarPoint hf hint
  have hprod : Integrable (fun p : ℝ × ℝ => p.1 * f (polarPoint p.1 p.2))
      ((volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hH
  have hI := hprod.integral_prod_left
  have hae : (fun r => ∫ θ, (r, θ).1 * f (polarPoint (r, θ).1 (r, θ).2) ∂volume.restrict (Ioo (-Real.pi) Real.pi))
      =ᵐ[volume.restrict (Ioo 0 R)] fun r => 2 * (r * ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr => integral_mul_polarPoint_eq_two_mul_of_even hf hev hr.1
  refine ⟨?_, continuousOn_integral_polarPoint hf, ?_⟩
  · have h2 := (hI.congr hae).const_mul (1 / 2)
    refine h2.congr (Eventually.of_forall fun r => ?_)
    simp only; ring
  · rw [integral_ball_eq_integral_polarPoint f R, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hH),
      integral_congr_ae hae, integral_const_mul]

instance instFactEvenPolarIntegral : Fact EvenPolarIntegral := ⟨evenPolarIntegral⟩

end MonopoleEquations
