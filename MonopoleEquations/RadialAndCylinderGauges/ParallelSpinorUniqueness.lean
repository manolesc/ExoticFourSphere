import MonopoleEquations.RadialAndCylinderGauges.ParallelSpinorRadialGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace ParallelSpinorGauge
open PlanarFieldEquations

private theorem continuousSMul_fieldStrength : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul

attribute [local instance] continuousSMul_fieldStrength

theorem eq_zero_of_gaugeAction_eq_zero [Fact FreeActionNearOrbit] (θ : ℝ) {v : MatterSpace} (hv : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) v = basePointSpinor) (ξ : GaugeAlgebra)
    (h : infinitesimalRepresentation ξ v = 0) : ξ = 0 := by
  obtain ⟨δ, hδ, hN⟩ := (Fact.out : FreeActionNearOrbit)
  have hΦ : infinitesimalRepresentation ξ basePointSpinor = 0 := by rw [← hv, gaugeAction_quaternionMul, h, map_zero]
  have hnear : NearBasePointOrbit δ basePointSpinor := ⟨1, one_mem _, by simp [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, hδ]⟩
  have := (hN basePointSpinor hnear).2 ξ
  rw [hΦ, norm_zero] at this
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hδ) (norm_nonneg _))

theorem eq_of_gaugeAction_eq [Fact FreeActionNearOrbit] (θ : ℝ) {v : MatterSpace} (hv : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) v = basePointSpinor) {ξ η : GaugeAlgebra}
    (h : infinitesimalRepresentation ξ v = infinitesimalRepresentation η v) : ξ = η :=
  sub_eq_zero.1 (eq_zero_of_gaugeAction_eq_zero θ hv _ (by rw [map_sub, ContinuousLinearMap.sub_apply, h, sub_self]))

theorem fieldSpace_ext {x y : FieldSpace} (h0 : ∀ i, x.fst i = y.fst i) (h1 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h0) h1)

theorem eq_of_defectDensity_eq_zero_of_spinorPlaneFrame_eq [Fact FieldEquationsCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] [Fact FreeActionNearOrbit] {t₀ t' : ℝ} (h0 : 1 ≤ t₀)
    (h1 : 2 < t') {d e : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e)
    (hzd : ∀ w, planarDefectDensity t₀ t' (cylinderMetric 1) d w = 0) (hze : ∀ w, planarDefectDensity t₀ t' (cylinderMetric 1) e w = 0)
    (hpd : ∀ w, spinorPlaneFrame d w = basePointSpinor) (hpe : ∀ w, spinorPlaneFrame e w = basePointSpinor) : d = e := by
  have hpp : spinorField e = spinorField d := funext fun w => quaternionMul_quaternionExpJ_cancel (w.im / 2) ((hpe w).trans (hpd w).symm)
  funext w
  have hv : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField d w) = basePointSpinor := hpd w
  have Ed := (Fact.out : FieldEquationsCoordFormulas) (cylinderMetric 1) Set.univ cylinderMetric_one_isSmoothPositiveOn_univ (doubletCouplings t₀ t') d w trivial
    (hd.differentiable (by simp) w)
  have Ee := (Fact.out : FieldEquationsCoordFormulas) (cylinderMetric 1) Set.univ cylinderMetric_one_isSmoothPositiveOn_univ (doubletCouplings t₀ t') e w trivial
    (he.differentiable (by simp) w)
  have hp : DifferentiableAt ℝ (spinorField d) w := (contDiff_spinorField hd).differentiable (by simp) w
  obtain ⟨-, d0, d2, d1, d3⟩ := Ed.2.2.2.2.2.2.2 (spinorField d) hp
  obtain ⟨-, e0, e2, e1, e3⟩ := Ee.2.2.2.2.2.2.2 (spinorField d) hp
  have nd := spinorCovariantDeriv_eq_zero_of_defectDensity_eq_zero h0 h1 (cylinderMetric 1) d w (hzd w)
  have ne := spinorCovariantDeriv_eq_zero_of_defectDensity_eq_zero h0 h1 (cylinderMetric 1) e w (hze w)
  rw [hpp] at ne
  rw [nd] at d0 d2 d1 d3
  rw [ne] at e0 e2 e1 e3
  simp only [PiLp.zero_apply, smul_zero] at d0 d2 d1 d3 e0 e2 e1 e3
  unfold matterCovDerivRe at d0 e0
  unfold matterCovDerivIm at d2 e2
  have hA : potentialRe (cylinderMetric 1) d w = potentialRe (cylinderMetric 1) e w := eq_of_gaugeAction_eq _ hv
    (add_left_cancel ((sub_eq_zero.1 d0.symm).trans (sub_eq_zero.1 e0.symm).symm))
  have hB : potentialIm (cylinderMetric 1) d w = potentialIm (cylinderMetric 1) e w := eq_of_gaugeAction_eq _ hv
    (add_left_cancel ((eq_neg_of_add_eq_zero_left d2.symm).trans (eq_neg_of_add_eq_zero_left e2.symm).symm))
  have h1' : firstFiberPotential d w = firstFiberPotential e w := eq_of_gaugeAction_eq _ hv (add_right_cancel (d1.symm.trans e1))
  have h3' : secondFiberPotential d w = secondFiberPotential e w := eq_of_gaugeAction_eq _ hv (add_right_cancel (d3.symm.trans e3))
  have inj := smul_right_injective GaugeAlgebra (Real.exp_pos ((cylinderMetric 1).logConformalFactor w)).ne'
  refine fieldSpace_ext (fun i => ?_) (congrFun hpp w).symm
  fin_cases i
  · exact inj hA
  · exact h1'
  · exact inj hB
  · exact h3'

end ParallelSpinorGauge
end MonopoleEquations
