import MonopoleEquations.RadialAndCylinderGauges.ParallelSpinorQuaternionFormulas
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace ParallelSpinorGauge
open PlanarFieldEquations

theorem derivAlong_spinorField_of_defectDensity_eq_zero [Fact FieldEquationsCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t')
    {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) {w : ℂ} (hz : planarDefectDensity t₀ t' (cylinderMetric 1) d w = 0) :
    derivAlongReal (spinorField d) w = -infinitesimalRepresentation (potentialRe (cylinderMetric 1) d w) (spinorField d w) ∧
      derivAlongImag (spinorField d) w = -infinitesimalRepresentation (potentialIm (cylinderMetric 1) d w) (spinorField d w) - (1 / 2 : ℝ) • imaginaryUnitAction 1 (spinorField d w) := by
  haveI : ContinuousSMul ℝ FieldSpace := by
    first
    | exact IsBoundedSMul.continuousSMul
    | infer_instance
  have E := (Fact.out : FieldEquationsCoordFormulas) (cylinderMetric 1) Set.univ cylinderMetric_one_isSmoothPositiveOn_univ (doubletCouplings t₀ t') d w trivial
    (hd.differentiable (by simp) w)
  have hp : DifferentiableAt ℝ (spinorField d) w := (contDiff_spinorField hd).differentiable (by simp) w
  obtain ⟨-, n0, n2, -, -⟩ := E.2.2.2.2.2.2.2 (spinorField d) hp
  have hn := spinorCovariantDeriv_eq_zero_of_defectDensity_eq_zero h0 h1 (cylinderMetric 1) d w hz
  obtain ⟨s1, s2⟩ := derivAlong_logConformalFactor_cylinderMetric_one w
  rw [hn] at n0 n2
  simp only [PiLp.zero_apply, smul_zero, s1, s2, zero_div, zero_smul, sub_zero] at n0 n2
  unfold matterCovDerivRe at n0
  unfold matterCovDerivIm at n2
  constructor
  · rw [eq_neg_iff_add_eq_zero]; exact n0.symm
  · rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_right_comm]; exact n2.symm

theorem spinorPlaneFrame_eq_spinorPlaneFrame_zero_of_radialGauge [Fact FieldEquationsCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t')
    {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) (hz : ∀ w, planarDefectDensity t₀ t' (cylinderMetric 1) d w = 0)
    (hr : ∀ z : ℂ, z.re • potentialRe (cylinderMetric 1) d z + z.im • potentialIm (cylinderMetric 1) d z = 0) (w : ℂ) : spinorPlaneFrame d w = spinorPlaneFrame d 0 := by
  haveI : ContinuousSMul ℝ FieldSpace := by
    first
    | exact IsBoundedSMul.continuousSMul
    | infer_instance
  have hR : ∀ s : ℝ, w.re • potentialRe (cylinderMetric 1) d (s • w) + w.im • potentialIm (cylinderMetric 1) d (s • w) = 0 := by
    have hc : Continuous fun s : ℝ => w.re • potentialRe (cylinderMetric 1) d (s • w) + w.im • potentialIm (cylinderMetric 1) d (s • w) := by
      have hl : Continuous fun s : ℝ => s • w := continuous_id.smul continuous_const
      exact ((continuous_const : Continuous fun _ : ℝ => w.re).smul ((contDiff_potentialRe_and_potentialIm hd).1.continuous.comp hl)).add
        ((continuous_const : Continuous fun _ : ℝ => w.im).smul ((contDiff_potentialRe_and_potentialIm hd).2.continuous.comp hl))
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc continuous_const (fun s hs => by
      have hs' : s ≠ 0 := hs
      have h := hr (s • w)
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h
      rw [mul_smul, mul_smul, ← smul_add] at h
      exact (smul_eq_zero.1 h).resolve_left hs')
    exact fun s => congrFun this s
  let p := spinorField d
  have hp : ContDiff ℝ ∞ p := contDiff_spinorField hd
  have hP : ∀ s : ℝ, fderiv ℝ p (s • w) w = -((w.im / 2 : ℝ) • imaginaryUnitAction 1 (p (s • w))) := by
    intro s
    obtain ⟨e0, e2⟩ := derivAlong_spinorField_of_defectDensity_eq_zero h0 h1 hd (hz (s • w))
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have : fderiv ℝ p (s • w) w = w.re • derivAlongReal p (s • w) + w.im • derivAlongImag p (s • w) := by
      have e := congrArg (fderiv ℝ p (s • w)) hw
      rw [map_add, map_smul, map_smul] at e
      exact e
    rw [this, e0, e2]
    have hRs := congrArg (fun ξ => infinitesimalRepresentation ξ (spinorField d (s • w))) (hR s)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_zero, ContinuousLinearMap.zero_apply] at hRs
    have e : w.re • -(infinitesimalRepresentation (potentialRe (cylinderMetric 1) d (s • w))) (spinorField d (s • w)) +
        w.im • (-(infinitesimalRepresentation (potentialIm (cylinderMetric 1) d (s • w))) (spinorField d (s • w)) - (1 / 2 : ℝ) • imaginaryUnitAction 1 (spinorField d (s • w))) =
        -(w.re • (infinitesimalRepresentation (potentialRe (cylinderMetric 1) d (s • w))) (spinorField d (s • w)) + w.im • (infinitesimalRepresentation (potentialIm (cylinderMetric 1) d (s • w))) (spinorField d (s • w)))
          - (w.im / 2 : ℝ) • imaginaryUnitAction 1 (spinorField d (s • w)) := by module
    rw [e, hRs, neg_zero, zero_sub]
  let γ : ℝ → MatterSpace := fun s => Real.cos (s * w.im / 2) • p (s • w) + Real.sin (s * w.im / 2) • imaginaryUnitAction 1 (p (s • w))
  have hγ : ∀ s : ℝ, spinorPlaneFrame d (s • w) = γ s := by
    intro s
    simp only [γ, p, spinorPlaneFrame, quaternionMul_quaternionExpJ, Complex.smul_im, smul_eq_mul]
  have hder : ∀ s : ℝ, HasDerivAt γ 0 s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => s • w) w s := by
      simpa using (hasDerivAt_id s).smul_const w
    have hps : HasDerivAt (fun s : ℝ => p (s • w)) (fderiv ℝ p (s • w) w) s := by
      have h := ((hp.differentiable (by simp) (s • w)).hasFDerivAt).comp_hasDerivAt s hl
      exact h
    have hIps : HasDerivAt (fun s : ℝ => imaginaryUnitAction 1 (p (s • w))) (imaginaryUnitAction 1 (fderiv ℝ p (s • w) w)) s :=
      (imaginaryUnitAction 1).hasFDerivAt.comp_hasDerivAt s hps
    have hθ : HasDerivAt (fun s : ℝ => s * w.im / 2) (w.im / 2) s := by
      simpa using ((hasDerivAt_id s).mul_const w.im).div_const 2
    have H := (hθ.cos.smul hps).add (hθ.sin.smul hIps)
    refine H.congr_deriv ?_
    rw [hP s, map_neg, map_smul, imaginaryUnitAction_imaginaryUnitAction]
    module
  have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) 1 0
  have h1' := hγ 1
  have h0' := hγ 0
  simp only [one_smul, zero_smul] at h1' h0'
  rw [h1', h0', hconst]

end ParallelSpinorGauge
end MonopoleEquations
