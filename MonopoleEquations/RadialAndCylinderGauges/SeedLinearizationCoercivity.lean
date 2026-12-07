import MonopoleEquations.RadialAndCylinderGauges.DeformationOperatorSupport
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace DeformationCoercivity
open PlanarFieldEquations

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem continuous_coshWeight : Continuous coshWeight := by
  show Continuous fun z : ℂ => Real.cosh z.re * Real.cosh z.im
  fun_prop

theorem nearBasePointOrbit_basePointSpinor (δ : ℝ) (hδ : 0 < δ) : NearBasePointOrbit δ basePointSpinor :=
  ⟨1, one_mem _, by rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]; simpa using hδ⟩

end DeformationCoercivity

open DeformationCoercivity PlanarFieldEquations in
theorem seedLinearizationCoercive_of_properties [Fact LinearizationCoordFormulas] [Fact LinearizedCrossTermAndMassBound] [Fact SeedReferenceProperties] [Fact DbarIntegralIdentities] [Fact InterpolatedMetricFamilyProperties] : SeedLinearizationCoercive := by
  intro t₀ t' h₀ h'
  obtain ⟨C, hC⟩ := (Fact.out : LinearizedCrossTermAndMassBound).1 t₀ t' (by linarith) (by linarith)
  obtain ⟨δ, hδ, μ, hμ, hM⟩ := (Fact.out : LinearizedCrossTermAndMassBound).2 t₀ t' (by linarith) (by linarith)
  refine ⟨μ / 2, by positivity, fun v hv hvs => ?_⟩
  have hmz := (Fact.out : InterpolatedMetricFamilyProperties)
  have hm : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := hmz.2.2.1
  have hvol : ∀ z, hyperbolicPlaneProductMetric.volumeDensity z = coshWeight z := fun z => (hmz.2.2.2.2.1 z).2.1
  have hS := (Fact.out : SeedReferenceProperties)
  have hseed : ContDiff ℝ ∞ hyperbolicProductSeed := hS.1
  have hnab : ∀ z, spinorCovariantDeriv hyperbolicPlaneProductMetric hyperbolicProductSeed (spinorField hyperbolicProductSeed) z = 0 := fun z => (hS.2.2.2.2.1 t₀ t' z).2.2.1
  have hΦ : ∀ z, spinorField hyperbolicProductSeed z = basePointSpinor := fun z => rfl
  set t := doubletCouplings t₀ t' with ht
  have htp : ∀ f, 0 < t f := fun f => by linarith [one_half_le_doubletCouplings h₀ h' f]
  set X : ℂ → ℝ := fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * Real.exp (hyperbolicPlaneProductMetric.logConformalFactor y) * linearizedSpinorCurrent hyperbolicProductSeed v 0 y with hX
  set Y : ℂ → ℝ := fun y => hyperbolicPlaneProductMetric.fiberWarpProduct y * Real.exp (hyperbolicPlaneProductMetric.logConformalFactor y) * linearizedSpinorCurrent hyperbolicProductSeed v 2 y with hY
  set H : ℂ → ℝ := fun z => (‖linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2 + ‖gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2) * coshWeight z with hH
  have hpt : ∀ z, μ * (‖v z‖ ^ 2 * coshWeight z) + 4 * (derivAlongReal X z + derivAlongImag Y z) ≤ 2 * H z := by
    intro z
    have hw := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hm t hyperbolicProductSeed v z (Set.mem_univ z) (DeformationCoercivity.differentiableAt_of_contDiff hseed z) (DeformationCoercivity.differentiableAt_of_contDiff hv z)).2.1
    have hn := norm_sq_add_norm_sq_eq_norm_sq_toLp (gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z) (linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z)
    rw [hw] at hn
    set P := deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z
    set Mv := deformationMassPart t (spinorField hyperbolicProductSeed z) (v z)
    have hle := deformationWeightedInner_self_le (one_half_le_doubletCouplings h₀ h') (P + Mv)
    have hadd := deformationWeightedInner_add_self t P Mv
    have hPP := deformationWeightedInner_self_nonneg htp P
    have hMM := hM (spinorField hyperbolicProductSeed z) (by rw [hΦ]; exact nearBasePointOrbit_basePointSpinor δ hδ) (v z)
    have hc := hC hyperbolicPlaneProductMetric Set.univ hm hyperbolicProductSeed v hseed.contDiffOn hv.contDiffOn z (Set.mem_univ z)
    rw [hnab z, norm_zero, mul_zero, zero_mul, zero_mul, hvol z] at hc
    have hc' : 2 * deformationWeightedInner t P Mv * coshWeight z = 4 * (derivAlongReal X z + derivAlongImag Y z) := by
      have := abs_nonpos_iff.mp hc; linarith
    have hW := (coshWeight_pos z).le
    have k1 : deformationWeightedInner t (P + Mv) (P + Mv) * coshWeight z ≤ 2 * ‖P + Mv‖ ^ 2 * coshWeight z := mul_le_mul_of_nonneg_right hle hW
    have k2 : (2 * deformationWeightedInner t P Mv + μ * ‖v z‖ ^ 2) * coshWeight z ≤ deformationWeightedInner t (P + Mv) (P + Mv) * coshWeight z :=
      mul_le_mul_of_nonneg_right (by linarith) hW
    simp only [hH]
    rw [hn]
    nlinarith
  have hvc : Continuous v := hv.continuous
  have iv : Integrable (fun z => ‖v z‖ ^ 2 * coshWeight z) := by
    refine Continuous.integrable_of_hasCompactSupport ((hvc.norm.pow 2).mul continuous_coshWeight) ?_
    exact hvs.mono fun z hz h0 => hz (by simp [h0])
  have hXs : ContDiff ℝ ∞ X := contDiff_warp_mul_exp_mul_linearizedSpinorCurrent hseed hv 0
  have hYs : ContDiff ℝ ∞ Y := contDiff_warp_mul_exp_mul_linearizedSpinorCurrent hseed hv 2
  have hXc : HasCompactSupport X := hasCompactSupport_warp_mul_exp_mul_linearizedSpinorCurrent (c := hyperbolicProductSeed) hvs 0
  have hYc : HasCompactSupport Y := hasCompactSupport_warp_mul_exp_mul_linearizedSpinorCurrent (c := hyperbolicProductSeed) hvs 2
  have hD0 : ∫ z, (derivAlongReal X z + derivAlongImag Y z) = 0 :=
    (Fact.out : DbarIntegralIdentities).1 X Y (hXs.of_le (by simp)) (hYs.of_le (by simp)) hXc hYc
  have iD : Integrable (fun z => derivAlongReal X z + derivAlongImag Y z) :=
    ((continuous_derivAlongReal hXs).add (continuous_derivAlongImag hYs)).integrable_of_hasCompactSupport
      ((hXc.fderiv_apply (𝕜 := ℝ) 1).add (hYc.fderiv_apply (𝕜 := ℝ) Complex.I))
  have hHe : ∀ z, H z = ‖deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z + deformationMassPart t basePointSpinor (v z)‖ ^ 2 * coshWeight z := by
    intro z
    have hw := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hm t hyperbolicProductSeed v z (Set.mem_univ z) (DeformationCoercivity.differentiableAt_of_contDiff hseed z)
      (DeformationCoercivity.differentiableAt_of_contDiff hv z)).2.1
    have hn := norm_sq_add_norm_sq_eq_norm_sq_toLp (gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z) (linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z)
    rw [hw] at hn
    simp only [hH]; rw [hn]; rfl
  have iH : Integrable H := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.congr ?_ (fun z => (hHe z).symm)
      exact (((continuous_deformationFirstOrderPart hm hseed hv).add (continuous_deformationMassPart t basePointSpinor hvc)).norm.pow 2).mul continuous_coshWeight
    · refine hvs.mono' fun z hz => ?_
      by_contra hns
      exact hz (by simp only [hH]; rw [sq_norm_linearized_add_sq_norm_gauge_eq_zero_of_not_mem_tsupport hm t hns, zero_mul])
  have key := integral_mono ((iv.const_mul μ).add (iD.const_mul 4)) (iH.const_mul 2) (fun z => hpt z)
  simp only [Pi.add_apply] at key
  rw [integral_add (iv.const_mul μ) (iD.const_mul 4), integral_const_mul, integral_const_mul,
    integral_const_mul, hD0] at key
  linarith

instance instFactSeedLinearizationCoercive
    [Fact LinearizationCoordFormulas] [Fact LinearizedCrossTermAndMassBound] [Fact SeedReferenceProperties] [Fact DbarIntegralIdentities] [Fact InterpolatedMetricFamilyProperties] : Fact SeedLinearizationCoercive :=
  ⟨seedLinearizationCoercive_of_properties⟩

end MonopoleEquations
