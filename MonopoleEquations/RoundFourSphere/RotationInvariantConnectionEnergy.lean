import MonopoleEquations.RoundFourSphere.RotatedPotentialRadialGauge
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ} {v : TwoChartConnection r s}

theorem antiSelfDualFieldStrength_potential_eq_zero [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal] [Fact FramingAtInfinityProperties] (hv : v.IsSmoothAntiSelfDual)
    (h : ∀ y, y ≠ 0 → antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y = 0) {y : RealFourSpace} (hy : y ≠ 0) :
    antiSelfDualFieldStrength Frame.flat v.potential y = 0 := by
  have h1 := h y hy
  rw [antiSelfDualFieldStrength_radialGaugePotentialPullback hv hy] at h1
  refine PiLp.ext fun a => ?_
  have ha : v.framedAntiSelfDualFieldStrength y a = 0 := by rw [h1]; rfl
  rw [TwoChartConnection.framedAntiSelfDualFieldStrength, transportFromInfinity_inv_norm_smul_eq_radialFraming hv hy, selfDualTensorMap_one_apply] at ha
  have h0 : (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) a = 0 := rfl
  rw [h0, ← norm_eq_zero, ← InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary ((isSmoothUnitaryOn_star_radialFraming hv).mem_unitary y hy), ha, norm_zero]

end RadialGaugeRotation
open RadialGaugeRotation

theorem rotationInvariantConnectionEnergyZero_holds [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal] [Fact FramingAtInfinityProperties] [Fact EnergyDensityProperties]
    [Fact SimilarityPullbackLaws] [Fact RotationInvariantAntiSelfDualIsFlat] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] :
    RotationInvariantConnectionEnergyZero := by
  intro r s v hv
  refine ⟨contDiffOn_framedAntiSelfDualFieldStrength hv, fun I hI0 hIre hD => ?_⟩
  have hinvF : ∀ σ y, y ≠ 0 →
      antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) (leftRightMulCLM (expSMulOneParam I σ) 1 y) = antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y := fun σ y hy => by
    rw [antiSelfDualFieldStrength_radialGaugePotentialPullback hv (leftRightMulCLM_one_apply_ne_zero (norm_expSMulOneParam hIre σ) hy), antiSelfDualFieldStrength_radialGaugePotentialPullback hv hy, framedAntiSelfDualFieldStrength_expSMulOneParam_eq hv hIre hD hy σ]
  have hflat := (Fact.out : RotationInvariantAntiSelfDualIsFlat) r s (radialGaugePotentialPullback v) I hI0 hIre (contDiffOn_radialGaugePotentialPullback hv) (fun y hy => selfDualFieldStrength_radialGaugePotentialPullback hv hy)
    (exists_norm_antiSelfDualFieldStrength_le hv) (exists_norm_radialGaugePotentialPullback_le_div_sq hv) (fun σ y hy => pullbackSimilarity_radialGaugePotentialPullback_eq_self hv (norm_expSMulOneParam hIre σ) (hinvF σ) hy)
  have hc : Continuous (antiSelfDualFieldStrength Frame.flat v.potential) :=
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp (continuous_fieldStrength hv.contDiff_potential)
  have hall : antiSelfDualFieldStrength Frame.flat v.potential = fun _ => 0 :=
    Continuous.ext_on (dense_compl_singleton 0) hc continuous_const
      fun y hy => antiSelfDualFieldStrength_potential_eq_zero hv hflat hy
  have hen : v.energyDensity = fun _ => 0 := funext fun y => by
    simp only [TwoChartConnection.energyDensity, antiSelfDualEnergyDensity, hall, norm_zero]
    norm_num
  simp only [TwoChartConnection.energy, hen, integral_zero]

instance instFactRotationInvariantConnectionEnergyZero
    [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal] [Fact FramingAtInfinityProperties] [Fact EnergyDensityProperties] [Fact SimilarityPullbackLaws]
    [Fact RotationInvariantAntiSelfDualIsFlat] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] : Fact RotationInvariantConnectionEnergyZero :=
  ⟨rotationInvariantConnectionEnergyZero_holds⟩

end MonopoleEquations
