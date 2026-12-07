import MonopoleEquations.RadialAndCylinderGauges.RightHalfPlaneSliceGauge
import MonopoleEquations.RadialAndCylinderGauges.IntegrableDefectOrbit
import MonopoleEquations.RadialAndCylinderGauges.FarFieldDefectIntegrability
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations CylinderFarField

theorem existsSliceGaugeAtInfinity_holds [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence]
    [Fact NearSeedOrbitOfSmallDefectOnDisc] [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact FreeActionNearOrbit] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties]
    [Fact FrameChangeActionProperties] [Fact PointwiseSumOfSquaresIdentity] [Fact ConformalCoordChangeCovariance] : ExistsSliceGaugeAtInfinity := by
  intro t₀ t' ht₀ ht' R₁ R₂ e hR₁ hP h cU hU
  obtain ⟨k0, hk0, hk0s⟩ := exists_isSmoothUnitaryGauge_satisfiesShiftRelation h hU.unitary_mem
  obtain ⟨hf, hfp, -, -⟩ := contDiff_isGaugePeriodic_toCylinderFrameOfBranched hU
  obtain ⟨-, hF, hFp, hFph⟩ := gaugeAction_contDiff_isGaugePeriodic_spinorField hU.unitary_mem hf hfp hk0 hk0s
  obtain ⟨hc0, hc0F, hphZ, hzK, hΦ⟩ := ofCylinderFrame_contDiffOn_and_spinorField_exp _ hF hFp
  have hR₁0 : 0 < R₁ := by linarith
  have hsol := perturbedEquations_ofCylinderFrame_gaugeAction_eq_zero t₀ t' R₁ R₂ _ e hP h cU hU k0 hk0 hc0 hc0F
  have hbd := norm_spinorField_ofCylinderFrame_le_two t₀ t' R₁ hR₁0 (polynomialToBranchedFrame e) h cU hU k0 hk0 hk0s
  have hint := integrableOn_defectDensity_ofCylinderFrame_gaugeAction t₀ t' (by linarith) (by linarith) R₁ R₂ _ e hP h cU hU k0 hk0 hk0s
  have hfar := exists_nearBasePointOrbit_of_integrable_defect t₀ t' ht₀ ht' R₁ R₂ e (fun z hz => hP.eq_zero_of_norm_le_or_ge z (Or.inr hz)) _ hc0 hsol hbd hint
  have hact : ∀ w, spinorField (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) (Complex.exp w) =
      bifundamentalDoubletFirstRep.groupAction (k0 w) (spinorPlaneFrame (toCylinderFrameOfBranched cU) w) := fun w => by
    rw [hphZ w]
    show bifundamentalDoubletFirstRep.quaternionMul _ (spinorField _ w) = _
    rw [hFph]; exact (groupAction_quaternionMul_apply _ _ _).symm
  have hnear : ∀ δ' > 0, ∃ S : ℝ, ∀ w : ℂ, S < w.re →
      NearBasePointOrbit δ' (spinorField (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) (Complex.exp w)) := by
    intro δ' hδ'
    obtain ⟨R, hR⟩ := hfar δ' hδ'
    refine ⟨Real.log (max R 1), fun w hw => hR _ ?_⟩
    rw [Complex.norm_exp]
    have := Real.exp_lt_exp.2 hw
    rw [Real.exp_log (by positivity)] at this
    exact (le_max_left _ _).trans this.le
  refine ⟨?_, fun δ hδ => ?_⟩
  · obtain ⟨δn, hδn, hnf⟩ := (Fact.out : FreeActionNearOrbit)
    obtain ⟨S, hS⟩ := hnear δn hδn
    have hw0 : S < (((S + 1 : ℝ)) : ℂ).re := by simp
    have hN : NearBasePointOrbit δn (spinorPlaneFrame (toCylinderFrameOfBranched cU) ((S + 1 : ℝ) : ℂ)) :=
      nearBasePointOrbit_of_groupAction (hk0.mem_unitary _ trivial) (by rw [← hact]; exact hS _ hw0)
    obtain ⟨-, -, -, hε, -⟩ := (Fact.out : ActionKernelProperties)
    have hu : h ^ 3 * centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ (pow_mem hU.unitary_mem 3) hε
    exact ⟨hu, (hnf _ hN).1 _ hu (groupAction_cube_mul_centralInvolution_spinorPlaneFrame hU _)⟩
  · obtain ⟨S, m, γ, hγ, hm, hmrel, hmsl⟩ := exists_inSlice_gauge_on_right_halfPlane _ hΦ hzK hnear δ hδ
    refine ⟨S, fun w => m w * k0 w, γ, hγ, ⟨hm.contDiffOn.mul (hk0.contDiffOn.mono (Set.subset_univ _)),
      fun z hz => Submonoid.mul_mem _ (hm.mem_unitary z hz) (hk0.mem_unitary z trivial)⟩, fun w hw => ?_, fun w hw => ?_⟩
    · have h1 := hk0s w trivial
      have h2 := hmrel w hw
      calc m w * k0 w * h = m w * (k0 w * h) := mul_assoc _ _ _
        _ = m w * star imaginaryUnitGauge * k0 (w + piMulI) := by rw [h1, one_mul, mul_assoc]
        _ = γ * star imaginaryUnitGauge * (m (w + piMulI) * k0 (w + piMulI)) := by rw [h2, mul_assoc]
    · show InSlice δ (bifundamentalDoubletFirstRep.groupAction (m w * k0 w) (spinorPlaneFrame (toCylinderFrameOfBranched cU) w))
      rw [groupAction_mul_apply, ← hact]; exact hmsl w hw

instance instFactFarRegionNormBound
    [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence]
    [Fact NearSeedOrbitOfSmallDefectOnDisc] [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact FreeActionNearOrbit] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties]
    [Fact FrameChangeActionProperties] [Fact PointwiseSumOfSquaresIdentity] [Fact ConformalCoordChangeCovariance] : Fact ExistsSliceGaugeAtInfinity := ⟨existsSliceGaugeAtInfinity_holds⟩

end MonopoleEquations
