import MonopoleEquations.RadialAndCylinderGauges.BranchedLinearizationKernel
import MonopoleEquations.RadialAndCylinderGauges.LinearizationKernelDerivativeBounds
import MonopoleEquations.RadialAndCylinderGauges.CylinderVolumeDensityIntegrability
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations BranchedLinearizationKernel

theorem regularityTransfersToUPlane_holds [Fact KernelAllDerivsWeightedL2] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence]
    [Fact WeightedVariationCharacterization] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact ActionKernelProperties]
    [Fact TypeClassificationProperties] [Fact ScaledDerivBigOCalculus] : RegularityTransfersToUPlane := by
  unfold RegularityTransfersToUPlane HasTrivialEquivariantKernel
  intro t₀ t' ht₀ ht' R₁ R₂ e hR₁ he y hy c cU hc hext hreg v hv hv3 hvi hker
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcfg : WeightedConfiguration 0 y c := hc.1.weightedConfiguration
  obtain ⟨-, hWV2, hWV3⟩ := (Fact.out : WeightedVariationCharacterization) 0 h0
  obtain ⟨hcsm, hceqv, -⟩ := hWV3 y c hcfg
  have hyT : y ∈ allTypes := (Fact.out : TypeClassificationProperties).2.2.2.1 hy
  obtain ⟨hstar, htg, hCT⟩ := (Fact.out : TorusGaugeCylinderProperties) y
  obtain ⟨-, -, -, hTT⟩ := hCT c hcsm hceqv
  obtain ⟨-, hToC, -⟩ := (hTT hyT).2.2 cU hext
  have hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties)
    exact h
  have hhU : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (torusExp_mem_unitary y Real.pi) (Unitary.star_mem hnG)
  have hUc := (Fact.out : BranchedCylinderCoverProperties).2.1 v
  have hvU : ContDiff ℝ ∞ (toCylinderFrameOfBranched v) := hUc.2.2.2.1 hv.contDiffOn
  have hperU : IsGaugePeriodic (typeIsotropy y) (toCylinderFrameOfBranched v) := (hUc.2.2.2.2 (typeIsotropy y) hhU).1 hv3
  have htgs : ContDiff ℝ ∞ (torusExpIm y) := contDiffOn_univ.mp htg.contDiffOn
  have hfsm : ContDiff ℝ ∞ (fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)) :=
    (contDiff_fieldSymmetryAction.comp (contDiff_const.prodMk (contDiff_const.prodMk htgs))).clm_apply hvU
  have gam1 : (1 : GaugeAmbientAlgebra 2 2) ∈ actionKernel := (Fact.out : ActionKernelProperties).1
  have hfper : IsGaugePeriodic (star imaginaryUnitGauge) (fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)) :=
    ((Fact.out : CylinderCoverProperties).2.2.2.2.2 0 h0 (typeIsotropy y) 1 (torusExpIm y) (toCylinderFrameOfBranched v) hhU gam1 htg hstar hvU hperU).2
  obtain ⟨hv'sm, hv'f, hv'eqv⟩ := (Fact.out : CylinderCoverProperties).2.2.1 _ hfsm hfper
  have hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1) := by
    intro z
    have hm : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [show (((-Real.pi : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have := he.eq_conj_rotation z
    rwa [hm, neg_one_mul] at this
  have hk := linearization_and_gaugeFixing_eq_zero_of_branched t₀ t' e y c cU v _ he.isEquivariant hrot hcsm hext.1 hv htg hToC hv'sm hv'f hker
  have hint := integrableOn_norm_sq_mul_volumeDensity_puncturedPlane t₀ t' e y he.isEquivariant hrot (fun w => htg.mem_unitary w trivial) hnG v _ hv hvi hv'sm hfsm hfper hv'f
  have hfar := (Fact.out : KernelAllDerivsWeightedL2) (doubletCouplings t₀ t') 0 h0 R₁ R₂ e hR₁ he y c _ hcfg hv'sm hk hint
  have hWV : WeightedVariation 0 _ := hWV2 _ hv'sm hv'eqv ⟨1, one_pos, scaledDerivBigONearOrigin_of_toCylinderFrame_eq y v _ hv hv'sm hv'f⟩ hfar
  have hz := hreg _ hWV hk
  have hOm : ∀ u, u ≠ 0 → v u = 0 := by
    intro u hu
    have hwu : expTwoThirds ((3 / 2 : ℂ) * Complex.log u) = u := by
      unfold expTwoThirds
      rw [show (2 / 3 : ℂ) * (3 / 2 * Complex.log u) = Complex.log u by ring]
      exact Complex.exp_log hu
    set w := (3 / 2 : ℂ) * Complex.log u
    have h1 := congrFun hv'f w
    simp only [toCylinderFrame, fieldPullback] at h1
    rw [hz _ (Complex.exp_ne_zero w), map_zero] at h1
    have h2 : ‖fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)‖ = ‖v (expTwoThirds w)‖ := by
      rw [norm_fieldSymmetryAction (mk_one_one_mem_unitary (htg.mem_unitary w trivial))]
      exact (hUc.2.1 w).1
    rw [← h1, norm_zero, hwu] at h2
    exact norm_eq_zero.mp h2.symm
  exact Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hv.continuous continuous_const
    (fun u hu => hOm u hu)

instance instFactOriginRegularity
    [Fact KernelAllDerivsWeightedL2] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence]
    [Fact WeightedVariationCharacterization] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact ActionKernelProperties]
    [Fact TypeClassificationProperties] [Fact ScaledDerivBigOCalculus] : Fact RegularityTransfersToUPlane := ⟨regularityTransfersToUPlane_holds⟩

end MonopoleEquations
