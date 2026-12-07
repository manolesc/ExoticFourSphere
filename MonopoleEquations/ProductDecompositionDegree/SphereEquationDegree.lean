import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InterpolationDomain

theorem isOpen_interpolationDomain (f : InterpolationProfile) : IsOpen (interpolationDomain f) :=
  (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_snd))

end InterpolationDomain

open InterpolationDomain in
theorem sphereEquationDegree_eq_zero [Fact JointRepresentationAlgebraThreeBlock] [Fact BifundamentalRepsPreserveSpinorOrientation] [Fact InterpolationExtensionCompatible] [Fact ProfileFunctionsExist] [Fact DeformationIndexAdditive] [Fact DoubletSpinorIndexFormula]
    [Fact QuaternionicLineFirstCohomologyVanishes] [Fact BlockNormBoundedBelow] [Fact MetricNotionsCongrOfFrameEqOn] [Fact ExistsBifundamentalTwoDoubletBundle] [Fact ExistsInterpolationPath] [Fact InterpolationPathAvoidsDomainBoundary] [Fact InterpolationPathEndsEmpty]
    [Fact FirstDoubletEndSolutionsIrreducible] [Fact SphereHasInversionCharts] [Fact ClutchedBundleHasRoundMetric] [Fact VirtualDimensionFormulas] [Fact TrivialIndexOfInversionCharts] [Fact ExistsOrientedCompletionRealization] [Fact DegreeEqZeroOfEmptyStart]
    [Fact DegreeProductProperty] [Fact ExamplesSatisfyAlgebraicHypotheses] : SphereEquationDegreeEqZero := by
  intro X _ _ _ _ _ _ _ hφ 𝒜 B₁ B₂ M₁ M₂ c₁ c₂ hS n hd
  obtain ⟨𝒟₁, J₁, ℛ₁, N, O, t₁, ht₁, hN, hO, he, hc, hη, hN0, hOi, hdeg⟩ := hd
  have hOall : ∀ u, (t₁, u) ∈ O := fun u =>
    (hOi u).2 ⟨𝒟₁.configuration t₁ u.1, mem_univ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨T⟩ : Nonempty (InversionChartPair X) := (@Fact.out SphereHasInversionCharts _) hφ
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, hPas, hι'ρ', hπ₁, -⟩ := (Fact.out : JointRepresentationAlgebraThreeBlock)
  have hvJ : bifundamentalTwoDoubletRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.1
  have hvU1 : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.2.1
  have hvQ : jointSecondDoubletRep.IsQuaternionicUnitary := hPas.isQuaternionicUnitary.2.2
  have hconn : ConnectedSpace X := ((@Fact.out ClutchedBundleHasRoundMetric _) bifundamentalTwoDoubletRep T (fun _ => 1) hvJ
    ⟨contDiffOn_const, fun _ _ => one_mem _⟩).2.2.1
  have hblk : bifundamentalDoubletFirstRep.IsEquivariantProjection QuaternionInnerProductSpace.projInr := (Fact.out : ExamplesSatisfyAlgebraicHypotheses).2.2.1.isEquivariantProjection 1
  have hMC := (Fact.out : MetricNotionsCongrOfFrameEqOn) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B₁ (𝒟₁.metric t₁) (M₁ 1) hvU1 he
  have hMC' := (Fact.out : MetricNotionsCongrOfFrameEqOn) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B₁ (M₁ 1) (𝒟₁.metric t₁) hvU1
    (fun a _ hx => (he a hx).symm)
  have hU1 := (Fact.out : FirstDoubletEndSolutionsIrreducible) X 𝒜 ⟨T⟩ B₁ B₂ M₁ M₂ c₁ c₂ hS
  have hirr : ∀ c, (𝒟₁.metric t₁).IsSolution (𝒟₁.coupling t₁) 0 c → (𝒟₁.metric t₁).HasTrivialStabilizer c ∧
      ∃ a, ∃ x ∈ 𝒜.chartTarget a, QuaternionInnerProductSpace.projInr (c.matterField a x) ≠ 0 := by
    intro c hsol
    have h1 : (M₁ 1).IsSolution (c₁ 1) 0 c := hc ▸ hMC.2.1 _ _ _ hsol
    obtain ⟨hi, hx⟩ := hU1 c h1
    exact ⟨hMC'.2.2.1 c h1.isSmoothConfiguration hi, hx⟩
  obtain ⟨c, hc0, hcmin⟩ := (Fact.out : BlockNormBoundedBelow) X 𝒜 2 2 _ bifundamentalDoubletFirstRep B₁ 𝒟₁ J₁ ℛ₁ N O t₁ QuaternionInnerProductSpace.projInr n hvU1
    ht₁ hN hO hN0 hη hOall hblk hirr hdeg
  obtain ⟨f, hf⟩ := (Fact.out : ProfileFunctionsExist) c hc0
  obtain ⟨B, BQ, hr1, hr2, hk, hB0, hB1, hBT, hB₁0, hB₁1, hB₁T, hMQ⟩ :=
    (Fact.out : ExistsBifundamentalTwoDoubletBundle) X 𝒜 ⟨T⟩ B₁ B₂ M₁ M₂ c₁ c₂ hS
  obtain ⟨𝒟, hJP, hA⟩ := (Fact.out : ExistsInterpolationPath) X 𝒜 ⟨T⟩ B₁ B₂ M₁ M₂ c₁ c₂ hS B hr1 (𝒟₁.referencePotential t₁)
    (hMC.1 _ (𝒟₁.isConnection_referencePotential t₁)).1
  obtain ⟨MQ, hMQe⟩ := hMQ (𝒟.metric 1)
  obtain ⟨s, -, hes, hcs, -, -, h1⟩ := hJP.eq_comparisonPath_of_mem_Icc 1 ⟨by norm_num, le_rfl⟩
  obtain rfl := h1 rfl
  have hQ1 : BQ.IsPositiveSpinFactor 1 := fun a b x hx => by rw [hk]; exact hB1 a b x hx
  have hQT : BQ.CircleFactorsTrivial := fun a b x hx => by rw [hk]; exact hBT a b x hx
  have hQind : BQ.spinorPair.index MQ.frameGeometry = 2 := by
    rw [((Fact.out : DoubletSpinorIndexFormula) X 𝒜).1 BQ MQ hQ1 hQT,
      (Fact.out : TrivialIndexOfInversionCharts) X 𝒜 2 3 _ jointSecondDoubletRep BQ MQ hvQ ⟨T⟩]
    norm_num
  have hind : B.deformationPair.index (𝒟.metric 1).frameGeometry = 1 := by
    obtain ⟨h, -, -⟩ := (Fact.out : DeformationIndexAdditive) X 𝒜 2 3 2 _ _ _ bifundamentalTwoDoubletRep bifundamentalDoubletFirstRep ![0, 1] ι₁ ρ₁ jointSecondDoubletRep ι' ρ' 2 hPas
      B B₁ BQ (𝒟.metric 1) (M₁ 1) MQ hr1 hk hes.symm hMQe
    rw [h, ((Fact.out : VirtualDimensionFormulas) X 𝒜).2.1 B₁ (M₁ 1) hB₁0 hB₁1 hB₁T,
      (Fact.out : TrivialIndexOfInversionCharts) X 𝒜 2 3 _ bifundamentalTwoDoubletRep B (𝒟.metric 1) hvJ ⟨T⟩, hQind]
    norm_num
  have hEok : (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).IsAdmissible bifundamentalTwoDoubletRep :=
    (Fact.out : InterpolationExtensionCompatible) 2 3 2 2 _ _ _ _ _ _ _ _ _ _ _ _ _ hJ f (interpolationDomain f) (isOpen_interpolationDomain f)
  obtain ⟨ℛ⟩ := (Fact.out : ExistsOrientedCompletionRealization) X 𝒜 2 3 _ bifundamentalTwoDoubletRep hvJ B 𝒟 (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)) (Ioo (-1) 2) (-1) 2 1
    hEok (Fact.out : BifundamentalRepsPreserveSpinorOrientation).1 isOpen_Ioo Ioo_subset_Icc_self (by rw [hind]; rfl)
  let S : CoupledTheoryData 2 3 2 BifundamentalTwoDoubletSpace (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (QuaternionInnerProductSpace (Fin 2)) 𝒜 :=
    { jointRepresentation := bifundamentalTwoDoubletRep, reducedRep := bifundamentalDoubletFirstRep, passiveRep := jointSecondDoubletRep, factorMap := ![0, 1], reducedInclusion := ι₁, reducedProjection := ρ₁, passiveInclusion := ι', passiveProjection := ρ', circleFactor := 2,
      blockProjection := twoScalarBlockProjections, profile := f, normDomain := interpolationDomain f, bundle := B, reducedBundle := B₁, passiveBundle := BQ, passiveMetric := MQ, path := 𝒟, reducedPath := 𝒟₁, time := 1,
      reducedTime := t₁, timeSet := Ioo (-1) 2, reducedTimeSet := J₁, realization := ℛ, reducedRealization := ℛ₁, pointwisePerturbation := N, reducedDomain := O }
  have hSπ : S.reducedActiveProjection = QuaternionInnerProductSpace.projInr := hπ₁
  have hSok : S.IsAdmissible :=
    { isSplitWithCircleFactor := hPas
      extension_isAdmissible := hEok
      inclusion_comp_projection_eq_blockProjection := ⟨hJ.first_incl_comp_proj_eq_block_sum, hι'ρ'⟩
      isRestriction_and_liftedTransition_eq := ⟨hr1, hk⟩
      frame_eqOnTargets := ⟨fun a x hx => by
          show (𝒟₁.metric t₁).frame a x = (𝒟.metric 1).frame a x
          rw [hes]; exact he a hx, hMQe⟩
      reducedCoupling_eq_coupling_comp_inclusion := hc.trans hcs.symm
      perturbation_eqOnTargets_zero := ⟨fun a x _ => by show 𝒟.perturbation 1 a x = 0; rw [hJP.perturbation_eq_zero]; rfl, hη⟩
      restrict_referencePotential_eq_reduced := hA
      pointwisePerturbation_isEquivariant := ⟨hN, hN0⟩
      reducedDomain_isAdmissible := ⟨hO, hOall⟩
      param_mem := ⟨⟨by norm_num, by norm_num⟩, ht₁⟩
      noHarmonicOneForms := (Fact.out : QuaternionicLineFirstCohomologyVanishes) X 𝒜 2 3 _ bifundamentalTwoDoubletRep B (𝒟.metric 1) hvJ ⟨T⟩
      passive_index_eq_two := hQind
      mem_domain_of_saturationPoint_lt := fun m hm => Or.inr (lt_trans f.thresholds_pos_lt.2.2.2 hm)
      irreducible_and_saturationPoint_lt_of_isSolution_sub := fun c' hc' => by
        refine ⟨(hirr c' hc').1, ?_⟩
        rw [hSπ]
        show f.saturationPoint < _
        rw [hf]
        exact hcmin c' hc'
      transitionPoint_lt_blockSqNorms_of_isSolution := fun c' _ hm => hm.resolve_left (by norm_num) }
  have := hconn
  have havoid := (Fact.out : InterpolationPathAvoidsDomainBoundary) X 𝒜 ⟨T⟩ B₁ B₂ M₁ M₂ c₁ c₂ hS B hr1 hr2 hB0 hB1 𝒟 f hJP
  obtain ⟨hD0, hD1, hst⟩ := (Fact.out : InterpolationPathEndsEmpty) X 𝒜 ⟨T⟩ B₁ B₂ M₁ M₂ c₁ c₂ hS B hr1 hB0 hB1 𝒟 f hJP
  have hSet : StandingHypotheses 𝒟 := ⟨hvJ, hS.atlas_isStar, hJP.coupling_pos, hJ.finite_kernel_groupAction⟩
  obtain ⟨-, hz⟩ := (Fact.out : DegreeEqZeroOfEmptyStart) 2 3 _ X bifundamentalTwoDoubletRep 𝒜 B 𝒟 (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)) hSet hEok havoid hD0 hD1
    (fun c' h => absurd h (hst c')) (Ioo (-1) 2) (Icc_subset_Ioo (by norm_num) (by norm_num)) ℛ
  rcases (Fact.out : DegreeProductProperty) X 𝒜 hconn 2 3 2 _ _ _ S hSok n hdeg with h | h
  · exact hz n h
  · exact neg_eq_zero.mp (hz _ h)

instance instFactInvariantIndependentOfMetric
    [Fact JointRepresentationAlgebraThreeBlock] [Fact BifundamentalRepsPreserveSpinorOrientation] [Fact InterpolationExtensionCompatible] [Fact ProfileFunctionsExist] [Fact DeformationIndexAdditive] [Fact DoubletSpinorIndexFormula]
    [Fact QuaternionicLineFirstCohomologyVanishes] [Fact BlockNormBoundedBelow] [Fact MetricNotionsCongrOfFrameEqOn] [Fact ExistsBifundamentalTwoDoubletBundle] [Fact ExistsInterpolationPath] [Fact InterpolationPathAvoidsDomainBoundary] [Fact InterpolationPathEndsEmpty]
    [Fact FirstDoubletEndSolutionsIrreducible] [Fact SphereHasInversionCharts] [Fact ClutchedBundleHasRoundMetric] [Fact VirtualDimensionFormulas] [Fact TrivialIndexOfInversionCharts] [Fact ExistsOrientedCompletionRealization] [Fact DegreeEqZeroOfEmptyStart]
    [Fact DegreeProductProperty] [Fact ExamplesSatisfyAlgebraicHypotheses] : Fact SphereEquationDegreeEqZero := ⟨sphereEquationDegree_eq_zero⟩

end MonopoleEquations
