import MonopoleEquations.ProductDecompositionDegree.SplitEquationPassiveComponent
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SplitFieldEquation

theorem continuous_slice_of_continuous_uncurry {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : ℝ → A → B}
    (h : Continuous fun z : ℝ × A => f z.1 z.2) (t : ℝ) : Continuous (f t) :=
  h.comp (continuous_const.prodMk continuous_id)

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s s₁ : ℕ}
  {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (Y : S.CompletedSpaceSplitting) (D : Y.ComponentData)

def gaugeFixingRhs (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) :
    (S.subEquationScale.CompletedLevel 7 × Y.selfDualFormScale.CompletedLevel 7 × Y.passiveNegativeScale.CompletedLevel 7) × RealCoordinateSpace 1 :=
  (((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).fieldEquation S.reducedTime z.1, D.circleSelfDualDiff z.2.1, D.fiberOperator (z.1, z.2.1) z.2.2), D.radialProfile (D.spinorInner z.2.2 z.2.2) • unitVector)

set_option maxHeartbeats 1600000 in
theorem systemField_eq_rhs_of_smoothSection (hES : ContinuousExtensionProperties) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) (hSV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid)
    (hNE : SmoothCompositionDifferentiable) (hKV : BundleCocyclesOrthogonal) (hEO : ExtendedEquationZeroIffSolution) (hEP : CompletedPerturbationIsAdmissible) (hLA : SmoothExtensionClosedUnderOperations) (hGN : ExistsContinuousBlockNorms)
    (hDD : CodiffSelfDualIdentities) (hconn : ConnectedSpace X) (hS : S.IsAdmissible) (hY : Y.IsCompatible) (hD : Y.IsCompatibleData D)
    (u : S.bundle.configCocycle.smoothSections) (h1 : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 ∈ D.zeroNeighborhood)
    (h2 : D.spinorInner (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 < D.profileBound) :
    Y.productGaugeSystem.fieldEquation S.time (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)) = gaugeFixingRhs S Y D (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)) := by
  obtain ⟨n, -, hn, hz⟩ := hGN X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
  have hnu := hn S.time u
  have hz' := hz (S.configScale.toCompletedLevel (7 + 1) u)
  have hn1 : S.profile.saturationPoint < n (S.time, S.configScale.toCompletedLevel (7 + 1) u) 1 := hz'.1.1 h1
  have hn2 : n (S.time, S.configScale.toCompletedLevel (7 + 1) u) 2 < S.profile.halfLevelPoint := by rw [← hz'.2, ← hD.cutoff_and_constants_eq.2.2]; exact h2
  have hwt : S.extension.weightOperator (S.extension.blockSqNorms (S.path.metric S.time) (S.path.configuration S.time u.1)) = S.reducedInclusion ∘L S.reducedProjection := by
    rw [← hnu, blockWeightedExtension_weight_eq S.profile S.blockProjection S.normDomain _ hn1 hn2, hS.inclusion_comp_projection_eq_blockProjection.1]
  rw [productGaugeSystem_fieldEquation_eq, Y.configEquiv.symm_apply_apply, equation_add_extensionTerm_toCompletedLevel S hEO hGV hEP hS u, liftedCoefficient_toCompletedLevel S hEO hGV hLA hS u,
    coefficient_eq_profile_smul_of_lt S Y D hD u _ hnu.symm hn1 hz'.2]
  exact Prod.ext (Prod.ext (splitEquation_fst_eq_reducedEquation S Y hGD hPA hSV hGV hNE hKV hS hY u hwt)
    (Prod.ext (splitEquation_snd_fst_eq_selfDualDeriv S Y D hDD hGD hPA hS hY hD u hwt) (splitEquation_snd_snd_eq_passiveOperator S Y D hES hGD hPA hS hY hD u))) rfl

set_option maxHeartbeats 1600000 in
theorem continuous_fieldEquation (hSP : LevelCompletionGlobalAxioms) (hGV : ScaledSystemValid) (hEO : ExtendedEquationZeroIffSolution) (hEP : CompletedPerturbationIsAdmissible) (hS : S.IsAdmissible) :
    Continuous fun z => Y.productGaugeSystem.fieldEquation S.time z := by
  have hV := hGV X 𝒜 r s V S.jointRepresentation hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  have hP := hEP _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion _ S.realization.extensionTerm S.realization.constraintMap
    (extension_isAdmissible S hEO hGV hS)
  have c1 : Continuous (S.realization.gaugeSystem.fieldEquation S.time) :=
    continuous_slice_of_continuous_uncurry (hSP _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion).contDiff_fieldEquation.continuous S.time
  have c2 : Continuous (ThickeningData.completedPerturbation S.realization.scaledSystem 7 S.realization.extensionTerm S.time) :=
    continuous_slice_of_continuous_uncurry (contDiffOn_univ.1 hP.1.contDiffOn).continuous S.time
  have c3 : Continuous (S.realization.scaledSystem.configScale.smoothExtensionInto (7 + 1) S.realization.constraintMap S.time) := continuous_slice_of_continuous_uncurry hP.2.1.continuous S.time
  have ca : Continuous fun z => Y.configEquiv.symm z := Y.configEquiv.symm.continuous
  simp only [productGaugeSystem_fieldEquation_eq]
  exact (Y.equationEquiv.continuous.comp ((c1.comp ca).add (c2.comp ca))).prodMk (c3.comp ca)

set_option maxHeartbeats 1600000 in
theorem continuous_blockwiseEquation (hSP : LevelCompletionGlobalAxioms) (hGV : ScaledSystemValid) (hRP : RealizationPerturbationAdmissible) (hS : S.IsAdmissible) (hD : Y.IsCompatibleData D) :
    Continuous (gaugeFixingRhs S Y D) := by
  obtain ⟨D₀, Bl, -, -, hDr⟩ := hD.passiveDeriv_eq_local_add_bilinear
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have hV := hGV X 𝒜 r s₁ V₁ S.reducedRep hPv S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
  have c1 : Continuous (S.reducedRealization.gaugeSystem.fieldEquation S.reducedTime) :=
    continuous_slice_of_continuous_uncurry (hSP _ _ _ _ _ S.reducedRealization.scaledSystem hV 7 le_rfl S.reducedTimeSet S.reducedRealization.gaugeGroup S.reducedRealization.gaugeSystem S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion).contDiff_fieldEquation.continuous S.reducedTime
  have c2 : Continuous (S.reducedRealization.perturbationTerm S.pointwisePerturbation S.reducedTime) :=
    continuous_slice_of_continuous_uncurry (contDiffOn_univ.1 (hRP X 𝒜 r s₁ V₁ S.reducedRep hPv S.reducedBundle S.reducedPath S.reducedTimeSet S.reducedRealization S.pointwisePerturbation hS.pointwisePerturbation_isEquivariant.1).1.contDiffOn).continuous S.reducedTime
  have c3 : Continuous ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).fieldEquation S.reducedTime) := c1.add c2
  have c4 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) =>
      D.fiberOperator (z.1, z.2.1) z.2.2 := by
    simp only [hDr]
    exact (continuous_const.add (Bl.continuous.comp (Y.configEquiv.symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))))).clm_apply continuous_snd.snd
  have c5 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) =>
      D.radialProfile (D.spinorInner z.2.2 z.2.2) := by
    rw [hD.cutoff_and_constants_eq.1]
    exact (S.profile.contDiff_profiles.1.continuous.comp ((D.spinorInner.continuous.comp continuous_snd.snd).clm_apply
      continuous_snd.snd)).sub continuous_const
  unfold gaugeFixingRhs
  exact ((c3.comp continuous_fst).prodMk ((D.circleSelfDualDiff.continuous.comp continuous_snd.fst).prodMk c4)).prodMk
    (c5.smul continuous_const)

theorem isOpen_setOf_mem_and_inner_lt (hD : Y.IsCompatibleData D) :
    IsOpen {z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) | z.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound} := by
  obtain ⟨p, -, hO⟩ := hD.openSet_eq_inner_projection_gt
  rw [hO]
  have c1 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) => D.factorInner (p z.1) (p z.1) :=
    (D.factorInner.continuous.comp (p.continuous.comp continuous_fst)).clm_apply (p.continuous.comp continuous_fst)
  have c2 : Continuous fun z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1) => D.spinorInner z.2.2 z.2.2 :=
    (D.spinorInner.continuous.comp continuous_snd.snd).clm_apply continuous_snd.snd
  exact (isOpen_lt continuous_const c1).inter (isOpen_lt c2 continuous_const)

set_option maxHeartbeats 1600000 in
theorem fieldEquation_eq_blockwiseEquation (hES : ContinuousExtensionProperties) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) (hSV : LevelCompletionExtendsSmoothData) (hSP : LevelCompletionGlobalAxioms)
    (hGV : ScaledSystemValid) (hNE : SmoothCompositionDifferentiable) (hKV : BundleCocyclesOrthogonal) (hEO : ExtendedEquationZeroIffSolution) (hEP : CompletedPerturbationIsAdmissible) (hLA : SmoothExtensionClosedUnderOperations)
    (hRP : RealizationPerturbationAdmissible) (hGN : ExistsContinuousBlockNorms) (hDD : CodiffSelfDualIdentities) (hconn : ConnectedSpace X) (hS : S.IsAdmissible) (hY : Y.IsCompatible)
    (hD : Y.IsCompatibleData D) (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) (h1 : z.1 ∈ D.zeroNeighborhood)
    (h2 : D.spinorInner z.2.2 z.2.2 < D.profileBound) : Y.productGaugeSystem.fieldEquation S.time z = gaugeFixingRhs S Y D z := by
  have hd : DenseRange (fun u => Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)) :=
    Y.configEquiv.surjective.denseRange.comp (hES _ S.configScale _ S.configScale 0 (7 + 1)).2.2.1 Y.configEquiv.continuous
  have heq : Set.EqOn (fun z => Y.productGaugeSystem.fieldEquation S.time z) (gaugeFixingRhs S Y D)
      ({z | z.1 ∈ D.zeroNeighborhood ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound} ∩ range fun u => Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)) := by
    rintro _ ⟨⟨k1, k2⟩, u, rfl⟩
    exact systemField_eq_rhs_of_smoothSection S Y D hES hGD hPA hSV hGV hNE hKV hEO hEP hLA hGN hDD hconn hS hY hD u k1 k2
  exact heq.closure (continuous_fieldEquation S Y hSP hGV hEO hEP hS) (continuous_blockwiseEquation S Y D hSP hGV hRP hS hD)
    (hd.open_subset_closure_inter (isOpen_setOf_mem_and_inner_lt S Y D hD) ⟨h1, h2⟩)

end
end SplitFieldEquation

theorem fieldEquation_blockDecomposition [Fact ContinuousExtensionProperties] [Fact GeometricSystemCorrespondence] [Fact PassiveBlockFibreAlgebra] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact ScaledSystemValid]
    [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ExtendedEquationZeroIffSolution] [Fact CompletedPerturbationIsAdmissible] [Fact SmoothExtensionClosedUnderOperations] [Fact RealizationPerturbationAdmissible] [Fact ExistsContinuousBlockNorms]
    [Fact CodiffSelfDualIdentities] : ForallMapCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 hconn r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD z h1 h2
  exact SplitFieldEquation.fieldEquation_eq_blockwiseEquation S Y D Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out Fact.out hconn hS hY hD z h1 h2

instance instFactGaugeFixing
    [Fact ContinuousExtensionProperties] [Fact GeometricSystemCorrespondence] [Fact PassiveBlockFibreAlgebra] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact ScaledSystemValid]
    [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ExtendedEquationZeroIffSolution] [Fact CompletedPerturbationIsAdmissible] [Fact SmoothExtensionClosedUnderOperations] [Fact RealizationPerturbationAdmissible] [Fact ExistsContinuousBlockNorms]
    [Fact CodiffSelfDualIdentities] : Fact ForallMapCondition := ⟨fieldEquation_blockDecomposition⟩
end MonopoleEquations
