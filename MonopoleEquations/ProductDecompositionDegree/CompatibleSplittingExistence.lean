import MonopoleEquations.ProductDecompositionDegree.FibreSplittingCompletedLevel
import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumSplittingIdentities
import MonopoleEquations.ProductDecompositionDegree.CircleFactorAdjointCocycles
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open CompletedSpaceSplitting

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

set_option maxHeartbeats 1600000 in
theorem CompletedSpaceSplitting.exists_completedSpaceSplitting_isCompatible [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact PassiveBlockFibreAlgebra] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    [Fact ExistsCoordinateScale] (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) : ∃ Y : S.CompletedSpaceSplitting, Y.IsCompatible := by
  have hpas := hS.isSplitWithCircleFactor
  obtain ⟨hPv, hP₁v, hQv⟩ := hpas.isQuaternionicUnitary
  have hres : IsRestriction S.factorMap S.bundle S.reducedBundle := hS.isRestriction_and_liftedTransition_eq.1
  have hk : S.passiveBundle.liftedTransition = S.bundle.liftedTransition := hS.isRestriction_and_liftedTransition_eq.2
  obtain ⟨f1, f2, f3, f4, -, -, -⟩ := splitting_identities_of_isSplitWithCircleFactor hpas
  have kv := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V S.jointRepresentation hPv S.bundle
  have kv₁ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s₁ V₁ S.reducedRep hP₁v S.reducedBundle
  have ca : TransitionCocycle.SmoothSectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasSmoothSectionCalculus)) S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have htr : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := ca.trivial_isOrthogonalCocycle
  have hκb : S.oneFormCocycle.IsOrthogonalCocycle := ca.cotangentTensor_isOrthogonalCocycle htr
  have hκy : S.selfDualFormCocycle.IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hPv : S.bundle.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ)).selfDualCocycle_isOrthogonalCocycle htr
  have bq : S.passiveBundle.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hQv
  obtain ⟨σb, hσb, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ S.oneFormCocycle hκb).1 S.metric.frameGeometry
  obtain ⟨σy, hσy, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ S.selfDualFormCocycle hκy).1 S.metric.frameGeometry
  obtain ⟨σl, hσl, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ (TransitionCocycle.trivial 𝒜 ℝ) htr).1 S.metric.frameGeometry
  obtain ⟨σs, hσs, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ S.passiveBundle.positiveActionCocycle bq.positiveActionCocycle_isOrthogonalCocycle).1 S.metric.frameGeometry
  obtain ⟨σt, hσt, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ S.passiveBundle.negativeActionCocycle bq.negativeActionCocycle_isOrthogonalCocycle).1 S.metric.frameGeometry
  have hAr := isConstantBundleMap_adjointCocycle_restrict hpas hres
  have hAc := isConstantBundleMap_adjointCocycle_circleFactorCoord (B := S.bundle) hpas
  have hAi := isConstantBundleMap_adjointCocycle_extendByZero hpas hres
  have hAe := isConstantBundleMap_trivial_smulBasisVectorCLM (B := S.bundle) hpas
  obtain ⟨hVρP, hVρM⟩ := isConstantBundleMap_actionCocycle_projection hpas hres
  obtain ⟨hVιP, hVιM⟩ := isConstantBundleMap_actionCocycle_inclusion hpas hres
  obtain ⟨hVρ'P, hVρ'M⟩ := isConstantBundleMap_actionCocycle_complementProjection hpas hk
  obtain ⟨hVι'P, hVι'M⟩ := isConstantBundleMap_actionCocycle_complementInclusion hpas hk
  have hO : ∀ a b, ∀ x ∈ 𝒜.overlap a b, SpinGaugeMonoid.frameChange (S.reducedBundle.liftedTransition a b) x = SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x := fun a b x _ => by
    simp only [SpinGaugeMonoid.frameChange, hres a b x, SpinGaugeMonoid.restrict]
  have hq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (S.reducedBundle.liftedTransition a b x).1 = (S.bundle.liftedTransition a b x).1 := fun a b x _ => by
    rw [hres a b x]; rfl
  have hs : ∀ ξ, InfinitesimalGaugeAlgebra.extendByZero S.factorMap (InfinitesimalGaugeAlgebra.restrict S.factorMap ξ) + smulBasisVectorCLM r s S.circleFactor (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor ξ) = ξ := fun ξ => by
    rw [smulBasisVectorCLM_apply]; exact f3 ξ
  have h11 : ∀ ξ, InfinitesimalGaugeAlgebra.restrict S.factorMap (InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ) = ξ := fun ξ => (f1 ξ).1
  have h12 : ∀ c, InfinitesimalGaugeAlgebra.restrict S.factorMap (smulBasisVectorCLM r s S.circleFactor c) = 0 := fun c => by rw [smulBasisVectorCLM_apply, map_smul, f2.1, smul_zero]
  have h21 : ∀ ξ, InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ) = 0 := fun ξ => (f1 ξ).2
  have h22 : ∀ c, InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (smulBasisVectorCLM r s S.circleFactor c) = c := fun c => by
    rw [smulBasisVectorCLM_apply, map_smul, f2.2, smul_eq_mul, mul_one]
  have hu : ∀ v, S.reducedInclusion (S.reducedProjection v) + S.passiveInclusion (S.passiveProjection v) = v := hpas.incl_proj_add_incl_proj_eq
  have g11 : ∀ v, S.reducedProjection (S.reducedInclusion v) = v := hpas.isSubrepresentation_base.proj_incl
  have g13 : ∀ v, S.reducedProjection (S.passiveInclusion v) = 0 := hpas.proj_incl_complement_eq_zero
  have g31 : ∀ v, S.passiveProjection (S.reducedInclusion v) = 0 := f4
  have g33 : ∀ v, S.passiveProjection (S.passiveInclusion v) = v := hpas.isSubrepresentation_complement.proj_incl
  have hXa₁ : S.bundle.configCocycle.IsConstantBundleMap S.reducedBundle.configCocycle (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection) :=
    isConstantBundleMap_orthogonalSumMap (isConstantBundleMap_cotangentTensorMap_one hAr (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x) (fun a b x => SpinGaugeMonoid.frameChange (S.reducedBundle.liftedTransition a b) x) hO) hVρP
  have hXa₂ : S.bundle.configCocycle.IsConstantBundleMap S.oneFormCocycle (oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) ∘L orthogonalSumFst _ _) :=
    isConstantBundleMap_comp_orthogonalSumFst (isConstantBundleMap_cotangentTensorMap_one hAc (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x) (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x)
      (fun _ _ _ _ => rfl))
  have hXa₃ : S.bundle.configCocycle.IsConstantBundleMap S.passiveBundle.positiveActionCocycle (S.passiveProjection ∘L orthogonalSumSnd _ _) := isConstantBundleMap_comp_orthogonalSumSnd hVρ'P
  have hXi₁ : S.reducedBundle.configCocycle.IsConstantBundleMap S.bundle.configCocycle (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.extendByZero S.factorMap)) S.reducedInclusion) :=
    isConstantBundleMap_orthogonalSumMap (isConstantBundleMap_cotangentTensorMap_one hAi (fun a b x => SpinGaugeMonoid.frameChange (S.reducedBundle.liftedTransition a b) x) (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x)
      (fun a b x hx => (hO a b x hx).symm)) hVιP
  have hXi₂ : S.oneFormCocycle.IsConstantBundleMap S.bundle.configCocycle (orthogonalSumProd (oneFormMap (smulBasisVectorCLM r s S.circleFactor)) 0) :=
    isConstantBundleMap_orthogonalSum_inl (isConstantBundleMap_cotangentTensorMap_one hAe (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x) (fun a b x => SpinGaugeMonoid.frameChange (S.bundle.liftedTransition a b) x)
      (fun _ _ _ _ => rfl))
  have hXi₃ : S.passiveBundle.positiveActionCocycle.IsConstantBundleMap S.bundle.configCocycle (orthogonalSumProd 0 S.passiveInclusion) := isConstantBundleMap_orthogonalSum_inr hVι'P
  obtain ⟨x11, x12, x13, x21, x22, x23, x31, x32, x33⟩ :=
    oneFormMap_orthogonalSum_projection_inclusion_eq _ _ _ _ _ _ _ _ h11 h12 h21 h22 g11 g13 g31 g33
  obtain ⟨Pa₁, Pa₂, Pa₃, Ia₁, Ia₂, Ia₃, hPa₁, hPa₂, hPa₃, ha⟩ :=
    exists_completedLevelEquiv_prod_three_of_fibreSplitting (σ := S.configScale) (σ₁ := S.subConfigScale) (σ₂ := σb) (σ₃ := σs) kv.1 kv₁.1 hκb bq.positiveActionCocycle_isOrthogonalCocycle S.realization.isGeometric.configScale_isEquivalentToCoordinateNorm S.reducedRealization.isGeometric.configScale_isEquivalentToCoordinateNorm
      hσb hσs _ _ _ _ _ _ hXa₁ hXa₂ hXa₃ hXi₁ hXi₂ hXi₃ (oneFormMap_orthogonalSum_inclusion_projection_add_eq _ _ _ _ _ _ _ _ hs hu)
      x11 x12 x13 x21 x22 x23 x31 x32 x33
  have hYa₁ : S.bundle.equationCocycle.IsConstantBundleMap S.reducedBundle.equationCocycle (orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection) :=
    isConstantBundleMap_orthogonalSumMap (isConstantBundleMap_selfDualTensorMap_one hAr (fun a b x => (S.bundle.liftedTransition a b x).1) (fun a b x => (S.reducedBundle.liftedTransition a b x).1) hq) hVρM
  have hYa₂ : S.bundle.equationCocycle.IsConstantBundleMap S.selfDualFormCocycle (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) ∘L orthogonalSumFst _ _) :=
    isConstantBundleMap_comp_orthogonalSumFst (isConstantBundleMap_selfDualTensorMap_one hAc (fun a b x => (S.bundle.liftedTransition a b x).1) (fun a b x => (S.bundle.liftedTransition a b x).1) (fun _ _ _ _ => rfl))
  have hYa₃ : S.bundle.equationCocycle.IsConstantBundleMap S.passiveBundle.negativeActionCocycle (S.passiveProjection ∘L orthogonalSumSnd _ _) := isConstantBundleMap_comp_orthogonalSumSnd hVρ'M
  have hYi₁ : S.reducedBundle.equationCocycle.IsConstantBundleMap S.bundle.equationCocycle (orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.extendByZero S.factorMap)) S.reducedInclusion) :=
    isConstantBundleMap_orthogonalSumMap (isConstantBundleMap_selfDualTensorMap_one hAi (fun a b x => (S.reducedBundle.liftedTransition a b x).1) (fun a b x => (S.bundle.liftedTransition a b x).1)
      (fun a b x hx => (hq a b x hx).symm)) hVιM
  have hYi₂ : S.selfDualFormCocycle.IsConstantBundleMap S.bundle.equationCocycle (orthogonalSumProd (selfDualTensorMap 1 (smulBasisVectorCLM r s S.circleFactor)) 0) :=
    isConstantBundleMap_orthogonalSum_inl (isConstantBundleMap_selfDualTensorMap_one hAe (fun a b x => (S.bundle.liftedTransition a b x).1) (fun a b x => (S.bundle.liftedTransition a b x).1) (fun _ _ _ _ => rfl))
  have hYi₃ : S.passiveBundle.negativeActionCocycle.IsConstantBundleMap S.bundle.equationCocycle (orthogonalSumProd 0 S.passiveInclusion) := isConstantBundleMap_orthogonalSum_inr hVι'M
  obtain ⟨y11, y12, y13, y21, y22, y23, y31, y32, y33⟩ :=
    selfDualTensorMap_orthogonalSum_projection_inclusion_eq _ _ _ _ _ _ _ _ h11 h12 h21 h22 g11 g13 g31 g33
  obtain ⟨Pb₁, Pb₂, Pb₃, Ib₁, Ib₂, Ib₃, hPb₁, hPb₂, hPb₃, hb⟩ :=
    exists_completedLevelEquiv_prod_three_of_fibreSplitting (σ := S.equationScale) (σ₁ := S.subEquationScale) (σ₂ := σy) (σ₃ := σt) kv.2.1 kv₁.2.1 hκy bq.negativeActionCocycle_isOrthogonalCocycle S.realization.isGeometric.equationScale_isEquivalentToCoordinateNorm S.reducedRealization.isGeometric.equationScale_isEquivalentToCoordinateNorm
      hσy hσt _ _ _ _ _ _ hYa₁ hYa₂ hYa₃ hYi₁ hYi₂ hYi₃ (selfDualTensorMap_orthogonalSum_inclusion_projection_add_eq _ _ _ _ _ _ _ _ hs hu)
      y11 y12 y13 y21 y22 y23 y31 y32 y33
  obtain ⟨Pl₁, Pl₂, Il₁, Il₂, hPl₁, hPl₂, hl⟩ :=
    exists_completedLevelEquiv_prod_two_of_fibreSplitting (σ := S.infinitesimalScale) (σ₁ := S.subInfinitesimalScale) (σ₂ := σl) kv.2.2.1 kv₁.2.2.1 htr S.realization.isGeometric.infinitesimalScale_isEquivalent S.reducedRealization.isGeometric.infinitesimalScale_isEquivalent hσl
      _ _ _ _ hAr hAc hAi hAe hs h11 h12 h21 h22
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨Lw, hLw⟩, ⟨L2, w2, -, -, hAA⟩⟩ :=
    (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hpas
  have hAh : S.bundle.fibreAlgebraCocycle.IsConstantBundleMap S.reducedBundle.fibreAlgebraCocycle Lw := (hAA X 𝒜 S.bundle S.reducedBundle hres).1 Lw hLw
  obtain ⟨TA, hTA⟩ := (((Fact.out : CompletedSpaceExtensionExists) X 𝒜 _ S.bundle.fibreAlgebraCocycle S.algebraScale kv.2.2.2.1 S.realization.isGeometric.algebraScale_isEquivalent).2 _ S.reducedBundle.fibreAlgebraCocycle S.subAlgebraScale
    kv₁.2.2.2.1 S.reducedRealization.isGeometric.algebraScale_isEquivalent).1 Lw hAh (7 + 2) (7 + 2) le_rfl
  have hLwf : (⇑Lw) = FibreAlgebra.restrict S.factorMap S.reducedInclusion S.reducedProjection := funext hLw
  obtain ⟨ea, hea, hea'⟩ := ha (7 + 1)
  obtain ⟨eb, heb, heb'⟩ := hb 7
  obtain ⟨el, hel, hel'⟩ := hl (7 + 2)
  obtain ⟨ec, hec, hec'⟩ := hl 7
  refine ⟨⟨σb, σy, σl, σs, σt, ea, eb, el, ec, TA⟩, ⟨hσb, hσy, hσl, hσs, hσt⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pa₁ hPa₁ _ _ fun u => congrArg Prod.fst (hea u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pa₂ hPa₂ _ _ fun u => congrArg (fun p => p.2.1) (hea u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pa₃ hPa₃ _ _ fun u => congrArg (fun p => p.2.2) (hea u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pb₁ hPb₁ _ _ fun u => congrArg Prod.fst (heb u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pb₂ hPb₂ _ _ fun u => congrArg (fun p => p.2.1) (heb u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pb₃ hPb₃ _ _ fun u => congrArg (fun p => p.2.2) (heb u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pl₁ hPl₁ _ _ fun u => congrArg Prod.fst (hel u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pl₂ hPl₂ _ _ fun u => congrArg Prod.snd (hel u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pl₁ hPl₁ _ _ fun u => congrArg Prod.fst (hec u)
  · exact extendsFibreMap_of_apply_toCompletedLevel _ Pl₂ hPl₂ _ _ fun u => congrArg Prod.snd (hec u)
  · exact hLwf ▸ hTA
  · exact fun u v w => ⟨Ia₁ u + Ia₂ v + Ia₃ w, hea' u v w⟩
  · exact fun u v w => ⟨Ib₁ u + Ib₂ v + Ib₃ w, heb' u v w⟩
  · exact fun u v => ⟨Il₁ u + Il₂ v, hel' u v, hec' u v⟩
end

theorem compatibleSplittingExists_holds [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact PassiveBlockFibreAlgebra] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    [Fact ExistsCoordinateScale] : CompatibleSplittingExists := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS
  exact CompletedSpaceSplitting.exists_completedSpaceSplitting_isCompatible S hS

instance instFactSplittingExists
    [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] [Fact PassiveBlockFibreAlgebra] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact ExistsCoordinateScale] :
    Fact CompatibleSplittingExists := ⟨compatibleSplittingExists_holds⟩

end MonopoleEquations
