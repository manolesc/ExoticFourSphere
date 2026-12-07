import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffTransverseZero

theorem contDiff_sub_one_and_transverse_zero (f : InterpolationProfile) : ContDiff ℝ ∞ (fun x => f.decreasingProfile x - 1) ∧ 0 < f.unitLevelPoint ∧ f.unitLevelPoint < f.halfLevelPoint ∧
    (fun x => f.decreasingProfile x - 1) f.unitLevelPoint = 0 ∧ deriv (fun x => f.decreasingProfile x - 1) f.unitLevelPoint < 0 ∧
    ∀ x, x < f.halfLevelPoint → (fun x => f.decreasingProfile x - 1) x = 0 → x = f.unitLevelPoint := by
  obtain ⟨h2, h23, h30, -⟩ := f.thresholds_pos_lt
  have hanti : StrictAntiOn f.decreasingProfile (Iic f.transitionPoint) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic f.transitionPoint) f.contDiff_profiles.1.continuous.continuousOn ?_
    intro x hx
    rw [interior_Iic] at hx
    exact f.deriv_profile_neg_of_lt x hx
  refine ⟨f.contDiff_profiles.1.sub contDiff_const, h2, h23, ?_, ?_, ?_⟩
  · simp [f.profile_values_at_thresholds.1]
  · rw [deriv_sub_const]
    exact f.deriv_profile_neg_of_lt _ (h23.trans h30)
  · intro x hx h0
    have h1 : f.decreasingProfile x = f.decreasingProfile f.unitLevelPoint := by rw [f.profile_values_at_thresholds.1]; simp only at h0; linarith
    exact hanti.injOn (show x ∈ Iic f.transitionPoint from (hx.trans h30).le)
      (show f.unitLevelPoint ∈ Iic f.transitionPoint from (h23.trans h30).le) h1

end CutoffTransverseZero
open CutoffTransverseZero

theorem geometricProduct_holds [Fact CompatibleSplittingExists] [Fact GaugeGroupSurjective] [Fact CompatibleComponentDataExists] [Fact LinearDataAdmissible] [Fact ComponentActionSplits] [Fact ComponentComplexEquivariant]
    [Fact ComponentExpCompatible] [Fact ForallScalarCondition] [Fact ForallDirectionCondition] [Fact ForallMapCondition] [Fact ForallDifferenceCondition] [Fact ForallAdjointCondition] [Fact ForallCurvatureCondition] [Fact ForallZeroCondition]
    [Fact DegreeProductFormula] [Fact TransportPreservesOrientedDegree] [Fact RealizationPerturbationAdmissible] [Fact OrientedCompletionRealizationZeroSet] : DegreeProductProperty := by
  intro X _ _ _ _ _ _ _ 𝒜 hconn r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS n hn
  obtain ⟨Y, hY⟩ := (Fact.out : CompatibleSplittingExists) X 𝒜 hconn r s s₁ V V₁ W S hS
  obtain ⟨D, hD⟩ := (Fact.out : CompatibleComponentDataExists) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hP₁ : S.reducedRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have hG₁ : (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).IsOrientedIndexZero S.reducedRealization.referenceOperator :=
    (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s₁ V₁ S.reducedRep hP₁ S.reducedBundle S.reducedPath S.reducedTimeSet S.reducedRealization S.pointwisePerturbation hS.pointwisePerturbation_isEquivariant.1).2 S.reducedDomain hS.reducedDomain_isAdmissible.1).2.2
  have hG0 : S.realization.extendedSystem.IsOrientedIndexZero (augmentedLinearMap S.realization.stabilizedLinearization) :=
    ((Fact.out : OrientedCompletionRealizationZeroSet) X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.extension S.timeSet S.realization hS.extension_isAdmissible).1
  have htr := (Fact.out : TransportPreservesOrientedDegree) _ _ _ _ _ _ _ _ _ S.realization.extendedSystem Y.configEquiv (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) Y.infinitesimalEquiv Y.infinitesimalEquivLower
    (augmentedLinearMap S.realization.stabilizedLinearization) hG0
  have hprod : D.IsProductDecomposition (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time := by
    have a := (Fact.out : ComponentActionSplits) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have cx := (Fact.out : ComponentComplexEquivariant) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have sc := (Fact.out : ForallScalarCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have di := (Fact.out : ForallDirectionCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have ad := (Fact.out : ForallAdjointCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have ze := (Fact.out : ForallZeroCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
    have grp := (Fact.out : GaugeGroupSurjective) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY
    refine
      { linearData_spec := (Fact.out : LinearDataAdmissible) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
        action_eq := a.1
        equationAction_eq := a.2
        groupProjection_surjective := ?_
        projection_expMap := (Fact.out : ComponentExpCompatible) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
        fiberAction_complex_isometric := cx.1
        fiberAction_scalar_of_trivial := sc.1
        exists_fiberAction_eq_circle := sc.2
        contDiff_fiberOperator := di.1
        isFiniteIndex_fiberOperator := di.2
        zeroNeighborhood_isOpen_invariant := cx.2
        fieldEquation_eq := (Fact.out : ForallMapCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
        gaugeFixing_eq := (Fact.out : ForallDifferenceCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
        gaugeFixing_adjoint := ad.1
        fiber_gaugeFixing_adjoint := ad.2.1
        infinitesimalAction_one_eq_complexStructure := ad.2.2
        radialProfile_nondegenerate_zero := ?_
        mem_domain_of_injective_of_stabilizer := (Fact.out : ForallCurvatureCondition) X 𝒜 hconn r s s₁ V V₁ W S hS Y hY D hD
        base_zeroSet_subset_zeroNeighborhood := ze.1
        zeroSet_mem_zeroNeighborhood_domain_bounded := ze.2 }
    · intro g₁
      obtain ⟨g, hg⟩ := grp.2.1 g₁
      exact ⟨g, S.reducedRealization.isLevelCompletion.val_injective (by rw [hD.val_gaugeMap_eq_projection g, hg])⟩
    · obtain ⟨h1, h2, h3⟩ := hD.cutoff_and_constants_eq
      rw [h1, h2, h3]
      exact contDiff_sub_one_and_transverse_zero S.profile
  have hG : Y.productGaugeSystem.IsOrientedIndexZero (fun t => conjugate Y.configEquiv (((Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))).prodCongr Y.infinitesimalEquivLower).prodCongr
      (.refl ℝ (RealCoordinateSpace 0))) (augmentedLinearMap S.realization.stabilizedLinearization t)) := htr.1
  rcases (Fact.out : DegreeProductFormula) _ _ _ _ _ _ _ _ _ _ _ _ D (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time S.reducedRealization.referenceOperator _
    hG₁ hG hprod n hn with h | h
  · exact Or.inl ((htr.2.2 S.time n).1 h)
  · exact Or.inr ((htr.2.2 S.time (-n)).1 h)

instance instFactDegreeProductProperty
    [Fact CompatibleSplittingExists] [Fact GaugeGroupSurjective] [Fact CompatibleComponentDataExists] [Fact LinearDataAdmissible] [Fact ComponentActionSplits] [Fact ComponentComplexEquivariant]
    [Fact ComponentExpCompatible] [Fact ForallScalarCondition] [Fact ForallDirectionCondition] [Fact ForallMapCondition] [Fact ForallDifferenceCondition] [Fact ForallAdjointCondition] [Fact ForallCurvatureCondition] [Fact ForallZeroCondition]
    [Fact DegreeProductFormula] [Fact TransportPreservesOrientedDegree] [Fact RealizationPerturbationAdmissible] [Fact OrientedCompletionRealizationZeroSet] : Fact DegreeProductProperty := ⟨geometricProduct_holds⟩

end MonopoleEquations
