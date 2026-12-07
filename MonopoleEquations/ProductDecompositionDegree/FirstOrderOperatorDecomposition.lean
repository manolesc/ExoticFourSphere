import MonopoleEquations.ProductDecompositionDegree.ChiralOperatorIndexTwo
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralOperatorFiniteIndex

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def symbolActionBilinear (Q : QuaternionicRepresentation r s W) : ConfigurationFibre r s V →L[ℝ] W →L[ℝ] W :=
  ∑ i : Fin 4, ContinuousLinearMap.compL ℝ W W W (Q.symbol i) ∘L Q.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i ∘L
    orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V

theorem sumGammaRhoAction_apply (Q : QuaternionicRepresentation r s W) (u : ConfigurationFibre r s V) (v : W) :
    symbolActionBilinear Q u v = ∑ i, Q.symbol i (Q.infinitesimalAction (u.fst i) v) := by
  simp [symbolActionBilinear]; rfl

theorem componentData_firstOrderProperties (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) (hIS : IndexStability) (hCD : CoordinateScaleDifferentialBounds)
    (hR : CoordinateScaleCompactInjective) (hM : LocalOperatorsExist) (hKV : BundleCocyclesOrthogonal) (hCP : BundlePairAxioms) (hDR : ExistsOperatorsWithSymbols) (hCE : OperatorsWithSymbolElliptic)
    (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting) (hY : Y.IsCompatible) (D : Y.ComponentData) (hD : Y.IsCompatibleData D) :
    D.IsIndexTwoClosedRangeFamily := by
  obtain ⟨D₀, Bl, hD₀, hBl, hDr⟩ := hD.passiveDeriv_eq_local_add_bilinear
  have hpas := hS.isSplitWithCircleFactor
  have hQ : S.passiveRep.IsQuaternionicUnitary := hpas.isQuaternionicUnitary.2.2
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hpas.isQuaternionicUnitary.1
  have hJ := isEquivariantComplexStructure_rho_circleGenerator S.passiveRep hQ S.circleFactor hpas.infinitesimalAction_circle_sq_eq_neg_one hpas.groupAction_commute_circleGenerator
  have hKX : S.bundle.configCocycle.IsOrthogonalCocycle := (hKV X 𝒜 r s V S.jointRepresentation hP S.bundle).1
  have hval := (hCP X 𝒜 r s W S.passiveRep S.passiveBundle S.passiveMetric hQ).1
  have hvP : S.passiveBundle.positiveActionCocycle.IsOrthogonalCocycle := hval.isOrthogonalCocycle_source
  have hvM : S.passiveBundle.negativeActionCocycle.IsOrthogonalCocycle := hval.isOrthogonalCocycle_target
  obtain ⟨-, -, -, hcs, hct⟩ := hY.scales_admissible
  have hcX : IsEquivalentToCoordinateNorm S.configScale := S.realization.isGeometric.configScale_isEquivalentToCoordinateNorm
  have hBl' : ExtendsPointwiseBinaryMap S.configScale Y.passivePositiveScale Y.passiveNegativeScale (7 + 1) (7 + 1) 7 (fun v w => symbolActionBilinear (V := V) S.passiveRep v w)
      (fun z x => Bl z x) := by
    have : (fun v w => symbolActionBilinear (V := V) S.passiveRep v w) =
        fun (u : ConfigurationFibre r s V) v => ∑ i, S.passiveRep.symbol i (S.passiveRep.infinitesimalAction (u.fst i) v) :=
      funext fun u => funext fun v => sumGammaRhoAction_apply S.passiveRep u v
    rw [this]; exact hBl
  obtain ⟨hK1, hK2⟩ := isFiniteRankLimit_apply_and_flip_of_extendsPointwise hE hI hC hCD hR hKX hvP hvM hcX hcs hct _ Bl hBl'
  have hBJ := apply_comp_comm_of_extendsPointwiseBinaryMap hE hM hvM _ Bl hBl' _ _ D.complexStructure D.targetComplexStructure hD.isLinearData.configComplexStructure_isPointwise hD.isLinearData.equationComplexStructure_isPointwise
    (fun v w => by rw [sumGammaRhoAction_apply, sumGammaRhoAction_apply]; exact sum_gamma_rho_comm_complexStructure hJ _ _)
  have hpot : S.passiveMetric.IsConnection (S.path.referencePotential S.time) :=
    ⟨(S.path.isConnection_referencePotential S.time).smooth, fun a b x hx => by
      rw [hS.frame_eqOnTargets.2, hS.isRestriction_and_liftedTransition_eq.2]; exact (S.path.isConnection_referencePotential S.time).eq_transitionPotential a b x hx⟩
  obtain ⟨T, hT, hTD, hF, hi⟩ :=
    exists_chiralOperator_finiteIndex_eq_two hE hM hDR hCP hCE hQ S.passiveMetric S.metric.frame (S.path.referencePotential S.time) hS.frame_eqOnTargets.2 hpot hcs hct hS.passive_index_eq_two D₀ hD₀
  have hDJ := chiralOperator_extension_comm_complexStructure hE hM hvM hJ _ _ T hT D₀ hTD D.complexStructure D.targetComplexStructure hD.isLinearData.configComplexStructure_isPointwise hD.isLinearData.equationComplexStructure_isPointwise
  let Lw : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1)) →L[ℝ] S.configScale.CompletedLevel (7 + 1) :=
    (Y.configEquiv.symm : (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) →L[ℝ] S.configScale.CompletedLevel (7 + 1)) ∘L
      ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0))
  have hDr' : ∀ w, D.fiberOperator w = D₀ + Bl (Lw w) := fun w => by rw [hDr w]; rfl
  exact finiteIndex_properties_of_affine_compactPerturbation hC hIS D.fiberOperator D₀ Bl Lw D.complexStructure D.targetComplexStructure hDr' hF hi hDJ hBJ hK1 hK2
end
end ChiralOperatorFiniteIndex

theorem firstOrderOperator_decomposition [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleCompactInjective] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] : ForallDirectionCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  exact ChiralOperatorFiniteIndex.componentData_firstOrderProperties Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out S hS Y hY D hD

instance instFactCoupledOperatorElliptic
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleCompactInjective] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] :
    Fact ForallDirectionCondition := ⟨firstOrderOperator_decomposition⟩

end MonopoleEquations
