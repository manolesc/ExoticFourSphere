import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignDeformationOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

set_option maxHeartbeats 1600000 in
theorem orientationActionSign_deformationOperator_zero_eq_one [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact DeformationOperatorProperties]
    [Fact FibreAlgebraOperationsContinuousLinear] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact BundleCocyclesOrthogonal] [Fact OrientationActionSignCalculus]
    [Fact GaugeGroupPreservesOrientation] [Fact OrientationSignWellDefined] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms]
    (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem) (hg : 𝒟.IsGeometric 𝒮) (k : ℕ) (hk : 7 ≤ k)
    (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2))
    (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hO : P.PreservesSpinorOrientation) (t : ℝ) (g : B.fibreAlgebraCocycle.smoothSections) (hgm : g ∈ 𝒮.gaugeGroup) (γ : G)
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) :
    orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1 := by
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 hg
  obtain ⟨h, hgau, hgh⟩ := (hg.mem_gaugeGroup_iff g).1 hgm
  have hval := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hV k hk J G 𝒢 val hR
  obtain ⟨-, -, haX, haY, haL, -⟩ := hval.2.1 g γ hγ
  obtain ⟨-, -, -, -, -, hDF, hδ⟩ := hval.2.2.2.2 t 0
  obtain ⟨hWv, T, Ts, pL, pY, iL, iY, hT, -, -, hdef, hpLT, hpYT, -, hdpL, hdpY, hdiL, hdiY, -, hpw,
    hsplit, hpiL, hpiY⟩ := (Fact.out : DeformationOperatorSplitting) X 𝒜 r s V P hP B 𝒟 𝒮 hg t 0
  obtain ⟨hXv, hYv, hAdv, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have cxW := (Fact.out : ExistsCoordinateScale) X 𝒜 _ _ hWv
  have e2 := cxW.1 (𝒟.metric t).frameGeometry
  refine e2.elim fun σW hσW => ?_
  have hcoW := hσW.1
  have hTb : 𝒮.configScale.IsBoundedLinear σW (k + 1) k T := isBoundedLinear_succ_of_isFirstOrderOp _ _ hXv hWv _ _ hg.configScale_isEquivalentToCoordinateNorm hcoW T _ hT k
  have hpYb : σW.IsBoundedLinear 𝒮.equationScale k k pY := isBoundedLinear_of_isZerothOrderDiffOp _ _ hWv hYv _ _ hcoW hg.equationScale_isEquivalentToCoordinateNorm pY hdpY k
  have hpLb : σW.IsBoundedLinear 𝒮.infinitesimalScale k k pL := isBoundedLinear_of_isZerothOrderDiffOp _ _ hWv hAdv _ _ hcoW hg.infinitesimalScale_isEquivalent pL hdpL k
  have hiYb : 𝒮.equationScale.IsBoundedLinear σW k k iY := isBoundedLinear_of_isZerothOrderDiffOp _ _ hYv hWv _ _ hg.equationScale_isEquivalentToCoordinateNorm hcoW iY hdiY k
  have hiLb : 𝒮.infinitesimalScale.IsBoundedLinear σW k k iL := isBoundedLinear_of_isZerothOrderDiffOp _ _ hAdv hWv _ _ hg.infinitesimalScale_isEquivalent hcoW iL hdiL k
  have hcf := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 hg t).1 0
  have hrep := (algebraicIndex_eq_deformationPair_index hP B (𝒟.metric t) (𝒟.coupling t) _ hcf T hdef).2
  have hOG := (Fact.out : GaugeGroupPreservesOrientation) X 𝒜 r s V P B (𝒟.metric t) hP hO k h hgau
  have hCv := ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B (𝒟.metric t) hP).2.1
  have hCE := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 (𝒟.metric t).frameGeometry _ _ B.deformationPair hCv).2 T hrep
  have hFr : IsFiniteIndex (𝒮.configScale.continuousExtension σW (k + 1) k T) := ((hCE.2.1 𝒮.configScale σW hg.configScale_isEquivalentToCoordinateNorm hcoW).hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hα : ∀ u v : B.configCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a,
      v.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.adjointAction (h a x))) (P.groupAction (h a x)) (u.1 a x)) →
      𝒢.configurationAction γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) v := fun u v huv =>
    (configurationAction_toCompletedLevel 𝒮 k hk 𝒢 γ g haX hV.configRep_isTameBilinear u).trans (congrArg _ (configurationAction_eq_of_pointwise hP hg g h hgh u v huv))
  have hts := hOG.2
  unfold CompatibleMetric.deformationSign at hts
  have key := orientationActionSign_deformationOperator_of_splitting 𝒮 σW k 𝒢 t 0 (map_zero _) γ T pY pL iY iL hTb hpYb hpLb hiYb hiLb hsplit hpiL
    hpiY (𝒮.linearizedEquation t 0) (𝒮.sliceOperator t 0) (fun u => (LinearMap.congr_fun hpYT u).symm)
    (fun u => (LinearMap.congr_fun hpLT u).symm) hDF hδ (𝒮.equationRep g) (𝒮.infinitesimalGaugeRep g)
    (equationAction_toCompletedLevel 𝒮 k hk 𝒢 γ g haY hV.equationRep_isTameBilinear) (gaugeFixingAction_toCompletedLevel 𝒮 k hk 𝒢 γ g haL hV.infinitesimalGaugeRep_isTameBilinear) hFr 1
    (fun β hβ' => by
      have hc := ((Fact.out : OrientationSignWellDefined) X 𝒜 (𝒟.metric t).frameGeometry _ _ B.deformationPair hCv _ _ k hOG.1 𝒮.configScale σW T hg.configScale_isEquivalentToCoordinateNorm
        hcoW hrep).2 (𝒢.configurationAction γ) β hα (fun u v huv => hβ' u v
          (equationAction_eq_of_pointwise hP hg g h hgh pY (fun w a x hx => (hpw w a x hx).2) u v huv)
          (infinitesimalGaugeRep_eq_of_pointwise hP hg g h hgh pL (fun w a x hx => (hpw w a x hx).1) u v huv))
      exact ⟨hc.1, hc.2.trans hts⟩)
  exact key

end
end DeformationOrientationSign
end MonopoleEquations
