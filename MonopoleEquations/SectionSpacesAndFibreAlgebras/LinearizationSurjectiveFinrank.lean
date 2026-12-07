import MonopoleEquations.SectionSpacesAndFibreAlgebras.ThickenedKernelDimension
import MonopoleEquations.SectionSpacesAndFibreAlgebras.IndexPathInvariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open ThickenedKernelDimension Module

theorem linearization_onto_and_finrank [Fact GeometricSystemExists] [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExistsPrimalDecomposition]
    [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic]
    [Fact IndexSignAdditive] [Fact IndexStability] : ThickeningDimensionFormula := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 p hp Θ hΘ t u hO
  have hCoc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hBA : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hMA : HasSmoothOperations := @Fact.out HasSmoothOperations _
  obtain ⟨𝒮, h𝒮⟩ := (Fact.out : GeometricSystemExists) X 𝒜 r s V P hP B 𝒟
  have h0 := isSmoothConfigurationSection_configuration Fact.out Fact.out hP 𝒟 t u
  have hU : ∀ γ, p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) γ ∈ B.positiveFieldCocycle.smoothSections :=
    ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B (𝒟.metric t) hP p.shift _ hp.1 h0).2 p rfl hp
  have hAd : B.adjointCocycle.IsOrthogonalCocycle := (hBA (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B (𝒟.metric t) hP
  have hCV : (B.codiffSelfDualPair B.adjointCocycle).IsAnticommutingSymbol (𝒟.metric t).frameGeometry := (hCP.2.2.1 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle hAd).1
  have hconn := (hMA (𝒟.metric t) (𝒟.coupling t) hP).adjointConnection_isMetricConnection h0.1.isConnection
  obtain ⟨T, Ts, hRep, hT, -, hadj⟩ :=
    ((Fact.out : ExistsOperatorsWithSymbols) X 𝒜 r s V P B (𝒟.metric t) hP).2.2 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle _ hAd hconn
  have hCE := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 (𝒟.metric t).frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) hCV).2 T hRep
  obtain ⟨hFin, -, -⟩ := hCE.2.2 Ts hadj
  let T' : B.cotangentAdjointCocycle.smoothSections →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections := T
  have hT' : ∀ α a, ∀ x ∈ 𝒜.chartTarget a,
      (T' α).1 a x = codiffSelfDualOperator ((𝒟.metric t).frame a) (adjointConnection ((𝒟.configuration t u.1).potential a)) (α.1 a) x := hT
  have : FiniteDimensional ℝ (LinearMap.ker T') := hFin
  have hs := exists_add_gaugeAlgebraComponentSection_eq hCoc Fact.out hP p hp _ _ h0 hO hU T' hT'
  obtain ⟨-, -, hdim, hsplit⟩ := finrank_pullbackSubmodule hs
  have hdT := tangentDim_eq_finrank_ker hCoc p _ _ hU T' hT'
  have hq := le_finrank_ker_mkQ_range_comp hCoc p hp _ _ hU T'
  have hind : InnerProductScale.algebraicIndex T' = (𝒟.metric t).codiffSelfDualIndex B.adjointCocycle := hCE.1
  refine ⟨thickeningData_surjective_of_isBlockwiseSurjective hCoc Fact.out Fact.out hP 𝒟 𝒮 h𝒮 p hp Θ hΘ t u h0 hO, ?_, ?_, ?_, ?_⟩
  · rw [hdT, hdim, ← hind]; unfold InnerProductScale.algebraicIndex; ring
  · rw [hdT, hsplit]; exact hq.trans (Nat.le_add_left _ _)
  · exact ((Fact.out : IndexSignAdditive) X 𝒜 (𝒟.metric t).frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) hCV _ _ B.spinorPair hCP.1).2.1
  · intro t'
    have hGV := (Fact.out : GeometricThickeningAdmissibleWithIndex) X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ
    have h := index_eq_of_path Fact.out Θ.sectionScale Θ.targetScale Θ.operator.baseOperator hGV.1.operator_isValid.1 hGV.1.hasEllipticRegularity t t'
    rw [hGV.2 t', hGV.2 t] at h
    exact neg_inj.1 h

instance instFactThickeningDimensionFormula
    [Fact GeometricSystemExists] [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact GeometricThickeningAdmissibleWithIndex] [Fact ExistsPrimalDecomposition]
    [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact BundlePairAxioms] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic]
    [Fact IndexSignAdditive] [Fact IndexStability] : Fact ThickeningDimensionFormula := ⟨linearization_onto_and_finrank⟩

end MonopoleEquations
