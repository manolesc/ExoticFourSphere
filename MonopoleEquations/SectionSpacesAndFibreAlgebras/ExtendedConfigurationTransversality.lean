import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtendedLinearizedEquation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)

theorem transverse_of_zero_of_surjective (hGD : GeometricSystemCorrespondence) (hGT : GeometricThickeningFormulas) (hMk : LocalOperatorsExist) (hK : BundleCocyclesOrthogonal) (hMA : IntegralPropertiesHold) (hBA : HasAssociatedBundleCocycles)
    (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) {Θ : B.SectionThickening p.numWords} (hΘ : 𝒟.IsGeometricThickening p Θ)
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints} (hσ : 𝒟.IsGeometricExtension p.extension σ κ)
    (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) (hz : Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ)
    (hon : (𝒟.thickenedState t u ξ).LinearizationSurjective (𝒟.metric t) (𝒟.coupling t)) : Θ.IsExtendedTransverse 𝒮 σ κ p.constraintIndex t u ξ := by
  intro y h c
  obtain ⟨u', hu', ξ', hξ', hY, hH, hK'⟩ := hon y.1 y.2 h.1 h.2 fun j => c j
  let v : B.configCocycle.smoothSections := ⟨u', hu'⟩
  let η : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords := (⟨ξ'.1, hξ'⟩, ξ'.2)
  obtain ⟨hPz, -, hev, hder, hPapp, -⟩ := hGT X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ t u
  obtain ⟨y', h', hy', hh', hpt⟩ := hder ξ v
  obtain ⟨F', hF', hF'pt⟩ := exists_hasDirectionalDeriv_extensionTerm 𝒟 hMk hK hMA hBA hP 𝒮 h𝒮 hx hσ t u v
  have hD := fst_eq_chiralOperator_of_isExtendedZero 𝒟 hGD hGT hP 𝒮 h𝒮 hp hΘ hσ t u ξ hz
  refine ⟨v, η, y' - F', h', _, hasDirectionalDerivAtLevelZero_sub hy' hF', hh', hasDerivAt_constraint 𝒟 hMA hBA hP hx hσ t u v, ?_, ?_, ?_⟩
  · refine smoothSections_ext fun a x hxa => ?_
    have hy := hY a hxa
    simp only [Submodule.coe_sub, Pi.sub_apply]
    rw [← hy, linearizedEquation_apply_of_isGeometric 𝒟 hGD hP 𝒮 h𝒮 t u v a x hxa, (hpt a x hxa).1, hF'pt a x hxa, hev η a x hxa]
    apply orthogonalSum_ext
    · simp only [WithLp.sub_fst, fst_toLp, StabilizedConfiguration.linearizedFieldEquations, orthogonalSumMk, BlockWeightedExtension.curvatureEquationDeriv, DeformationPath.thickenedState]
      rw [scaledMomentMap_comm P (𝒟.coupling t) hP ((v.1 a x).snd) ((u.1 a x).snd), two_smul]
      show _ = (codiffSelfDualOperator ((𝒟.metric t).frame a) (adjointConnection ((𝒟.configuration t u.1).potential a)) (fun y => (u' a y).fst) x).snd -
        P.scaledMomentMap (𝒟.coupling t) (p.extension.weightOperator (p.extension.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) (u' a x).snd) ((u.1 a x).snd) -
        P.scaledMomentMap (𝒟.coupling t) (p.extension.weightOperator (p.extension.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) ((u.1 a x).snd)) (u' a x).snd -
        P.scaledMomentMap (𝒟.coupling t) (p.extension.weightDeriv (𝒟.metric t) (𝒟.configuration t u.1) u' ((u.1 a x).snd)) ((u.1 a x).snd) -
        (p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 u' a x).snd.snd - (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ'.2.2 a x).snd.snd
      abel
    · simp only [WithLp.sub_snd, snd_toLp, StabilizedConfiguration.linearizedFieldEquations, orthogonalSumMk, DeformationPath.thickenedState]
      show _ = P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (fun y => (u' a y).snd) x +
        ∑ i, P.symbol i (P.infinitesimalAction ((u' a x).fst i) ((u.1 a x).snd)) - ξ'.1 a x
      rw [sub_zero, sub_zero]
  · refine smoothSections_ext fun a x hxa => ?_
    have hh := hH a hxa
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [← hh, (hpt a x hxa).2, hPapp a x hxa η, hD a x hxa]
    simp only [StabilizedConfiguration.linearizedAdjointEquation, DeformationPath.thickenedState]
    show _ = P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (ξ'.1 a) x -
      ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u' a x).fst i)
        (P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x)) -
      (p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 u' a x).fst - (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ'.2.1 a x).fst
    abel
  · intro j
    have e := congrFun hK' j
    simp only [StabilizedConfiguration.linearizedConstraints, DeformationPath.thickenedState] at e
    simpa using e

end ExtendedConfigurationCorrespondence
end MonopoleEquations
