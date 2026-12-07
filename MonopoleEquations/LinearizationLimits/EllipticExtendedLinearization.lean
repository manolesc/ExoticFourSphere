import MonopoleEquations.LinearizationLimits.ExtendedLinearizationOrderZeroTerms
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def spinorComponent (u : 𝒜.LocalFamily (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))) : 𝒜.LocalFamily V := fun a x => (u a x).fst.fst
theorem spinorComponent_eq (u : 𝒜.LocalFamily (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))) : spinorComponent u = fun a x => (u a x).fst.fst := rfl

set_option maxHeartbeats 1600000 in
theorem exists_linearMap_wordCombination (hCA : HasSmoothSectionCalculus) (hVS : WordValuesAreSections) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B)
    (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfigurationSection c) :
    ∃ Wo : (StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections, ∀ c' cF a, ∀ x ∈ 𝒜.chartTarget a,
      (Wo (c', cF)).1 a x = orthogonalSumMk (orthogonalSumMk (-(p.wordCombination M c c' a x).fst) (orthogonalSumMk 0 (-(p.wordCombination M c cF a x).snd.snd))) 0 := by
  have hv : ∀ i, B.positiveFieldCocycle.IsSmoothSection (M.wordValue p.shift c (p.word i)) := fun i =>
    ((hVS r s V X P 𝒜 B M hP p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).1.1
  let w1 : Fin p.numWords → (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections := fun i => sectionOfIsSmoothSection hCA M.frameGeometry (κ := B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle)
    (fun a x => orthogonalSumMk (orthogonalSumMk (-(M.wordValue p.shift c (p.word i) a x).fst) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) (0 : DeformationTargetFiber r s V))
    (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_neg hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry (hv i)))
      (isSmoothSection_zero hCA M.frameGeometry)) (isSmoothSection_zero hCA M.frameGeometry))
  let w2 : Fin p.numWords → (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections := fun i => sectionOfIsSmoothSection hCA M.frameGeometry (κ := B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle)
    (fun a x => orthogonalSumMk (orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (-(M.wordValue p.shift c (p.word i) a x).snd.snd))) (0 : DeformationTargetFiber r s V))
    (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry
      (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_neg hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (hv i))))))
      (isSmoothSection_zero hCA M.frameGeometry))
  refine ⟨∑ i, ((EuclideanSpace.proj i : StandardInnerSpace p.numWords →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.fst ℝ (StandardInnerSpace p.numWords) (StandardInnerSpace p.numWords)).smulRight (w1 i) +
    ∑ i, ((EuclideanSpace.proj i : StandardInnerSpace p.numWords →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.snd ℝ (StandardInnerSpace p.numWords) (StandardInnerSpace p.numWords)).smulRight (w2 i), fun c' cF a x hx => ?_⟩
  have h1 : ∀ i, (w1 i).1 a x = orthogonalSumMk (orthogonalSumMk (-(M.wordValue p.shift c (p.word i) a x).fst)
      (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) (0 : DeformationTargetFiber r s V) := fun i => sectionOfIsSmoothSection_apply hCA M.frameGeometry _ _ hx
  have h2 : ∀ i, (w2 i).1 a x = orthogonalSumMk (orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (-(M.wordValue p.shift c (p.word i) a x).snd.snd)))
      (0 : DeformationTargetFiber r s V) := fun i => sectionOfIsSmoothSection_apply hCA M.frameGeometry _ _ hx
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, h1, h2, smul_orthogonalSumMk, smul_zero, smul_neg, sum_orthogonalSumMk, Finset.sum_const_zero, orthogonalSumMk_add,
    add_zero, zero_add, ThickeningChoice.wordCombination, fst_sum, snd_sum, fst_smul, snd_smul, Finset.sum_neg_distrib]
  rfl

set_option maxHeartbeats 1600000 in
theorem exists_elliptic_extended_linearization (hD : BundleMapOrderZeroWithAdjoint) (hO : OrderZeroOperatorCalculus) (hCA : HasSmoothSectionCalculus) (hDG : DeformationOperatorGlobalProperties) (hDA : DeformationOperatorLocalCalculus) (hMet : HasSmoothOperations)
    (hMA : IntegralPropertiesHold) (hDV : WordValueDerivIsOrderZero) (hCo : ExistsCoordinateScale) (hGr : ExistsResolventOnSections) (hVS : WordValuesAreSections) (hsymmEll : FirstOrderSymmetricIsElliptic)
    (hEA : EllipticOrderZeroPerturbation) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ)
    (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P) (hc : M.IsSmoothConfigurationSection z.configuration) :
    ∃ (σS : InnerProductScale (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections) (σS' : InnerProductScale (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
      (T : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
      (Ts : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections)
      (Wo : (StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections),
      IsEquivalentToCoordinateNorm σS ∧ IsEquivalentToCoordinateNorm σS' ∧ ZerothInnerEqIntegral M.frameGeometry σS ∧ ZerothInnerEqIntegral M.frameGeometry σS' ∧ σS.IsAdmissible ∧ σS'.IsAdmissible ∧
      InnerProductScale.IsElliptic σS σS' T Ts ∧
      ∀ u c' cF a, ∀ x ∈ 𝒜.chartTarget a,
        ((T u + Wo (c', cF)).1 a x).fst.fst = z.linearizedAdjointEquation M (configurationPart u.1) (spinorComponent u.1, c', cF) a x ∧
        ((T u + Wo (c', cF)).1 a x).fst.snd.snd = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).fst ∧
        ((T u + Wo (c', cF)).1 a x).snd.fst = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).snd := by
  obtain ⟨hWpV, hnegOrthV, -, -, -, -, -, -, -, hSV, hS'V⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨Dp, Dm, T0, hops, hDp, hDm, hsc⟩ := hGr r s V X P 𝒜 B M hP 1 z.configuration.potential one_pos hc.1.isConnection
  obtain ⟨τp, hτpc, hτpl⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hWpV
  obtain ⟨τm, hτmc, hτml⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hnegOrthV
  obtain ⟨σS, hSc, hSl⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hSV
  obtain ⟨σS', hS'c, hS'l⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hS'V
  have hell := (hsc τp τm hτpc hτmc hτpl hτml).2.2.1
  have hadj1 : IsFormalAdjoint M.frameGeometry Dm Dp := fun u v => by
    rw [← hτpl, ← hτml, τp.inner_symm, ← hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint, τm.inner_symm]
  have hadj2 : IsFormalAdjoint M.frameGeometry Dp Dm := fun u v => by
    rw [← hτpl, ← hτml, hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint]
  have hadj : ∀ u v, σS'.innerForm 0 (directSumMap hCA M.frameGeometry Dm Dp u) v = σS.innerForm 0 u (directSumMap hCA M.frameGeometry Dp Dm v) :=
    fun u v => by
      rw [hS'l, hSl]; exact isFormalAdjoint_directSumMap hCA M.frameGeometry hMA hnegOrthV hWpV hWpV hnegOrthV hadj1 hadj2 u v
  obtain ⟨hg, hg', hell2, -⟩ := hsymmEll X 𝒜 _ _ hSV _ _ hS'V M.frameGeometry σS σS' hSc hS'c hSl hS'l
    (directSumMap hCA M.frameGeometry Dm Dp) (directSumMap hCA M.frameGeometry Dp Dm) (isAnticommutingSymbolOp_directSumMap hCA M.frameGeometry hDm hDp)
    (isAnticommutingSymbolOp_directSumMap hCA M.frameGeometry hDp hDm) hadj
  obtain ⟨Kl, Kls, hKlO, hKl⟩ := exists_localLinearization_isOrderZero hD hCA hDG hDA hMet hP M z.configuration hc p.extension hx τ
  obtain ⟨Kd, Kds, hKdO, hKd⟩ := exists_wordCombinationDeriv_isOrderZero hD hCA hDG hO hDV hCo hP M p hp z.configuration hc z.spinorParameter z.curvatureParameter
  obtain ⟨Kf, Kfs, hKfO, hKf⟩ := exists_weightDerivTerm_isOrderZero hCA hDG hO hCo hMet hMA hP M z.configuration hc p.extension hx τ
  obtain ⟨Wo, hWo⟩ := exists_linearMap_wordCombination hCA hVS hP M p hp z.configuration hc
  have hK : IsOrderZeroOnCoordinateScales M.frameGeometry (Kl + Kd + Kf) (Kls + Kds + Kfs) := (hKlO.add hO hKdO).add hO hKfO
  have hellT := (hEA _ σS _ σS' (directSumMap hCA M.frameGeometry Dm Dp) (Kl + Kd + Kf) (directSumMap hCA M.frameGeometry Dp Dm)
    (Kls + Kds + Kfs) hg.hasInjectiveInclusion hg'.hasInjectiveInclusion (hK σS σS' hSc hS'c hSl hS'l)).2 hell2
  refine ⟨σS, σS', directSumMap hCA M.frameGeometry Dm Dp + (Kl + Kd + Kf), directSumMap hCA M.frameGeometry Dp Dm + (Kls + Kds + Kfs), Wo,
    hSc, hS'c, hSl, hS'l, hg, hg', hellT, ?_⟩
  intro u c' cF a x hx'
  have e : ((directSumMap hCA M.frameGeometry Dm Dp + (Kl + Kd + Kf)) u + Wo (c', cF)).1 a x =
      (directSumMap hCA M.frameGeometry Dm Dp u).1 a x + (Kl u).1 a x + (Kd u).1 a x + (Kf u).1 a x + (Wo (c', cF)).1 a x := by
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]; abel
  rw [e, directSumMap_apply, hops.adjoint_eqOn _ a hx', hops.deformation_eqOn _ a hx', hKl, hKd, hKf _ a x hx', hWo _ _ a x hx']
  simp only [CompatibleMetric.localDeformationAdjoint, CompatibleMetric.localDeformationOperator, QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.unperturbedDeformationOperator, sumSectionsFst_apply, sumSectionsSnd_apply, fst_add, snd_add, orthogonalSumMk_fst, orthogonalSumMk_snd,
    StabilizedConfiguration.linearizedAdjointEquation, StabilizedConfiguration.linearizedFieldEquations, BlockWeightedExtension.curvatureEquationDeriv, configurationPart, spinorComponent_eq, fst_zero, snd_zero]
  refine ⟨by abel, by abel, by abel⟩
end

end ExtendedLinearizationAssembly
end MonopoleEquations
