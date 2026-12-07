import MonopoleEquations.LinearizationLimits.LocalLinearizationFibreMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def configurationPart (u : 𝒜.LocalFamily (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))) : 𝒜.LocalFamily (ConfigurationFibre r s V) := fun a x =>
  orthogonalSumMk (u a x).fst.snd (u a x).snd.fst

theorem hasCoordinateL2Scale_of_isOrthogonalCocycle (hCo : ExistsCoordinateScale) (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) : HasCoordinateL2Scale G κ :=
  (hCo X 𝒜 W κ hκ).1 G

set_option maxHeartbeats 1600000 in
theorem exists_wordCombinationDeriv_isOrderZero (hD : BundleMapOrderZeroWithAdjoint) (hCA : HasSmoothSectionCalculus) (hDG : DeformationOperatorGlobalProperties) (hO : OrderZeroOperatorCalculus) (hDV : WordValueDerivIsOrderZero) (hCo : ExistsCoordinateScale)
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfigurationSection c)
    (γ γF : StandardInnerSpace p.numWords) :
    ∃ (K : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
      (Ks : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections), IsOrderZeroOnCoordinateScales M.frameGeometry K Ks ∧
      ∀ u a x, (K u).1 a x = orthogonalSumMk (orthogonalSumMk (-(p.wordCombinationDeriv M c γ (configurationPart u.1) a x).fst)
        (orthogonalSumMk 0 (-(p.wordCombinationDeriv M c γF (configurationPart u.1) a x).snd.snd))) 0 := by
  obtain ⟨hWpV, -, -, -, -, -, -, hXV, -, hSV, hS'V⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨xp, xps, hxp, -, hxpO⟩ := exists_isOrderZeroOnCoordinateScales_of_constantMap hD M.frameGeometry hSV hXV
    (orthogonalSumProd (orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumFst (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))
      (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) ∘L orthogonalSumSnd (DeformationTargetFiber r s V) (DeformationDomainFiber r s V))) (fun u hu =>
      isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry hu))
        (isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry hu)))
  have hxp' : ∀ u, (xp u).1 = configurationPart u.1 := fun u => by funext a x; rw [hxp]; rfl
  obtain ⟨Lh, Lhs, hLh, -, hLhO⟩ := exists_isOrderZeroOnCoordinateScales_of_constantMap hD M.frameGeometry hWpV hS'V
    (orthogonalSumProd (orthogonalSumProd (-orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) 0) (0 : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V)) (fun u hu =>
      isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_neg hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry hu))
        (isSmoothSection_zero hCA M.frameGeometry)) (isSmoothSection_zero hCA M.frameGeometry))
  obtain ⟨Ly, Lys, hLy, -, hLyO⟩ := exists_isOrderZeroOnCoordinateScales_of_constantMap hD M.frameGeometry hWpV hS'V
    (orthogonalSumProd (orthogonalSumProd 0 (orthogonalSumProd 0 (-(orthogonalSumSnd (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) ∘L orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))))))
      (0 : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V)) (fun u hu =>
      isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry
        (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_neg hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry hu)))))
        (isSmoothSection_zero hCA M.frameGeometry))
  have hw := fun i => hDV r s V X P 𝒜 B M hP p.shift c hp.1 hc (p.word i) (hp.2.1 i)
  choose Kw Kws hKw hKwO using hw
  have hDg : ∀ g : StandardInnerSpace p.numWords, IsOrderZeroOnCoordinateScales M.frameGeometry (∑ i, g i • Kw i) (∑ i, g i • Kws i) := fun g =>
    IsOrderZeroOnCoordinateScales.sum hO _ fun i _ => IsOrderZeroOnCoordinateScales.smul hO (g i) (hKwO i)
  have hDga : ∀ (g : StandardInnerSpace p.numWords) (u : B.configCocycle.smoothSections), ((∑ i, g i • Kw i) u).1 = p.wordCombinationDeriv M c g u.1 := by
    intro g u
    funext a x
    simp only [LinearMap.sum_apply, Finset.sum_apply, Submodule.coe_sum, LinearMap.smul_apply,
      Submodule.coe_smul, Pi.smul_apply, hKw, ThickeningChoice.wordCombinationDeriv]
  have hX := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hXV
  have hWp := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hWpV
  refine ⟨Lh ∘ₗ (∑ i, γ i • Kw i) ∘ₗ xp + Ly ∘ₗ (∑ i, γF i • Kw i) ∘ₗ xp,
    (xps ∘ₗ (∑ i, γ i • Kws i)) ∘ₗ Lhs + (xps ∘ₗ (∑ i, γF i • Kws i)) ∘ₗ Lys, ?_, fun u a x => ?_⟩
  · exact ((hxpO.comp hO hX (hDg γ)).comp hO hWp hLhO).add hO ((hxpO.comp hO hX (hDg γF)).comp hO hWp hLyO)
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, Pi.add_apply]
    rw [hLh, hLy, hDga, hDga, hxp']
    simp only [orthogonalSumProd_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply, orthogonalSumMk_add, add_zero, zero_add]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem exists_weightDerivTerm_isOrderZero (hCA : HasSmoothSectionCalculus) (hDG : DeformationOperatorGlobalProperties) (hO : OrderZeroOperatorCalculus) (hCo : ExistsCoordinateScale) (hMet : HasSmoothOperations) (hMA : IntegralPropertiesHold)
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfigurationSection c) (E : BlockWeightedExtension V) (hE : E.IsAdmissible P)
    (τ : GaugeFactor r s → ℝ) :
    ∃ (K : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
      (Ks : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections), IsOrderZeroOnCoordinateScales M.frameGeometry K Ks ∧
      ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x =
        orthogonalSumMk (orthogonalSumMk 0 (orthogonalSumMk 0 (-P.scaledMomentMap τ (E.weightDeriv M c (configurationPart u.1) (c.matterField a x)) (c.matterField a x)))) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hSV, hS'V⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨σ0, -, hσ0l⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hSV
  obtain ⟨σ1, -, hσ1l⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hS'V
  have hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField := hc.1.isSmoothSection
  have hMA' := hMet M τ hP
  have hπ : ∀ β, B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (E.blockProjection β) := fun β => isConstantBundleMap_of_isBlock (hE.blocks.isEquivariantProjection β)
  let aS : Fin E.numBlocks → (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections := fun β => sectionOfIsSmoothSection hCA M.frameGeometry (κ := B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle)
    (fun a x => orthogonalSumMk (0 : DeformationTargetFiber r s V) (orthogonalSumMk (E.blockProjection β (E.blockProjection β (c.matterField a x))) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))))
    (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry
      (isSmoothSection_comp_of_isConstantBundleMap hCA M.frameGeometry (hπ β) (isSmoothSection_comp_of_isConstantBundleMap hCA M.frameGeometry (hπ β) hΦ)) (isSmoothSection_zero hCA M.frameGeometry)))
  let bS : Fin E.numBlocks → (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections := fun β => sectionOfIsSmoothSection hCA M.frameGeometry (κ := B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle)
    (fun a x => orthogonalSumMk (orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (-P.scaledMomentMap τ (E.blockProjection β (c.matterField a x)) (c.matterField a x))))
      (0 : DeformationTargetFiber r s V))
    (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry
      (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_neg hCA M.frameGeometry (hMA'.isSmoothSection_scaledMomentMap (isSmoothSection_comp_of_isConstantBundleMap hCA M.frameGeometry (hπ β) hΦ) hΦ))))
      (isSmoothSection_zero hCA M.frameGeometry))
  have haS : ∀ β a, ∀ x ∈ 𝒜.chartTarget a, (aS β).1 a x =
      orthogonalSumMk (0 : DeformationTargetFiber r s V) (orthogonalSumMk (E.blockProjection β (E.blockProjection β (c.matterField a x))) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) :=
    fun β a x hx => sectionOfIsSmoothSection_apply hCA M.frameGeometry _ _ hx
  have hbS : ∀ β a, ∀ x ∈ 𝒜.chartTarget a, (bS β).1 a x =
      orthogonalSumMk (orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (-P.scaledMomentMap τ (E.blockProjection β (c.matterField a x)) (c.matterField a x)))) (0 : DeformationTargetFiber r s V) :=
    fun β a x hx => sectionOfIsSmoothSection_apply hCA M.frameGeometry _ _ hx
  set Dd := fderiv ℝ E.blockWeight (E.blockSqNorms M c) with hDd
  let dnS : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (Fin E.numBlocks → ℝ) := LinearMap.pi fun β => (2 : ℝ) • σ0.innerForm 0 (aS β)
  let ℓ : Fin E.numBlocks → (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] ℝ := fun β =>
    LinearMap.proj β ∘ₗ (Dd : (Fin E.numBlocks → ℝ) →ₗ[ℝ] (Fin E.numBlocks → ℝ)) ∘ₗ dnS
  let ea : Fin E.numBlocks → (Fin E.numBlocks → ℝ) := fun β' j => if β' = j then 1 else 0
  let aa : Fin E.numBlocks → (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections := fun β => ∑ β', (2 * Dd (ea β') β) • aS β'
  have hℓ : ∀ β u, ℓ β u = σ0.innerForm 0 (aa β) u := by
    intro β u
    simp only [ℓ, aa, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [LinearMap.pi_apply_eq_sum_univ (Dd : (Fin E.numBlocks → ℝ) →ₗ[ℝ] (Fin E.numBlocks → ℝ)) (dnS u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dnS, LinearMap.pi_apply, ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun β' _ => ?_
    ring
  have hdn : ∀ u, dnS u = E.blockSqNormsDeriv M c (configurationPart u.1) := by
    intro u; funext β
    simp only [dnS, LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul, BlockWeightedExtension.blockSqNormsDeriv, CompatibleMetric.l2Inner]
    rw [hσ0l]
    congr 1
    refine (hMA M.frameGeometry).integral_congr fun a x hx => ?_
    beta_reduce
    rw [haS β a x hx, inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left, zero_add, inner_orthogonalSum_eq, orthogonalSumMk_fst,
      orthogonalSumMk_snd, inner_zero_left, add_zero, (hE.blocks.isEquivariantProjection β).2.1]
    rfl
  refine ⟨∑ β, (ℓ β).smulRight (bS β), ∑ β, (σ1.innerForm 0 (bS β)).smulRight (aa β), ?_, ?_⟩
  · exact IsOrderZeroOnCoordinateScales.sum hO _ fun β _ σ σ' _ _ hl hl' => isOrderZeroWithAdjoint_smulRight σ σ' (aa β) (bS β) (ℓ β) (σ1.innerForm 0 (bS β))
      (fun u => by rw [hℓ, inner_zero_eq_of_zerothInnerEqIntegral hσ0l hl]) (fun v => by rw [inner_zero_eq_of_zerothInnerEqIntegral hσ1l hl'])
  · intro u a x hx
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, hbS _ a x hx, smul_orthogonalSumMk, smul_zero, sum_orthogonalSumMk, Finset.sum_const_zero]
    have e1 : ∀ β, ℓ β u = Dd (E.blockSqNormsDeriv M c (configurationPart u.1)) β := fun β => by
      rw [← hdn]; rfl
    simp only [e1, BlockWeightedExtension.weightDeriv, ← hDd, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, ← continuousScaledMomentMap_apply, map_sum, map_smul,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_neg, Finset.sum_neg_distrib]
end

end ExtendedLinearizationAssembly
end MonopoleEquations
