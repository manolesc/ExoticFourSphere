import MonopoleEquations.SectionSpacesAndFibreAlgebras.RealizationIsomorphismDegreeNearZeros
import MonopoleEquations.SectionSpacesAndFibreAlgebras.RealizationIsomorphismCompletedLevel
import MonopoleEquations.SectionSpacesAndFibreAlgebras.RealizationIsomorphismDomain
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationIsomorphism

section
variable {X X' Y Y' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
theorem symm_apply_add_add_eq_of_apply_eq_neg (a : X ≃L[ℝ] X') {w : X} {w' : X'} (hw : a w = -w') (x : X) :
    a.symm (a x + w') + w = x := by
  apply a.injective
  simp [hw]
theorem affine_conj_apply_of_symm_conj (a : X ≃L[ℝ] X') {w : X} {w' : X'} (hw : a w = -w') {f : X → X} {f' : X' → X'}
    (h : ∀ y, f (a.symm y + w) = a.symm (f' y) + w) (x : X) : f' (a x + w') = a (f x) + w' := by
  have := h (a x + w')
  rw [symm_apply_add_add_eq_of_apply_eq_neg a hw] at this
  simp [this, hw]
theorem conj_apply_of_symm_conj (b : Y ≃L[ℝ] Y') {f : Y → Y} {f' : Y' → Y'}
    (h : ∀ y, f (b.symm y) = b.symm (f' y)) (y : Y) : f' (b y) = b (f y) := by
  have := h (b y)
  rw [b.symm_apply_apply] at this
  simp [this]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {𝒟 𝒟' : DeformationPath B} {J J' : Set ℝ}

theorem exists_gaugeGroup_intertwining (hG : RealizationGaugeGroupsCorrespond) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J') {t t' : ℝ} {u₀ : B.configCocycle.smoothSections}
    (he : 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame)
    (h₀ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0)
    (a : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) → ℛ'.scaledSystem.configScale.CompletedLevel (7 + 1)) (b : ℛ.scaledSystem.equationScale.CompletedLevel 7 → ℛ'.scaledSystem.equationScale.CompletedLevel 7)
    (ha : ∀ x, a x = ℛ.scaledSystem.configScale.continuousExtension ℛ'.scaledSystem.configScale (7 + 1) (7 + 1) LinearMap.id x)
    (hb : ∀ x, b x = ℛ.scaledSystem.equationScale.continuousExtension ℛ'.scaledSystem.equationScale 7 7 LinearMap.id x) (γ : ℛ.gaugeGroup) :
    ∃ γ' : ℛ'.gaugeGroup, (∀ x, ℛ'.gaugeSystem.action t' γ' (a x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) =
      a (ℛ.gaugeSystem.action t γ x) + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) ∧ ∀ y, ℛ'.gaugeSystem.equationAction γ' (b y) = b (ℛ.gaugeSystem.equationAction γ y) := by
  have H0 := hG X 𝒜 r s V P hP B 𝒟 𝒟' J J' ℛ ℛ' t t' u₀ he h₀
  have H := H0.2 γ
  refine H.elim fun γ' h' => ?_
  have h := h'.2
  refine ⟨γ', fun x => ?_, fun y => ?_⟩
  · exact (congrArg (fun z => ℛ'.gaugeSystem.action t' γ' (z + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀)) (ha x)).trans ((h.1 x).trans
      (congrArg (· + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) (ha _).symm))
  · exact (congrArg (fun z => ℛ'.gaugeSystem.equationAction γ' z) (hb y)).trans ((h.2 y).trans (hb _).symm)
end RealizationIsomorphism
open RealizationIsomorphism

theorem degree_invariant_of_realizationIso [Fact RealizationGaugeGroupsCorrespond] [Fact DegreeNaturalityUnderIso] [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined]
    [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact ExistsCoordinateScale] [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal]
    [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionGaugeRegularity] :
    RealizationDegreeUniqueUpToSign := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒟' J J' ℛ ℛ' N N' O O' t t' ht ht' hN hN' hO hO' he hc hη
    hNN hOO n hn
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨u₀, h₀⟩ := exists_section_referencePotential_sub Fact.out hP ℛ'.isGeometric he
  obtain ⟨a, ha1, ha2, ha⟩ := exists_continuousLinearEquiv_completedLevel Fact.out
    (((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.configCocycle hK.1).2 _ _ ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ'.isGeometric.configScale_isEquivalentToCoordinateNorm) (7 + 1)
  obtain ⟨b, hb1, hb2, hb⟩ := exists_continuousLinearEquiv_completedLevel Fact.out
    (((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.equationCocycle hK.2.1).2 _ _ ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm ℛ'.isGeometric.equationScale_isEquivalentToCoordinateNorm) 7
  obtain ⟨c, -, -, hc'⟩ := exists_continuousLinearEquiv_completedLevel Fact.out
    (((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.adjointCocycle hK.2.2.1).2 _ _ ℛ.isGeometric.infinitesimalScale_isEquivalent ℛ'.isGeometric.infinitesimalScale_isEquivalent) 7
  have g := (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.2
  have g' := (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟' J' ℛ' N' hN').2 O' hO').2.2
  have fwd := exists_gaugeGroup_intertwining Fact.out hP ℛ ℛ' he h₀ a b ha1 hb1
  have bwd0 := exists_gaugeGroup_intertwining Fact.out hP ℛ' ℛ (eqOnTargets_symm he) (neg_section_fst_eq_sub_swap h₀) a.symm b.symm ha2 hb2
  have hw : a (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (-u₀)) = -ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀ :=
    (ha _).trans ((ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1)).map_neg u₀)
  have sc := fun u => equation_sliceOperator_eq_of_eqOnTargets Fact.out hP ℛ.isGeometric ℛ'.isGeometric he hc hη (configuration_add_eqOnTargets h₀ u).1 (configuration_add_eqOnTargets h₀ u).2
  have z1 := apply_mem_domain_of_mem_zeroSet Fact.out Fact.out Fact.out Fact.out Fact.out hP ℛ ℛ' hN hN' hO hO' (t := t) ht'
    (fun x => a x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀)
    (fun u => ⟨u + u₀, (congrArg (· + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) (ha u)).trans
        ((ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1)).map_add u u₀).symm,
      irreducible_of_eqOnTargets he (configuration_add_eqOnTargets h₀ u).1 (configuration_add_eqOnTargets h₀ u).2, (hOO _ _ (configuration_add_eqOnTargets h₀ u).1 (configuration_add_eqOnTargets h₀ u).2).1⟩)
    (fun γ => (fwd γ).imp fun _ h => h.1)
  have z2 := apply_mem_domain_of_mem_zeroSet Fact.out Fact.out Fact.out Fact.out Fact.out hP ℛ' ℛ hN' hN hO' hO (t := t') ht
    (fun x => a.symm x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (-u₀))
    (fun u => ⟨u + -u₀, (congrArg (· + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (-u₀)) (a.symm_apply_eq.2 (ha u).symm)).trans
        ((ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1)).map_add u (-u₀)).symm,
      irreducible_of_eqOnTargets (eqOnTargets_symm he) (configuration_add_eqOnTargets (neg_section_fst_eq_sub_swap h₀) u).1 (configuration_add_eqOnTargets (neg_section_fst_eq_sub_swap h₀) u).2,
      (hOO _ _ (eqOnTargets_symm (configuration_add_eqOnTargets (neg_section_fst_eq_sub_swap h₀) u).1) (eqOnTargets_symm (configuration_add_eqOnTargets (neg_section_fst_eq_sub_swap h₀) u).2)).2⟩)
    (fun γ => (bwd0 γ).imp fun _ h => h.1)
  refine hasDegree_or_hasDegree_neg_of_relativeSign_mul _ _ (hasDegree_of_iso_near_zeros Fact.out Fact.out Fact.out Fact.out g g' t t' a
    (ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) b c fwd
    (fun γ' => (bwd0 γ').imp fun γ h => ⟨affine_conj_apply_of_symm_conj a hw h.1, conj_apply_of_symm_conj b h.2⟩)
    (fieldEquation_add_perturbationTerm_affine_eq Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hP ℛ ℛ' hN hN' t t' hNN
      u₀ (fun i x hx => (h₀ i x hx).2) a b ha hb fun u => (sc u).1)
    (gaugeFixing_affine_eq_of_sliceOperator_eq Fact.out Fact.out Fact.out Fact.out hP ℛ ℛ' t t' u₀ a c ha hc' fun u => (sc u).2)
    z1 (fun x hx => ?_) n hn)
  have h := z2 _ hx
  exact symm_apply_add_add_eq_of_apply_eq_neg a hw x ▸ h

instance instFactRealizationIsomorphism
    [Fact RealizationGaugeGroupsCorrespond] [Fact DegreeNaturalityUnderIso] [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined]
    [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact SmoothCompositionDifferentiable] [Fact SmoothCompositionContinuous] [Fact ExistsCoordinateScale] [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal]
    [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionGaugeRegularity] :
    Fact RealizationDegreeUniqueUpToSign := ⟨degree_invariant_of_realizationIso⟩
end MonopoleEquations
