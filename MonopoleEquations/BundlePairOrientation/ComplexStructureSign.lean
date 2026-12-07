import MonopoleEquations.BundlePairOrientation.IsomorphismConjugation
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SymbolIsomorphismInvariance
open InnerProductScale

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem apply_apply_eq_neg_of_sq_eq_neg_one {κ : TransitionCocycle 𝒜 W} {J : 𝒜.LocalFamily (W →L[ℝ] W)} {Jm : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections}
    (hJm : IsPointwiseMultiplication Jm.toLinearMap J) (hsq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, J a x * J a x = -1) (u : κ.smoothSections) :
    Jm (Jm u) = -u := by
  apply smoothSections_ext
  intro a x hx
  have e : ∀ v, (Jm v).1 a x = J a x (v.1 a x) := fun v => hJm v a x hx
  rw [e, e]
  have := DFunLike.congr_fun (hsq a x hx) (u.1 a x)
  simp only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] at this
  rw [this]; rfl

theorem apply_comm_of_pointwise_commute {κ : TransitionCocycle 𝒜 W} {J L : 𝒜.LocalFamily (W →L[ℝ] W)} {Jm A : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections}
    (hJm : IsPointwiseMultiplication Jm.toLinearMap J) (hA : IsPointwiseMultiplication A.toLinearMap L)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L a x * J a x = J a x * L a x) (u : κ.smoothSections) :
    A (Jm u) = Jm (A u) := by
  apply smoothSections_ext
  intro a x hx
  have e1 : ∀ v, (Jm v).1 a x = J a x (v.1 a x) := fun v => hJm v a x hx
  have e2 : ∀ v, (A v).1 a x = L a x (v.1 a x) := fun v => hA v a x hx
  rw [e1, e2, e2, e1]
  exact DFunLike.congr_fun (hc a x hx) (u.1 a x)

theorem orientationSign_eq_one_of_complexStructure [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignWellDefined] [Fact OrientationSignEqOneOfComplex]
    [Fact ExistsCoordinateScale] (C : BundlePairWithSymbol 𝒜 W W') (hC : C.IsAnticommutingSymbol G) (J : 𝒜.LocalFamily (W →L[ℝ] W))
    (J' : 𝒜.LocalFamily (W' →L[ℝ] W')) (hJ : C.IsIso C J J')
    (hsq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, J a x * J a x = -1 ∧ J' a x * J' a x = -1)
    (L : 𝒜.LocalFamily (W →L[ℝ] W)) (L' : 𝒜.LocalFamily (W' →L[ℝ] W')) (k : ℕ) (hL : C.IsIso C L L')
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L a x * J a x = J a x * L a x ∧ L' a x * J' a x = J' a x * L' a x) :
    C.orientationSignOfFamilies G k L L' = 1 := by
  have hM := (Fact.out : BundleMapsActOnSections)
  have hCo := (Fact.out : ExistsCoordinateScale)
  obtain ⟨σ, hσ, -⟩ := (hCo X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).1 G
  obtain ⟨σ', hσ', -⟩ := (hCo X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).1 G
  obtain ⟨⟨P, hP⟩, -, -⟩ := (Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC
  have hEP : IsEllipticOrderOne σ σ' P := (((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W W' C hC).2 P hP).2.1 σ σ' hσ hσ'
  obtain ⟨-, -, -, h⟩ := hM X 𝒜 G W W C.sourceCocycle C.sourceCocycle J hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_source hJ.isBundleMap_source
  obtain ⟨-, Jm, hJm, -⟩ := h fun a x hx => (hJ.isInvertible_apply a x hx).1
  obtain ⟨-, -, -, h⟩ := hM X 𝒜 G W' W' C.targetCocycle C.targetCocycle J' hC.isOrthogonalCocycle_target hC.isOrthogonalCocycle_target hJ.isBundleMap_target
  obtain ⟨-, Jm', hJm', -⟩ := h fun a x hx => (hJ.isInvertible_apply a x hx).2
  obtain ⟨-, -, -, h⟩ := hM X 𝒜 G W W C.sourceCocycle C.sourceCocycle L hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_source hL.isBundleMap_source
  obtain ⟨-, A, hA, -⟩ := h fun a x hx => (hL.isInvertible_apply a x hx).1
  obtain ⟨-, -, -, h⟩ := hM X 𝒜 G W' W' C.targetCocycle C.targetCocycle L' hC.isOrthogonalCocycle_target hC.isOrthogonalCocycle_target hL.isBundleMap_target
  obtain ⟨-, B, hB, -⟩ := h fun a x hx => (hL.isInvertible_apply a x hx).2
  have hSp := (Fact.out : OrientationSignWellDefined)
  have h1 := (hSp X 𝒜 G W W' C hC J J' k hJ σ σ' P hσ hσ' hP).1 Jm Jm' hJm hJm'
  have h2 := (hSp X 𝒜 G W W' C hC L L' k hL σ σ' P hσ hσ' hP).1 A B hA hB
  rw [← h2.2]
  exact (Fact.out : OrientationSignEqOneOfComplex) _ σ _ σ' P Jm A Jm' B k hEP h1.1 h2.1
    (apply_apply_eq_neg_of_sq_eq_neg_one hJm fun a x hx => (hsq a x hx).1) (apply_apply_eq_neg_of_sq_eq_neg_one hJm' fun a x hx => (hsq a x hx).2)
    (apply_comm_of_pointwise_commute hJm hA fun a x hx => (hc a x hx).1) (apply_comm_of_pointwise_commute hJm' hB fun a x hx => (hc a x hx).2)

end SymbolIsomorphismInvariance

theorem complexStructureIndexEvenSignOne_of_orientationSignHomomorphism [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignWellDefined] [Fact OrientationSignHomomorphism]
    [Fact OrientationSignEqOneOfComplex] [Fact ExistsCoordinateScale] : ComplexStructureIndexEvenSignOne := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC J J' hJ hsq
  have hs := fun L L' k hL hc => SymbolIsomorphismInvariance.orientationSign_eq_one_of_complexStructure C hC J J' hJ hsq L L' k hL hc
  refine ⟨?_, hs⟩
  obtain ⟨-, ⟨hI, he⟩, -⟩ := (Fact.out : OrientationSignHomomorphism) X 𝒜 G W W' C hC 0
  have h1 := hs _ _ 0 hI fun a x _ => by simp
  rw [h1] at he
  by_contra hne
  rw [if_neg hne] at he
  norm_num at he

instance instFactComplexStructureIndexEvenSignOne
    [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignWellDefined] [Fact OrientationSignHomomorphism]
    [Fact OrientationSignEqOneOfComplex] [Fact ExistsCoordinateScale] : Fact ComplexStructureIndexEvenSignOne := ⟨complexStructureIndexEvenSignOne_of_orientationSignHomomorphism⟩

end MonopoleEquations
