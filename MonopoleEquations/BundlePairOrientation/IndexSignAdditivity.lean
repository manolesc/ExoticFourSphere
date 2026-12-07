import MonopoleEquations.BundlePairOrientation.OrthogonalSumSectionBounds
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open InnerProductScale OrthogonalSumSections

theorem indexSignAdditive_holds [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignWellDefined] [Fact OrientationSignTransport]
    [Fact OrientationSignProd] [Fact HasSmoothSectionCalculus] [Fact ExistsCoordinateScale] [Fact ContinuousExtensionProperties] : IndexSignAdditive := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC W₁ _ _ _ W₁' _ _ _ C₁ hC₁
  have hc := @Fact.out HasSmoothSectionCalculus _
  have hval : (C.sourceCocycle.orthogonalSum C₁.sourceCocycle).IsOrthogonalCocycle := (hc G C.sourceCocycle C₁.sourceCocycle).orthogonalSum_isOrthogonalCocycle hC.isOrthogonalCocycle_source hC₁.isOrthogonalCocycle_source
  have hval' : (C.targetCocycle.orthogonalSum C₁.targetCocycle).IsOrthogonalCocycle := (hc G C.targetCocycle C₁.targetCocycle).orthogonalSum_isOrthogonalCocycle hC.isOrthogonalCocycle_target hC₁.isOrthogonalCocycle_target
  have hV : (C.orthogonalSum C₁).IsAnticommutingSymbol G := ⟨hval, hval', inner_orthogonalSum_symbol C C₁ G hC hC₁, orthogonalSum_adjointSymbol_symbol_anticomm C C₁ G hC hC₁,
    orthogonalSum_symbol_adjointSymbol_anticomm C C₁ G hC hC₁, orthogonalSum_isConstantBundleMap_principalSymbol C C₁ G hC hC₁⟩
  obtain ⟨P, hP⟩ := ((Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC).1
  obtain ⟨P₁, hP₁⟩ := ((Fact.out : OperatorsWithSymbolExist) X 𝒜 G W₁ W₁' C₁ hC₁).1
  have hPS : IsFirstOrderWithSymbol G (C.orthogonalSum C₁).symbol (sumMap P P₁) := isFirstOrderWithSymbol_sumMap G C C₁ hP hP₁
  obtain ⟨σ, hσ, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).1 G
  obtain ⟨σ', hσ', -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).1 G
  obtain ⟨τ, hτ, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W₁ C₁.sourceCocycle hC₁.isOrthogonalCocycle_source).1 G
  obtain ⟨τ', hτ', -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W₁' C₁.targetCocycle hC₁.isOrthogonalCocycle_target).1 G
  obtain ⟨ρ, hρ, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (OrthogonalSum W W₁) (C.sourceCocycle.orthogonalSum C₁.sourceCocycle) hval).1 G
  obtain ⟨ρ', hρ', -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (OrthogonalSum W' W₁') (C.targetCocycle.orthogonalSum C₁.targetCocycle) hval').1 G
  have hE := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W W' C hC).2 P hP
  have hE₁ := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W₁ W₁' C₁ hC₁).2 P₁ hP₁
  have hES := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G _ _ (C.orthogonalSum C₁) hV).2 (sumMap P P₁) hPS
  have hSum := (Fact.out : OrientationSignProd) _ σ _ σ' _ τ _ τ' P P₁ (hE.2.1 σ σ' hσ hσ') (hE₁.2.1 τ τ' hτ hτ')
  have h0 : (sectionsEquivProd C.targetCocycle C₁.targetCocycle).symm.toLinearMap ∘ₗ P.prodMap P₁ -
      sumMap P P₁ ∘ₗ (sectionsEquivProd C.sourceCocycle C₁.sourceCocycle).symm.toLinearMap = 0 := by
    refine LinearMap.ext fun p => ?_
    simp [sumMap]
  have hO : (σ.prod τ).IsOrderZero ρ' ((sectionsEquivProd C.targetCocycle C₁.targetCocycle).symm.toLinearMap ∘ₗ P.prodMap P₁ -
      sumMap P P₁ ∘ₗ (sectionsEquivProd C.sourceCocycle C₁.sourceCocycle).symm.toLinearMap) := by
    rw [h0]
    intro k
    exact ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩
  have hIso := (Fact.out : OrientationSignTransport) _ (σ.prod τ) _ (σ'.prod τ') _ ρ _ ρ' (P.prodMap P₁) (sumMap P P₁)
    (sectionsEquivProd C.sourceCocycle C₁.sourceCocycle).symm (sectionsEquivProd C.targetCocycle C₁.targetCocycle).symm hSum.1
    (isOrderZeroEquiv_sectionsEquivProd_symm G hC.isOrthogonalCocycle_source hC₁.isOrthogonalCocycle_source hval hσ hτ hρ) (isOrderZeroEquiv_sectionsEquivProd_symm G hC.isOrthogonalCocycle_target hC₁.isOrthogonalCocycle_target hval' hσ' hτ' hρ') hO
  refine ⟨hV, ?_, fun L L' L₁ L₁' k h h₁ => ?_⟩
  · exact hES.1.symm.trans (hIso.2.1.trans (hSum.2.1.trans (by rw [hE.1, hE₁.1])))
  have hI := orthogonalSum_isIso C C₁ h h₁
  have hM := (Fact.out : BundleMapsActOnSections)
  obtain ⟨-, a₀, ha₀, -⟩ := (hM X 𝒜 G W W C.sourceCocycle C.sourceCocycle L hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_source h.isBundleMap_source).2.2.2
    (fun a x hx => (h.isInvertible_apply a x hx).1)
  obtain ⟨-, b₀, hb₀, -⟩ := (hM X 𝒜 G W' W' C.targetCocycle C.targetCocycle L' hC.isOrthogonalCocycle_target hC.isOrthogonalCocycle_target h.isBundleMap_target).2.2.2
    (fun a x hx => (h.isInvertible_apply a x hx).2)
  obtain ⟨-, a₁, ha₁, -⟩ := (hM X 𝒜 G W₁ W₁ C₁.sourceCocycle C₁.sourceCocycle L₁ hC₁.isOrthogonalCocycle_source hC₁.isOrthogonalCocycle_source h₁.isBundleMap_source).2.2.2
    (fun a x hx => (h₁.isInvertible_apply a x hx).1)
  obtain ⟨-, b₁, hb₁, -⟩ := (hM X 𝒜 G W₁' W₁' C₁.targetCocycle C₁.targetCocycle L₁' hC₁.isOrthogonalCocycle_target hC₁.isOrthogonalCocycle_target h₁.isBundleMap_target).2.2.2
    (fun a x hx => (h₁.isInvertible_apply a x hx).2)
  have hS0 := ((Fact.out : OrientationSignWellDefined) X 𝒜 G W W' C hC L L' k h σ σ' P hσ hσ' hP).1 a₀ b₀ ha₀ hb₀
  have hS1 := ((Fact.out : OrientationSignWellDefined) X 𝒜 G W₁ W₁' C₁ hC₁ L₁ L₁' k h₁ τ τ' P₁ hτ hτ' hP₁).1
    a₁ b₁ ha₁ hb₁
  have hSS := ((Fact.out : OrientationSignWellDefined) X 𝒜 G _ _ (C.orthogonalSum C₁) hV _ _ k hI ρ ρ' (sumMap P P₁) hρ hρ' hPS).1
    _ _ (isPointwiseMultiplication_prodCongr ha₀ ha₁) (isPointwiseMultiplication_prodCongr hb₀ hb₁)
  have hsum₂ := hSum.2.2 a₀ b₀ a₁ b₁ k hS0.1 hS1.1
  have hI2 := hIso.2.2 (a₀.prodCongr a₁) (b₀.prodCongr b₁) k hsum₂.1
  refine ⟨hI, ?_⟩
  exact hSS.2.symm.trans (hI2.2.trans (hsum₂.2.trans (by rw [hS0.2, hS1.2])))

instance instFactIndexSignAdditive
    [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignWellDefined] [Fact OrientationSignTransport]
    [Fact OrientationSignProd] [Fact HasSmoothSectionCalculus] [Fact ExistsCoordinateScale] [Fact ContinuousExtensionProperties] : Fact IndexSignAdditive := ⟨indexSignAdditive_holds⟩

end MonopoleEquations
