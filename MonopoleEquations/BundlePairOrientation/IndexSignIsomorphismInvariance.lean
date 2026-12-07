import MonopoleEquations.BundlePairOrientation.IsomorphismConjugation
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SymbolIsomorphismInvariance
open InnerProductScale

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [FiniteDimensional ℝ W₁']

theorem index_eq_and_orientationSign_eq_of_isIso [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact IsoIntertwinesModOrderZero] [Fact OrientationSignWellDefined]
    [Fact OrientationSignTransport] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds]
    (C : BundlePairWithSymbol 𝒜 W W') (hC : C.IsAnticommutingSymbol G) (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') (hC₁ : C₁.IsAnticommutingSymbol G)
    (s : 𝒜.LocalFamily (W →L[ℝ] W₁)) (r : 𝒜.LocalFamily (W' →L[ℝ] W₁')) (hI : C.IsIso C₁ s r) :
    C₁.index G = C.index G ∧ C₁.IsIso C (fun a x => (s a x).inverse) (fun a x => (r a x).inverse) ∧
    ∀ L L' L₁ L₁' (k : ℕ), C.IsIso C L L' → (∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x ∧
      L₁' a x ∘L r a x = r a x ∘L L' a x) → C₁.IsIso C₁ L₁ L₁' ∧ C₁.orientationSignOfFamilies G k L₁ L₁' = C.orientationSignOfFamilies G k L L' := by
  have hM := (Fact.out : BundleMapsActOnSections)
  have hCo := (Fact.out : ExistsCoordinateScale)
  obtain ⟨-, -, hO0s, hinvs⟩ := hM X 𝒜 G W W₁ C.sourceCocycle C₁.sourceCocycle s hC.isOrthogonalCocycle_source hC₁.isOrthogonalCocycle_source hI.isBundleMap_source
  obtain ⟨hms, S, hS, hSs⟩ := hinvs fun a x hx => (hI.isInvertible_apply a x hx).1
  obtain ⟨-, -, hO0r, hinvr⟩ := hM X 𝒜 G W' W₁' C.targetCocycle C₁.targetCocycle r hC.isOrthogonalCocycle_target hC₁.isOrthogonalCocycle_target hI.isBundleMap_target
  obtain ⟨hmr, R, hR, hRs⟩ := hinvr fun a x hx => (hI.isInvertible_apply a x hx).2
  obtain ⟨-, -, hO0s', -⟩ := hM X 𝒜 G W₁ W C₁.sourceCocycle C.sourceCocycle _ hC₁.isOrthogonalCocycle_source hC.isOrthogonalCocycle_source hms
  obtain ⟨-, -, hO0r', -⟩ := hM X 𝒜 G W₁' W' C₁.targetCocycle C.targetCocycle _ hC₁.isOrthogonalCocycle_target hC.isOrthogonalCocycle_target hmr
  obtain ⟨σ, hσ, -⟩ := (hCo X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).1 G
  obtain ⟨σ', hσ', -⟩ := (hCo X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).1 G
  obtain ⟨τ, hτ, -⟩ := (hCo X 𝒜 W₁ C₁.sourceCocycle hC₁.isOrthogonalCocycle_source).1 G
  obtain ⟨τ', hτ', -⟩ := (hCo X 𝒜 W₁' C₁.targetCocycle hC₁.isOrthogonalCocycle_target).1 G
  obtain ⟨⟨P, hP⟩, -, -⟩ := (Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC
  obtain ⟨⟨P₁, hP₁⟩, -, -⟩ := (Fact.out : OperatorsWithSymbolExist) X 𝒜 G W₁ W₁' C₁ hC₁
  have hE := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W W' C hC).2 P hP
  have hE₁ := ((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W₁ W₁' C₁ hC₁).2 P₁ hP₁
  have hEP : IsEllipticOrderOne σ σ' P := hE.2.1 σ σ' hσ hσ'
  have hIs : σ.IsOrderZeroEquiv τ S := ⟨hO0s _ σ τ hS hσ hτ, hO0s' _ τ σ hSs hτ hσ⟩
  have hIr : σ'.IsOrderZeroEquiv τ' R := ⟨hO0r _ σ' τ' hR hσ' hτ', hO0r' _ τ' σ' hRs hτ' hσ'⟩
  have hD := (Fact.out : IsoIntertwinesModOrderZero) X 𝒜 G W W' C hC W₁ W₁' C₁ hC₁ s r hI P P₁ S.toLinearMap
    R.toLinearMap hP hP₁ hS hR
  have hO : σ.IsOrderZero τ' (R.toLinearMap ∘ₗ P - P₁ ∘ₗ S.toLinearMap) := fun k =>
    ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source W₁' C₁.targetCocycle hC₁.isOrthogonalCocycle_target σ τ' hσ hτ' _ k).2.1 hD
  obtain ⟨-, hind, hsgn⟩ := (Fact.out : OrientationSignTransport) _ σ _ σ' _ τ _ τ' P P₁ S R hEP hIs hIr hO
  refine ⟨?_, isIso_inverse hI hms hmr, ?_⟩
  · rw [← hE₁.1, hind, hE.1]
  intro L L' L₁ L₁' k hL hc
  have hL₁ : C₁.IsIso C₁ L₁ L₁' := isIso_conj hI hms hmr hL hc
  obtain ⟨-, -, -, hA⟩ := hM X 𝒜 G W W C.sourceCocycle C.sourceCocycle L hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_source hL.isBundleMap_source
  obtain ⟨-, A, hA, -⟩ := hA fun a x hx => (hL.isInvertible_apply a x hx).1
  obtain ⟨-, -, -, hB⟩ := hM X 𝒜 G W' W' C.targetCocycle C.targetCocycle L' hC.isOrthogonalCocycle_target hC.isOrthogonalCocycle_target hL.isBundleMap_target
  obtain ⟨-, B, hB, -⟩ := hB fun a x hx => (hL.isInvertible_apply a x hx).2
  have h1 := ((Fact.out : OrientationSignWellDefined) X 𝒜 G W W' C hC L L' k hL σ σ' P hσ hσ' hP).1 A B hA hB
  have h2 := hsgn A B k h1.1
  have h3 := ((Fact.out : OrientationSignWellDefined) X 𝒜 G W₁ W₁' C₁ hC₁ L₁ L₁' k hL₁ τ τ' P₁ hτ hτ' hP₁).1 _ _
    (isPointwiseMultiplication_conj S A hS hSs hA (fun a x hx => (hI.isInvertible_apply a x hx).1) fun a x hx => (hc a x hx).1)
    (isPointwiseMultiplication_conj R B hR hRs hB (fun a x hx => (hI.isInvertible_apply a x hx).2) fun a x hx => (hc a x hx).2)
  exact ⟨hL₁, by rw [← h3.2, h2.2, h1.2]⟩

end SymbolIsomorphismInvariance

theorem indexSignIsoInvariant_of_operatorAxioms [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact IsoIntertwinesModOrderZero] [Fact OrientationSignWellDefined]
    [Fact OrientationSignTransport] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] : IndexSignIsoInvariant := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC W₁ _ _ _ W₁' _ _ _ C₁ hC₁ s r hI
  exact SymbolIsomorphismInvariance.index_eq_and_orientationSign_eq_of_isIso C hC C₁ hC₁ s r hI

instance instFactIndexSignIsoInvariant
    [Fact BundleMapsActOnSections] [Fact OperatorsWithSymbolExist] [Fact OperatorsWithSymbolElliptic] [Fact IsoIntertwinesModOrderZero] [Fact OrientationSignWellDefined]
    [Fact OrientationSignTransport] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] : Fact IndexSignIsoInvariant := ⟨indexSignIsoInvariant_of_operatorAxioms⟩

end MonopoleEquations
