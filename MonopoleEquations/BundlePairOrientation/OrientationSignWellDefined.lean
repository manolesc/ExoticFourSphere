import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace EllipticOrientationSign
open InnerProductScale

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isIso_one (C : BundlePairWithSymbol 𝒜 W W') : C.IsIso C (fun _ _ => 1) (fun _ _ => 1) where
  isBundleMap_source := ⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩
  isBundleMap_target := ⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩
  isInvertible_apply := fun _ _ _ => ⟨⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩, ⟨ContinuousLinearEquiv.refl ℝ W', rfl⟩⟩
  comp_symbol_eq_symbol_comp := fun _ _ _ i => by ext v; simp

theorem isPointwiseMultiplication_id {κ : TransitionCocycle 𝒜 W} : IsPointwiseMultiplication (LinearMap.id : κ.smoothSections →ₗ[ℝ] κ.smoothSections) (fun _ _ => 1) :=
  fun _ _ _ _ => rfl

theorem isPointwiseMultiplication_unique [Fact BundleMapsActOnSections] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {L : 𝒜.LocalFamily (W →L[ℝ] W)}
    (hL : κ.IsBundleMorphism κ L) {f g : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections} (hf : IsPointwiseMultiplication f.toLinearMap L)
    (hg : IsPointwiseMultiplication g.toLinearMap L) : f = g :=
  LinearEquiv.toLinearMap_injective
    (((Fact.out : BundleMapsActOnSections) X 𝒜 G W W κ κ L hκ hκ hL).2.1 _ _ hf hg)

theorem exists_linearEquiv_isPointwiseMultiplication [Fact BundleMapsActOnSections] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {L : 𝒜.LocalFamily (W →L[ℝ] W)}
    (hL : κ.IsBundleMorphism κ L) (hinv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible) :
    ∃ f : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections, IsPointwiseMultiplication f.toLinearMap L := by
  obtain ⟨s, hs, -⟩ := (((Fact.out : BundleMapsActOnSections) X 𝒜 G W W κ κ L hκ hκ hL).2.2.2 hinv).2
  exact ⟨s, hs⟩

theorem isOrderZeroEquiv_of_isPointwiseMultiplication [Fact BundleMapsActOnSections] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {L : 𝒜.LocalFamily (W →L[ℝ] W)}
    (hL : κ.IsBundleMorphism κ L) (hinv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible)
    {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) {f : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections} (hf : IsPointwiseMultiplication f.toLinearMap L) :
    σ.IsOrderZeroEquiv σ f := by
  have hM := (Fact.out : BundleMapsActOnSections) X 𝒜 G W W κ κ L hκ hκ hL
  obtain ⟨hL', s, hs, hs'⟩ := hM.2.2.2 hinv
  have hsf : s = f := isPointwiseMultiplication_unique G hκ hL hs hf
  subst hsf
  exact ⟨hM.2.2.1 _ σ σ hs hσ hσ,
    ((Fact.out : BundleMapsActOnSections) X 𝒜 G W W κ κ _ hκ hκ hL').2.2.1 _ σ σ hs' hσ hσ⟩

theorem isOrderZero_of_isZerothOrderDiffOp [Fact CoordinateScaleDifferentialBounds] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {κ' : TransitionCocycle 𝒜 W'} (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') {Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    (hQ : IsZerothOrderDiffOp Q) : σ.IsOrderZero σ' Q := fun k =>
  ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' Q k).2.1 hQ

theorem preservesModOrderZero_of_isIso [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} (hI : C.IsIso C L L')
    {σ : InnerProductScale C.sourceCocycle.smoothSections} {σ' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P) {f : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections}
    {g : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections} (hf : IsPointwiseMultiplication f.toLinearMap L) (hg : IsPointwiseMultiplication g.toLinearMap L') :
    PreservesModOrderZero σ σ' P f g where
  left_isOrderZeroEquiv := isOrderZeroEquiv_of_isPointwiseMultiplication G hC.isOrthogonalCocycle_source hI.isBundleMap_source (fun a x hx => (hI.isInvertible_apply a x hx).1) hσ hf
  right_isOrderZeroEquiv := isOrderZeroEquiv_of_isPointwiseMultiplication G hC.isOrthogonalCocycle_target hI.isBundleMap_target (fun a x hx => (hI.isInvertible_apply a x hx).2) hσ' hg
  commutator_isOrderZero := isOrderZero_of_isZerothOrderDiffOp hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_target hσ hσ'
    ((Fact.out : IsoIntertwinesModOrderZero) X 𝒜 G W W' C hC W W' C hC L L' hI P P _ _ hP hP hf hg)

theorem isEllipticOrderOne_of_isFirstOrderWithSymbol [Fact OperatorsWithSymbolElliptic] {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {σ : InnerProductScale C.sourceCocycle.smoothSections} {σ' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P) : IsEllipticOrderOne σ σ' P :=
  (((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W W' C hC).2 P hP).2.1 σ σ' hσ hσ'

theorem isOrderZeroEquiv_refl [Fact ExistsCoordinateScale] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {σ τ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
    (hτ : IsEquivalentToCoordinateNorm τ) : σ.IsOrderZeroEquiv τ (LinearEquiv.refl ℝ κ.smoothSections) := by
  have h := ((Fact.out : ExistsCoordinateScale) X 𝒜 W κ hκ).2 σ τ hσ hτ
  exact ⟨fun k => (h k).1, fun k => (h k).2⟩

variable [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolElliptic] [Fact OrientationSignTransport]
  [Fact OrientationSignMultiplicative] [Fact OrientationSignExtension]

theorem scaleOrientationSign_congr {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} (hI : C.IsIso C L L')
    {σ σ0 : InnerProductScale C.sourceCocycle.smoothSections} {σ' σ0' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    (hσ0 : IsEquivalentToCoordinateNorm σ0) (hσ0' : IsEquivalentToCoordinateNorm σ0')
    {P P0 : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P) (hP0 : IsFirstOrderWithSymbol G C.symbol P0)
    {f : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections} {g : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections}
    (hf : IsPointwiseMultiplication f.toLinearMap L) (hg : IsPointwiseMultiplication g.toLinearMap L') (k : ℕ) :
    orientationSign σ0 σ0' k P0 f g = orientationSign σ σ' k P f g := by
  have hO : σ.IsOrderZero σ0' ((LinearEquiv.refl ℝ C.targetCocycle.smoothSections).toLinearMap ∘ₗ P -
      P0 ∘ₗ (LinearEquiv.refl ℝ C.sourceCocycle.smoothSections).toLinearMap) :=
    isOrderZero_of_isZerothOrderDiffOp hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_target hσ hσ0' ((Fact.out : IsoIntertwinesModOrderZero) X 𝒜 G W W' C hC W W' C hC _ _
      (isIso_one C) P P0 _ _ hP hP0 isPointwiseMultiplication_id isPointwiseMultiplication_id)
  have h := ((Fact.out : OrientationSignTransport) _ σ _ σ' _ σ0 _ σ0' P P0 (.refl ℝ _) (.refl ℝ _)
    (isEllipticOrderOne_of_isFirstOrderWithSymbol hC hσ hσ' hP) (isOrderZeroEquiv_refl hC.isOrthogonalCocycle_source hσ hσ0) (isOrderZeroEquiv_refl hC.isOrthogonalCocycle_target hσ' hσ0') hO).2.2 f g k
    (preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg)
  simpa using h.2

theorem scaleOrientationSign_eq_orientationSign {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} (hI : C.IsIso C L L')
    {σ : InnerProductScale C.sourceCocycle.smoothSections} {σ' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P)
    {f : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections} {g : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections}
    (hf : IsPointwiseMultiplication f.toLinearMap L) (hg : IsPointwiseMultiplication g.toLinearMap L') (k : ℕ) :
    orientationSign σ σ' k P f g = C.orientationSignOfFamilies G k L L' := by
  have hall : ∀ (σ0 : InnerProductScale C.sourceCocycle.smoothSections) (σ0' : InnerProductScale C.targetCocycle.smoothSections) (P0 : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections)
      (f0 : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections) (g0 : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections), IsEquivalentToCoordinateNorm σ0 → IsEquivalentToCoordinateNorm σ0' →
      IsFirstOrderWithSymbol G C.symbol P0 → IsPointwiseMultiplication f0.toLinearMap L → IsPointwiseMultiplication g0.toLinearMap L' →
      orientationSign σ0 σ0' k P0 f0 g0 = orientationSign σ σ' k P f g := by
    intro σ0 σ0' P0 f0 g0 h0 h0' hP0 hf0 hg0
    obtain rfl := isPointwiseMultiplication_unique G hC.isOrthogonalCocycle_source hI.isBundleMap_source hf0 hf
    obtain rfl := isPointwiseMultiplication_unique G hC.isOrthogonalCocycle_target hI.isBundleMap_target hg0 hg
    exact scaleOrientationSign_congr hC hI hσ hσ' h0 h0' hP hP0 hf hg k
  have hpm := (((Fact.out : OrientationSignMultiplicative) _ σ _ σ' P k (isEllipticOrderOne_of_isFirstOrderWithSymbol hC hσ hσ' hP)).2.2 f g
    (preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg)).1
  unfold BundlePairWithSymbol.orientationSignOfFamilies
  rcases hpm with h | h
  · rw [if_pos, h]
    intro σ0 σ0' P0 f0 g0 h0 h0' hP0 hf0 hg0
    rw [hall σ0 σ0' P0 f0 g0 h0 h0' hP0 hf0 hg0, h]
  · rw [if_neg, h]
    intro H
    have := H σ σ' P f g hσ hσ' hP hf hg
    rw [h] at this
    norm_num at this

theorem isFiniteRankLimit_conjugate_sub_and_actionSign_eq {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} (hI : C.IsIso C L L')
    {σ : InnerProductScale C.sourceCocycle.smoothSections} {σ' : InnerProductScale C.targetCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P) (k : ℕ)
    (α : σ.CompletedLevel (k + 1) ≃L[ℝ] σ.CompletedLevel (k + 1)) (β : σ'.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k)
    (hα : ∀ u v : C.sourceCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L a x (u.1 a x)) →
      α (σ.toCompletedLevel _ u) = σ.toCompletedLevel _ v)
    (hβ : ∀ u v : C.targetCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L' a x (u.1 a x)) →
      β (σ'.toCompletedLevel _ u) = σ'.toCompletedLevel _ v) :
    IsFiniteRankLimit (conjugate α β (σ.continuousExtension σ' (k + 1) k P) - σ.continuousExtension σ' (k + 1) k P) ∧
      orientationActionSign (σ.continuousExtension σ' (k + 1) k P) α β = C.orientationSignOfFamilies G k L L' := by
  obtain ⟨f, hf⟩ := exists_linearEquiv_isPointwiseMultiplication G hC.isOrthogonalCocycle_source hI.isBundleMap_source (fun a x hx => (hI.isInvertible_apply a x hx).1)
  obtain ⟨g, hg⟩ := exists_linearEquiv_isPointwiseMultiplication G hC.isOrthogonalCocycle_target hI.isBundleMap_target (fun a x hx => (hI.isInvertible_apply a x hx).2)
  have hA := preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg
  have hαe : σ.IsExtension (k + 1) f α := fun u => hα u (f u) (fun a x hx => hf u a x hx)
  have hβe : σ'.IsExtension k g β := fun u => hβ u (g u) (fun a x hx => hg u a x hx)
  have e1 := (((Fact.out : OrientationSignExtension) _ σ _ σ').1 f (k + 1) hA.left_isOrderZeroEquiv).2 α hαe
  have e2 := (((Fact.out : OrientationSignExtension) _ σ' _ σ).1 g k hA.right_isOrderZeroEquiv).2 β hβe
  obtain ⟨hc, hs⟩ := ((Fact.out : OrientationSignExtension) _ σ _ σ').2.2 P f g k (isEllipticOrderOne_of_isFirstOrderWithSymbol hC hσ hσ' hP) hA
  refine ⟨?_, ?_⟩
  · rw [e1, e2]; exact hc
  · rw [hs α β hαe hβe]; exact scaleOrientationSign_eq_orientationSign hC hI hσ hσ' hP hf hg k

end EllipticOrientationSign
open EllipticOrientationSign

theorem orientationSignWellDefined_holds [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolElliptic]
    [Fact OrientationSignTransport] [Fact OrientationSignMultiplicative] [Fact OrientationSignExtension] : OrientationSignWellDefined := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC L L' k hI σ σ' P hσ hσ' hP
  exact ⟨fun f g hf hg => ⟨preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg, scaleOrientationSign_eq_orientationSign hC hI hσ hσ' hP hf hg k⟩,
    fun α β hα hβ => isFiniteRankLimit_conjugate_sub_and_actionSign_eq hC hI hσ hσ' hP k α β hα hβ⟩

instance instFactOrientationSignWellDefined
    [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolElliptic]
    [Fact OrientationSignTransport] [Fact OrientationSignMultiplicative] [Fact OrientationSignExtension] : Fact OrientationSignWellDefined := ⟨orientationSignWellDefined_holds⟩

end MonopoleEquations
