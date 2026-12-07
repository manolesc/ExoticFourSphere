import MonopoleEquations.BundlePairOrientation.OrientationSignWellDefined
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace EllipticOrientationSign
open InnerProductScale

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isInvertible_neg_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (-1 : V →L[ℝ] V).IsInvertible :=
  ⟨.neg ℝ, by ext v; simp⟩

theorem isIso_neg_one (C : BundlePairWithSymbol 𝒜 W W') : C.IsIso C (fun _ _ => -1) (fun _ _ => -1) where
  isBundleMap_source := ⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩
  isBundleMap_target := ⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩
  isInvertible_apply := fun _ _ _ => ⟨isInvertible_neg_one, isInvertible_neg_one⟩
  comp_symbol_eq_symbol_comp := fun _ _ _ i => by ext v; simp

theorem isPointwiseMultiplication_neg {κ : TransitionCocycle 𝒜 W} :
    IsPointwiseMultiplication (LinearEquiv.neg ℝ : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections).toLinearMap (fun _ _ => -1) := by
  intro u a x _
  simp

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem isIso_congr {C : BundlePairWithSymbol 𝒜 W W'} {L L₁ : 𝒜.LocalFamily (W →L[ℝ] W)} {L' L₁' : 𝒜.LocalFamily (W' →L[ℝ] W')}
    (hI : C.IsIso C L L') (h : 𝒜.EqOnTargets L₁ L) (h' : 𝒜.EqOnTargets L₁' L') : C.IsIso C L₁ L₁' where
  isBundleMap_source := ⟨fun a => (hI.isBundleMap_source.isSmooth a).congr (fun x hx => h a hx), fun a b x hx => by
    rw [h a (mem_chartTarget_of_mem_overlap hx), h b (transition_mem_chartTarget hx)]; exact hI.isBundleMap_source.comp_transition_eq a b x hx⟩
  isBundleMap_target := ⟨fun a => (hI.isBundleMap_target.isSmooth a).congr (fun x hx => h' a hx), fun a b x hx => by
    rw [h' a (mem_chartTarget_of_mem_overlap hx), h' b (transition_mem_chartTarget hx)]; exact hI.isBundleMap_target.comp_transition_eq a b x hx⟩
  isInvertible_apply := fun a x hx => by rw [h a hx, h' a hx]; exact hI.isInvertible_apply a x hx
  comp_symbol_eq_symbol_comp := fun a x hx i => by rw [h a hx, h' a hx]; exact hI.comp_symbol_eq_symbol_comp a x hx i

theorem isPointwiseMultiplication_congr {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {κ : TransitionCocycle 𝒜 V} {κ' : TransitionCocycle 𝒜 V'}
    (Λ : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) {L L₁ : 𝒜.LocalFamily (V →L[ℝ] V')} (h : 𝒜.EqOnTargets L₁ L) :
    IsPointwiseMultiplication Λ L₁ ↔ IsPointwiseMultiplication Λ L :=
  ⟨fun H u a x hx => (H u a x hx).trans (by rw [h a hx]),
    fun H u a x hx => (H u a x hx).trans (by rw [h a hx])⟩

theorem orientationSign_congr {C : BundlePairWithSymbol 𝒜 W W'} {L L₁ : 𝒜.LocalFamily (W →L[ℝ] W)} {L' L₁' : 𝒜.LocalFamily (W' →L[ℝ] W')}
    (h : 𝒜.EqOnTargets L₁ L) (h' : 𝒜.EqOnTargets L₁' L') (k : ℕ) : C.orientationSignOfFamilies G k L₁ L₁' = C.orientationSignOfFamilies G k L L' := by
  unfold BundlePairWithSymbol.orientationSignOfFamilies
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun σ σ' P f g hσ hσ' hP hf hg =>
      h1 σ σ' P f g hσ hσ' hP ((isPointwiseMultiplication_congr _ h).2 hf) ((isPointwiseMultiplication_congr _ h').2 hg)) h2
  · exact absurd (fun σ σ' P f g hσ hσ' hP hf hg =>
      h2 σ σ' P f g hσ hσ' hP ((isPointwiseMultiplication_congr _ h).1 hf) ((isPointwiseMultiplication_congr _ h').1 hg)) h1
  · rfl

theorem isIso_mul {C : BundlePairWithSymbol 𝒜 W W'} {L L₁ : 𝒜.LocalFamily (W →L[ℝ] W)} {L' L₁' : 𝒜.LocalFamily (W' →L[ℝ] W')}
    (hI : C.IsIso C L L') (hI₁ : C.IsIso C L₁ L₁') :
    C.IsIso C (fun a x => L a x * L₁ a x) (fun a x => L' a x * L₁' a x) where
  isBundleMap_source := ⟨fun a => (hI.isBundleMap_source.isSmooth a).clm_comp (hI₁.isBundleMap_source.isSmooth a), fun a b x hx => by
    ext v
    have e1 := DFunLike.congr_fun (hI.isBundleMap_source.comp_transition_eq a b x hx) (L₁ b (𝒜.transition a b x) v)
    have e2 := DFunLike.congr_fun (hI₁.isBundleMap_source.comp_transition_eq a b x hx) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def] at e1 e2 ⊢
    rw [e2, e1]⟩
  isBundleMap_target := ⟨fun a => (hI.isBundleMap_target.isSmooth a).clm_comp (hI₁.isBundleMap_target.isSmooth a), fun a b x hx => by
    ext v
    have e1 := DFunLike.congr_fun (hI.isBundleMap_target.comp_transition_eq a b x hx) (L₁' b (𝒜.transition a b x) v)
    have e2 := DFunLike.congr_fun (hI₁.isBundleMap_target.comp_transition_eq a b x hx) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def] at e1 e2 ⊢
    rw [e2, e1]⟩
  isInvertible_apply := fun a x hx => ⟨(hI.isInvertible_apply a x hx).1.comp (hI₁.isInvertible_apply a x hx).1,
    (hI.isInvertible_apply a x hx).2.comp (hI₁.isInvertible_apply a x hx).2⟩
  comp_symbol_eq_symbol_comp := fun a x hx i => by
    ext v
    have e1 := DFunLike.congr_fun (hI.comp_symbol_eq_symbol_comp a x hx i) (L₁ a x v)
    have e2 := DFunLike.congr_fun (hI₁.comp_symbol_eq_symbol_comp a x hx i) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def] at e1 e2 ⊢
    rw [e2, e1]

theorem isPointwiseMultiplication_trans {κ : TransitionCocycle 𝒜 W} {L L₁ : 𝒜.LocalFamily (W →L[ℝ] W)} {f f₁ : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections}
    (hf : IsPointwiseMultiplication f.toLinearMap L) (hf₁ : IsPointwiseMultiplication f₁.toLinearMap L₁) :
    IsPointwiseMultiplication (f₁.trans f).toLinearMap (fun a x => L a x * L₁ a x) := by
  intro u a x hx
  have h1 := hf (f₁ u) a x hx
  have h2 := hf₁ u a x hx
  simp only [LinearEquiv.coe_coe] at h1 h2
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  rw [h1, h2]

theorem exists_coordinateScales_isFirstOrderWithSymbol [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolExist] {C : BundlePairWithSymbol 𝒜 W W'} (hC : C.IsAnticommutingSymbol G) :
    ∃ (σ : InnerProductScale C.sourceCocycle.smoothSections) (σ' : InnerProductScale C.targetCocycle.smoothSections) (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections),
      IsEquivalentToCoordinateNorm σ ∧ IsEquivalentToCoordinateNorm σ' ∧ IsFirstOrderWithSymbol G C.symbol P := by
  obtain ⟨σ, hσ, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).1 G
  obtain ⟨σ', hσ', -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).1 G
  obtain ⟨P, hP⟩ := ((Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC).1
  exact ⟨σ, σ', P, hσ, hσ', hP⟩

end EllipticOrientationSign

open EllipticOrientationSign

theorem orientationSignHomomorphism_holds [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolElliptic]
    [Fact OrientationSignTransport] [Fact OrientationSignMultiplicative] [Fact OrientationSignExtension] [Fact OperatorsWithSymbolExist] : OrientationSignHomomorphism := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC k
  obtain ⟨σ, σ', P, hσ, hσ', hP⟩ := exists_coordinateScales_isFirstOrderWithSymbol hC
  have hE := isEllipticOrderOne_of_isFirstOrderWithSymbol hC hσ hσ' hP
  have hAlg := (Fact.out : OrientationSignMultiplicative) _ σ _ σ' P k hE
  have hrep : ∀ {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')}, C.IsIso C L L' →
      ∃ (f : C.sourceCocycle.smoothSections ≃ₗ[ℝ] C.sourceCocycle.smoothSections) (g : C.targetCocycle.smoothSections ≃ₗ[ℝ] C.targetCocycle.smoothSections),
        IsPointwiseMultiplication f.toLinearMap L ∧ IsPointwiseMultiplication g.toLinearMap L' := fun {L L'} hI => by
    obtain ⟨f, hf⟩ := exists_linearEquiv_isPointwiseMultiplication G hC.isOrthogonalCocycle_source hI.isBundleMap_source (fun a x hx => (hI.isInvertible_apply a x hx).1)
    obtain ⟨g, hg⟩ := exists_linearEquiv_isPointwiseMultiplication G hC.isOrthogonalCocycle_target hI.isBundleMap_target (fun a x hx => (hI.isInvertible_apply a x hx).2)
    exact ⟨f, g, hf, hg⟩
  refine ⟨⟨isIso_one C, ?_⟩, ⟨isIso_neg_one C, ?_⟩, fun L L' hI => ⟨?_,
    fun L₁ L₁' h h' => ⟨isIso_congr hI h h', orientationSign_congr h h' k⟩,
    fun L₁ L₁' hI₁ => ⟨isIso_mul hI hI₁, ?_⟩⟩⟩
  · rw [← scaleOrientationSign_eq_orientationSign hC (isIso_one C) hσ hσ' hP (f := .refl ℝ _) (g := .refl ℝ _) isPointwiseMultiplication_id isPointwiseMultiplication_id k]
    exact hAlg.1.2
  · rw [← scaleOrientationSign_eq_orientationSign hC (isIso_neg_one C) hσ hσ' hP isPointwiseMultiplication_neg isPointwiseMultiplication_neg k, hAlg.2.1.2,
      (((Fact.out : OperatorsWithSymbolElliptic) X 𝒜 G W W' C hC).2 P hP).1]
  · obtain ⟨f, g, hf, hg⟩ := hrep hI
    rw [← scaleOrientationSign_eq_orientationSign hC hI hσ hσ' hP hf hg k]
    exact (hAlg.2.2 f g (preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg)).1
  · obtain ⟨f, g, hf, hg⟩ := hrep hI
    obtain ⟨f₁, g₁, hf₁, hg₁⟩ := hrep hI₁
    rw [← scaleOrientationSign_eq_orientationSign hC (isIso_mul hI hI₁) hσ hσ' hP (isPointwiseMultiplication_trans hf hf₁) (isPointwiseMultiplication_trans hg hg₁) k,
      ← scaleOrientationSign_eq_orientationSign hC hI hσ hσ' hP hf hg k, ← scaleOrientationSign_eq_orientationSign hC hI₁ hσ hσ' hP hf₁ hg₁ k,
      ((hAlg.2.2 f₁ g₁ (preservesModOrderZero_of_isIso hC hI₁ hσ hσ' hP hf₁ hg₁)).2.2 f g (preservesModOrderZero_of_isIso hC hI hσ hσ' hP hf hg)).2,
      mul_comm]

instance instFactOrientationSignHomomorphism
    [Fact BundleMapsActOnSections] [Fact IsoIntertwinesModOrderZero] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact OperatorsWithSymbolElliptic]
    [Fact OrientationSignTransport] [Fact OrientationSignMultiplicative] [Fact OrientationSignExtension] [Fact OperatorsWithSymbolExist] : Fact OrientationSignHomomorphism := ⟨orientationSignHomomorphism_holds⟩

end MonopoleEquations
