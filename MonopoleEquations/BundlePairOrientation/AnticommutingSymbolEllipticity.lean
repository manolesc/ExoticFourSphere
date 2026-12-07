import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace AnticommutingSymbolEllipticity

theorem algebraicIndex_neg {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (P : S →ₗ[ℝ] S') : algebraicIndex (-P) = algebraicIndex P := by
  unfold algebraicIndex; rw [LinearMap.ker_neg, LinearMap.range_neg]

theorem linearMap_eq_of_inner_apply_eq {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) {Ps Ps' : S' →ₗ[ℝ] S} (h : ∀ u v, σ.innerForm 0 u (Ps v) = σ.innerForm 0 u (Ps' v)) :
    Ps = Ps' := by
  refine LinearMap.ext fun v => ?_
  have h2 : σ.innerForm 0 (Ps v - Ps' v) (Ps v - Ps' v) = 0 := by
    rw [map_sub (σ.innerForm 0 (Ps v - Ps' v)), h, sub_self]
  exact sub_eq_zero.mp (σ.eq_zero_of_inner_self_eq_zero _ h2)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem inner_anticomm_of_adjointSymbol_anticomm {γ : Fin 4 → W →L[ℝ] W'} {γs : Fin 4 → W' →L[ℝ] W}
    (hadj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫)
    (hc : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0) :
    ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  intro i j v w
  rw [hadj i v, hadj j v, ← inner_add_right, hc i j w]
  split_ifs <;> simp [real_inner_smul_right]

theorem inner_anticomm_neg_adjointSymbol {γ : Fin 4 → W →L[ℝ] W'} {γs : Fin 4 → W' →L[ℝ] W}
    (hadj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫)
    (hc : ∀ i j w, γ i (γs j w) + γ j (γs i w) = if i = j then (2 : ℝ) • w else 0) :
    ∀ i j v w, ⟪(fun i => -γs i) i v, (fun i => -γs i) j w⟫ +
      ⟪(fun i => -γs i) j v, (fun i => -γs i) i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  refine inner_anticomm_of_adjointSymbol_anticomm (γs := fun i => -γ i) (fun i v w => ?_) (fun i j v => ?_)
  · simp only [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_inj]
    exact (real_inner_comm _ _).trans ((hadj i w v).symm.trans (real_inner_comm _ _))
  · simpa [map_neg] using hc i j v

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isZerothOrderDiffOp_sub_of_isFirstOrderWithSymbol {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {γ : Fin 4 → W →L[ℝ] W'}
    {P P' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} (h : IsFirstOrderWithSymbol G γ P) (h' : IsFirstOrderWithSymbol G γ P') : IsZerothOrderDiffOp (P' - P) := by
  obtain ⟨B, hB, hP⟩ := h
  obtain ⟨B', hB', hP'⟩ := h'
  refine ⟨fun a x => B' a x - B a x, fun a => (hB' a).sub (hB a), fun u a x hx => ?_⟩
  simp only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, hP u a x hx, hP' u a x hx,
    ContinuousLinearMap.sub_apply]
  abel

theorem isZerothOrderDiffOp_neg {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} (h : IsZerothOrderDiffOp K) :
    IsZerothOrderDiffOp (-K) := by
  obtain ⟨B, hB, hK⟩ := h
  refine ⟨fun a x => -B a x, fun a => (hB a).neg, fun u a x hx => ?_⟩
  simp [hK u a x hx]

theorem isFirstOrderWithSymbol_neg_symbol_of_neg {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {γ : Fin 4 → W →L[ℝ] W'}
    {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} (h : IsFirstOrderWithSymbol G γ (-P)) : IsFirstOrderWithSymbol G (fun i => -γ i) P := by
  obtain ⟨B, hB, hP⟩ := h
  refine ⟨fun a x => -B a x, fun a => (hB a).neg, fun u a x hx => ?_⟩
  have e := hP u a x hx
  simp only [LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply] at e
  rw [← neg_neg ((P u).1 a x), e]
  simp only [Finset.sum_neg_distrib, ContinuousLinearMap.neg_apply]
  abel

theorem isAnticommutingSymbolOp_of_isFirstOrderWithSymbol {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {γ : Fin 4 → W →L[ℝ] W'}
    {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} (h : IsFirstOrderWithSymbol G γ P)
    (hc : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) :
    IsAnticommutingSymbolOp G P := by
  obtain ⟨B, hB, hP⟩ := h
  exact ⟨γ, B, hB, hc, hP⟩
end

theorem algebraicIndex_add_zerothOrder [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticLowerOrderPerturbation] : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
    ∀ (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W'),
    κ.IsOrthogonalCocycle → κ'.IsOrthogonalCocycle → ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → σ.IsAdmissible →
    σ'.IsAdmissible → ∀ (P K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections), HasEllipticRegularity σ σ' 1 P → IsZerothOrderDiffOp K → algebraicIndex (P + K) = algebraicIndex P := by
  intro X _ _ _ _ _ _ _ 𝒜 _ W _ _ _ W' _ _ _ κ κ' hκ hκ' σ σ' hσ hσ' hg hg' P K hP hK
  exact ((Fact.out : HypoellipticLowerOrderPerturbation) _ σ _ σ' 0 P K hg hg' hP
    (fun k => ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' K k).2.1 hK)).2.1

theorem exists_elliptic_scale_of_isFirstOrderWithSymbol [Fact OperatorsWithSymbolExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] : ∀ (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜),
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
    ∀ (C : BundlePairWithSymbol 𝒜 W W'),
    C.IsAnticommutingSymbol G → ∀ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P →
    ∃ (σ : InnerProductScale C.sourceCocycle.smoothSections) (σ' : InnerProductScale C.targetCocycle.smoothSections) (Ps : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections),
      IsEquivalentToCoordinateNorm σ ∧ IsEquivalentToCoordinateNorm σ' ∧ ZerothInnerEqIntegral G σ ∧ ZerothInnerEqIntegral G σ' ∧ IsFirstOrderWithSymbol G C.adjointSymbol (-Ps) ∧
      (∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) = G.integral fun a x => ⟪u.1 a x, (Ps v).1 a x⟫) ∧
      σ.IsAdmissible ∧ σ'.IsAdmissible ∧ IsElliptic σ σ' P Ps ∧ HasEllipticRegularity σ σ' 1 P := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC P hP
  obtain ⟨σ, hσ, hL⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).1 G
  obtain ⟨σ', hσ', hL'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).1 G
  obtain ⟨Ps, hRs, hadj⟩ := ((Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC).2.2 P hP
  have hDP : IsAnticommutingSymbolOp G P := isAnticommutingSymbolOp_of_isFirstOrderWithSymbol hP (inner_anticomm_of_adjointSymbol_anticomm hC.inner_symbol_eq_inner_adjointSymbol hC.adjointSymbol_comp_symbol_add_swap)
  have hDPs : IsAnticommutingSymbolOp G Ps := isAnticommutingSymbolOp_of_isFirstOrderWithSymbol (isFirstOrderWithSymbol_neg_symbol_of_neg hRs) (inner_anticomm_neg_adjointSymbol hC.inner_symbol_eq_inner_adjointSymbol hC.symbol_comp_adjointSymbol_add_swap)
  have hadjσ : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v) := fun u v => by
    rw [hL', hadj, hL]
  obtain ⟨hg, hg', hell, hhypo⟩ := (Fact.out : FirstOrderSymmetricIsElliptic) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source W' C.targetCocycle hC.isOrthogonalCocycle_target G σ σ'
    hσ hσ' hL hL' P Ps hDP hDPs hadjσ
  exact ⟨σ, σ', Ps, hσ, hσ', hL, hL', hRs, hadj, hg, hg', hell, hhypo⟩

end AnticommutingSymbolEllipticity
open AnticommutingSymbolEllipticity

theorem operatorsWithSymbolElliptic_of_facts [Fact OperatorsWithSymbolExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences]
    [Fact HypoellipticLowerOrderPerturbation] [Fact CoordinateScaleDifferentialBounds] : OperatorsWithSymbolElliptic := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC
  obtain ⟨⟨P₁, hP₁⟩, hCa, -⟩ := (Fact.out : OperatorsWithSymbolExist) X 𝒜 G W W' C hC
  have key : ∀ P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol P → algebraicIndex P = C.index G ∧
      (∀ σ σ', IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEllipticOrderOne σ σ' P) ∧
      ∀ Ps : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections,
        (∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) = G.integral fun a x => ⟪u.1 a x, (Ps v).1 a x⟫) →
        FiniteDimensional ℝ (LinearMap.ker P) ∧ FiniteDimensional ℝ (LinearMap.ker Ps) ∧
        C.index G = (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (LinearMap.ker Ps) := by
    intro P hP
    obtain ⟨σ, σ', Ps0, hσ, hσ', hL, hL', hRs, hadj, hg, hg', hell, hhypo⟩ := exists_elliptic_scale_of_isFirstOrderWithSymbol X 𝒜 G W W' C hC P hP
    obtain ⟨-, hfinP, -, hindP⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ _ σ' P Ps0 hg hg' hell
    obtain ⟨-, hfinPs, -, -⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ' _ σ Ps0 P hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩
    have hex : ∃ Q : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.symbol Q := ⟨P, hP⟩
    have hind : C.index G = algebraicIndex hex.choose := by rw [BundlePairWithSymbol.index, dif_pos hex]
    have hPP : algebraicIndex P = C.index G := by
      rw [hind]
      have e := algebraicIndex_add_zerothOrder X 𝒜 G W W' C.sourceCocycle C.targetCocycle hC.isOrthogonalCocycle_source hC.isOrthogonalCocycle_target σ σ' hσ hσ' hg hg' P _ hhypo
        (isZerothOrderDiffOp_sub_of_isFirstOrderWithSymbol hP hex.choose_spec)
      rw [← e]; congr 1; abel
    refine ⟨hPP, fun τ τ' hτ hτ' => ?_, fun Ps hPs => ?_⟩
    · obtain ⟨g, g', h⟩ := ((Fact.out : HypoellipticConsequences) _ σ _ σ' 1 P hg hg' hhypo).2.2.2.2.2.2 τ τ'
        (((Fact.out : ExistsCoordinateScale) X 𝒜 W C.sourceCocycle hC.isOrthogonalCocycle_source).2 σ τ hσ hτ)
        (((Fact.out : ExistsCoordinateScale) X 𝒜 W' C.targetCocycle hC.isOrthogonalCocycle_target).2 σ' τ' hσ' hτ')
      exact ⟨g, g', h⟩
    · have e : Ps = Ps0 := linearMap_eq_of_inner_apply_eq σ fun u v => by
        rw [hL, hL]; exact (hPs u v).symm.trans (hadj u v)
      subst e
      exact ⟨hfinP, hfinPs, hPP.symm.trans hindP⟩
  obtain ⟨σ, σ', Ps0, hσ, hσ', hL, hL', hRs, hadj, hg, hg', hell, hhypo⟩ := exists_elliptic_scale_of_isFirstOrderWithSymbol X 𝒜 G W W' C hC P₁ hP₁
  obtain ⟨-, -, -, hindP⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ _ σ' P₁ Ps0 hg hg' hell
  obtain ⟨hhypo', -, -, hindPs⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ' _ σ Ps0 P₁ hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩
  obtain ⟨hPP, -, -⟩ := key P₁ hP₁
  have hex : ∃ Q : C.adjoint.sourceCocycle.smoothSections →ₗ[ℝ] C.adjoint.targetCocycle.smoothSections, IsFirstOrderWithSymbol G C.adjoint.symbol Q := ⟨-Ps0, hRs⟩
  obtain ⟨Q, hQ, hind⟩ : ∃ Q : C.targetCocycle.smoothSections →ₗ[ℝ] C.sourceCocycle.smoothSections, IsFirstOrderWithSymbol G C.adjointSymbol Q ∧ C.adjoint.index G = algebraicIndex Q :=
    ⟨hex.choose, hex.choose_spec, by rw [BundlePairWithSymbol.index, dif_pos hex]; rfl⟩
  have e := algebraicIndex_add_zerothOrder X 𝒜 G W' W C.targetCocycle C.sourceCocycle hC.isOrthogonalCocycle_target hC.isOrthogonalCocycle_source σ' σ hσ' hσ hg' hg Ps0 _ hhypo'
    (isZerothOrderDiffOp_neg (isZerothOrderDiffOp_sub_of_isFirstOrderWithSymbol hRs hQ))
  have e2 : Ps0 + -(Q - -Ps0) = -Q := by abel
  rw [e2, algebraicIndex_neg] at e
  refine ⟨?_, key⟩
  rw [hind, e, hindPs, ← hPP, hindP]; ring

instance instFactOperatorsWithSymbolElliptic
    [Fact OperatorsWithSymbolExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences]
    [Fact HypoellipticLowerOrderPerturbation] [Fact CoordinateScaleDifferentialBounds] : Fact OperatorsWithSymbolElliptic := ⟨operatorsWithSymbolElliptic_of_facts⟩

end MonopoleEquations
