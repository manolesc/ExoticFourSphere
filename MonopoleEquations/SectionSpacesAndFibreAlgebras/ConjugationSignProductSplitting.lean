import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationInvertibleSign
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationCompletedExtension
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

theorem exists_continuousExtension_prod_splitting (hE : ContinuousExtensionProperties) (hP : SplittingExtendsToCompletedLevel) {SX SW SY SL : Type} [AddCommGroup SX] [Module ℝ SX]
    [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL]
    (σX : InnerProductScale SX) (σW : InnerProductScale SW) (σY : InnerProductScale SY) (σL : InnerProductScale SL) (k : ℕ) (T : SX →ₗ[ℝ] SW)
    (pL : SW →ₗ[ℝ] SL) (pY : SW →ₗ[ℝ] SY) (iL : SL →ₗ[ℝ] SW) (iY : SY →ₗ[ℝ] SW)
    (bT : σX.IsBoundedLinear σW (k + 1) k T) (bpL : σW.IsBoundedLinear σL k k pL) (bpY : σW.IsBoundedLinear σY k k pY)
    (biL : σL.IsBoundedLinear σW k k iL) (biY : σY.IsBoundedLinear σW k k iY) (h1 : ∀ w, iL (pL w) + iY (pY w) = w)
    (h2 : ∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) (h3 : ∀ y, pY (iY y) = y ∧ pL (iY y) = 0)
    (b : σY.CompletedLevel k ≃L[ℝ] σY.CompletedLevel k) (c : σL.CompletedLevel k ≃L[ℝ] σL.CompletedLevel k) :
    ∃ e : σW.CompletedLevel k ≃L[ℝ] (σY.CompletedLevel k × σL.CompletedLevel k),
      (σX.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σX.continuousExtension σL (k + 1) k (pL ∘ₗ T)) =
        (e : σW.CompletedLevel k →L[ℝ] (σY.CompletedLevel k × σL.CompletedLevel k)) ∘L σX.continuousExtension σW (k + 1) k T ∧
      ∀ u v, b (σY.toCompletedLevel k (pY u)) = σY.toCompletedLevel k (pY v) → c (σL.toCompletedLevel k (pL u)) = σL.toCompletedLevel k (pL v) →
        e.trans ((b.prodCongr c).trans e.symm) (σW.toCompletedLevel k u) = σW.toCompletedLevel k v := by
  obtain ⟨e, he, -⟩ := hP _ σW _ σY _ σL k pY pL iY iL bpY bpL biY biL
    (fun u => by rw [add_comm]; exact h1 u) (fun y => (h3 y).1) (fun ξ => (h2 ξ).1)
    (fun ξ => (h2 ξ).2) (fun y => (h3 y).2)
  refine ⟨e, ?_, fun u v hb hc => ?_⟩
  · rw [(((hE _ σX _ σW (k + 1) k).2.2.2.2.2.2.2.2.2.2.2 _ σY k).1 T pY bT bpY).2,
      (((hE _ σX _ σW (k + 1) k).2.2.2.2.2.2.2.2.2.2.2 _ σL k).1 T pL bT bpL).2]
    ext1 x
    simp [he]
  · show e.symm ((b.prodCongr c) (e (σW.toCompletedLevel k u))) = _
    rw [ContinuousLinearEquiv.symm_apply_eq, he, he, extend_toCompletedLevel hE _ _ _ _ _ bpY, extend_toCompletedLevel hE _ _ _ _ _ bpL,
      extend_toCompletedLevel hE _ _ _ _ _ bpY, extend_toCompletedLevel hE _ _ _ _ _ bpL, ← hb, ← hc]
    rfl

theorem relativeSign_conjugate_eq_one_of_sign (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) (hA : OrientationActionSignEqRelativeSign) (hI : IndexCalculus) (hE : ContinuousExtensionProperties) (hP : SplittingExtendsToCompletedLevel)
    (hS : OrientationSignWellDefined) (hX : ExistsCoordinateScale) (hD : CoordinateScaleDifferentialBounds)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
    {W₁ W₂ W₃ W₄ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃] [FiniteDimensional ℝ W₃]
    [NormedAddCommGroup W₄] [InnerProductSpace ℝ W₄] [FiniteDimensional ℝ W₄]
    (κX : TransitionCocycle 𝒜 W₁) (κW : TransitionCocycle 𝒜 W₂) (κY : TransitionCocycle 𝒜 W₃) (κL : TransitionCocycle 𝒜 W₄) (vY : κY.IsOrthogonalCocycle) (vL : κL.IsOrthogonalCocycle)
    (γ : Fin 4 → W₁ →L[ℝ] W₂) (γs : Fin 4 → W₂ →L[ℝ] W₁) (hv : (⟨κX, κW, γ, γs⟩ : BundlePairWithSymbol 𝒜 W₁ W₂).IsAnticommutingSymbol G)
    (L : W₁ →L[ℝ] W₁) (L' : W₂ →L[ℝ] W₂)
    (iso : (⟨κX, κW, γ, γs⟩ : BundlePairWithSymbol 𝒜 W₁ W₂).IsIso ⟨κX, κW, γ, γs⟩ (fun _ _ => L) (fun _ _ => L'))
    (k : ℕ) (hs : (⟨κX, κW, γ, γs⟩ : BundlePairWithSymbol 𝒜 W₁ W₂).orientationSignOfFamilies G k (fun _ _ => L) (fun _ _ => L') = 1)
    (σX : InnerProductScale κX.smoothSections) (σY : InnerProductScale κY.smoothSections) (σL : InnerProductScale κL.smoothSections) (cX : IsEquivalentToCoordinateNorm σX) (cY : IsEquivalentToCoordinateNorm σY) (cL : IsEquivalentToCoordinateNorm σL)
    (T : κX.smoothSections →ₗ[ℝ] κW.smoothSections) (hT : IsAnticommutingSymbolOp G T) (hT' : IsFirstOrderWithSymbol G γ T)
    (pL : κW.smoothSections →ₗ[ℝ] κL.smoothSections) (pY : κW.smoothSections →ₗ[ℝ] κY.smoothSections) (iL : κL.smoothSections →ₗ[ℝ] κW.smoothSections)
    (iY : κY.smoothSections →ₗ[ℝ] κW.smoothSections) (dpL : IsZerothOrderDiffOp pL) (dpY : IsZerothOrderDiffOp pY) (diL : IsZerothOrderDiffOp iL) (diY : IsZerothOrderDiffOp iY)
    (h1 : ∀ w, iL (pL w) + iY (pY w) = w)
    (h2 : ∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) (h3 : ∀ y, pY (iY y) = y ∧ pL (iY y) = 0)
    (a : σX.CompletedLevel (k + 1) ≃L[ℝ] σX.CompletedLevel (k + 1)) (b : σY.CompletedLevel k ≃L[ℝ] σY.CompletedLevel k) (c : σL.CompletedLevel k ≃L[ℝ] σL.CompletedLevel k)
    (ha : ∀ u v : κX.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L (u.1 a x)) → a (σX.toCompletedLevel _ u) = σX.toCompletedLevel _ v)
    (hbc : ∀ u v : κW.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L' (u.1 a x)) →
      b (σY.toCompletedLevel k (pY u)) = σY.toCompletedLevel k (pY v) ∧ c (σL.toCompletedLevel k (pL u)) = σL.toCompletedLevel k (pL v))
    (T₀ T₁ : σX.CompletedLevel (k + 1) →L[ℝ] σY.CompletedLevel k × σL.CompletedLevel k)
    (hT₀ : T₀ = (σX.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σX.continuousExtension σL (k + 1) k (pL ∘ₗ T)))
    (hF : IsFiniteIndex T₀) (hTT : IsFiniteRankLimit (T₀ - T₁)) (R : σX.CompletedLevel (k + 1) →L[ℝ] (σY.CompletedLevel k × σL.CompletedLevel k) × RealCoordinateSpace 0)
    (hRi : R.IsInvertible) (hRc : IsFiniteRankLimit (T₁.prod (0 : _ →L[ℝ] RealCoordinateSpace 0) - R)) :
    relativeSign R (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) R) = 1 := by
  have vX : κX.IsOrthogonalCocycle := hv.isOrthogonalCocycle_source
  have vW : κW.IsOrthogonalCocycle := hv.isOrthogonalCocycle_target
  obtain ⟨σW, cW, -⟩ := (hX X 𝒜 W₂ κW vW).1 G
  have d1 := hD X 𝒜 W₁ κX vX W₂ κW vW σX σW cX cW T k
  obtain ⟨e, he1, he2⟩ := exists_continuousExtension_prod_splitting hE hP σX σW σY σL k T pL pY iL iY (d1.1 (d1.2.2 G hT).1)
    ((hD X 𝒜 W₂ κW vW W₄ κL vL σW σL cW cL pL k).2.1 dpL)
    ((hD X 𝒜 W₂ κW vW W₃ κY vY σW σY cW cY pY k).2.1 dpY)
    ((hD X 𝒜 W₄ κL vL W₂ κW vW σL σW cL cW iL k).2.1 diL)
    ((hD X 𝒜 W₃ κY vY W₂ κW vW σY σW cY cW iY k).2.1 diY) h1 h2 h3 b c
  obtain ⟨k1, k2⟩ := (hS X 𝒜 G W₁ W₂ ⟨κX, κW, γ, γs⟩ hv _ _ k iso σX σW T cX cW hT').2 a
    (e.trans ((b.prodCongr c).trans e.symm)) ha (fun u v h => he2 u v (hbc u v h).1 (hbc u v h).2)
  exact relativeSign_conjugate_eq_one hC hR hA hI e _ T₀ T₁ (hT₀.trans he1) hF hTT R hRi hRc a (b.prodCongr c) k1 (k2.trans hs)

end RealStructureConjugation
end MonopoleEquations
