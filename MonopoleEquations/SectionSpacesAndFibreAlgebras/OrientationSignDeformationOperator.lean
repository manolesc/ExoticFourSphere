import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignPointwiseActions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isBoundedLinear_of_isZerothOrderDiffOp [Fact CoordinateScaleDifferentialBounds] (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (hc : IsEquivalentToCoordinateNorm σ) (hc' : IsEquivalentToCoordinateNorm σ') (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (hP : IsZerothOrderDiffOp P) (k : ℕ) : σ.IsBoundedLinear σ' k k P :=
  ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hc hc' P k).2.1 hP

theorem isBoundedLinear_succ_of_isFirstOrderOp [Fact CoordinateScaleDifferentialBounds] (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (hc : IsEquivalentToCoordinateNorm σ) (hc' : IsEquivalentToCoordinateNorm σ') (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (G : OrthonormalFrameMetric 𝒜) (hP : IsAnticommutingSymbolOp G P) (k : ℕ) : σ.IsBoundedLinear σ' (k + 1) k P :=
  ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hc hc' P k).1
    (((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hc hc' P k).2.2 G hP).1
end

section
variable {E W Y L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

theorem prod_eq_equiv_comp (Dx : E →L[ℝ] Y) (δx : E →L[ℝ] L) (eT : E →L[ℝ] W) (pY : W →L[ℝ] Y) (pL : W →L[ℝ] L)
    (e : W ≃L[ℝ] Y × L) (he : ∀ x, e x = (pY x, pL x)) (h1 : Dx = pY ∘L eT) (h2 : δx = pL ∘L eT) :
    Dx.prod δx = (e : W →L[ℝ] Y × L) ∘L eT := by
  ext1 x
  simp [he, h1, h2]

theorem orientationActionSign_comp_equiv_prodCongr [Fact OrientationActionSignCalculus] (B : E →L[ℝ] W) (hB : IsFiniteIndex B) (e : W ≃L[ℝ] Y × L)
    (a : E ≃L[ℝ] E) (bY : Y ≃L[ℝ] Y) (bL : L ≃L[ℝ] L)
    (hC : IsFiniteRankLimit (conjugate a (e.trans ((bY.prodCongr bL).trans e.symm)) B - B)) :
    orientationActionSign ((e : W →L[ℝ] Y × L) ∘L B) a (bY.prodCongr bL) =
      orientationActionSign B a (e.trans ((bY.prodCongr bL).trans e.symm)) := by
  have key := (((Fact.out : OrientationActionSignCalculus) E W B hB).2 a _ hC).2.2.1 E (Y × L) (.refl ℝ E) e
  have h1 : conjugate (.refl ℝ E) e B = (e : W →L[ℝ] Y × L) ∘L B := by
    ext1 x; rfl
  have h2 : (ContinuousLinearEquiv.refl ℝ E).symm.trans (a.trans (.refl ℝ E)) = a :=
    ContinuousLinearEquiv.ext (funext fun x => rfl)
  have h3 : e.symm.trans ((e.trans ((bY.prodCongr bL).trans e.symm)).trans e) = bY.prodCongr bL :=
    ContinuousLinearEquiv.ext (funext fun x => by simp)
  rw [h1, h2, h3] at key
  exact key
end

section
variable {SW SY SL : Type} [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL]

theorem splitting_conj_prodCongr_toCompletedLevel [Fact ContinuousExtensionProperties] (σW : InnerProductScale SW) (σY : InnerProductScale SY) (σL : InnerProductScale SL) (k : ℕ)
    (pY : SW →ₗ[ℝ] SY) (pL : SW →ₗ[ℝ] SL) (iY : SY →ₗ[ℝ] SW) (iL : SL →ₗ[ℝ] SW)
    (hpY : σW.IsBoundedLinear σY k k pY) (hpL : σW.IsBoundedLinear σL k k pL) (hiY : σY.IsBoundedLinear σW k k iY) (hiL : σL.IsBoundedLinear σW k k iL)
    (e : σW.CompletedLevel k ≃L[ℝ] σY.CompletedLevel k × σL.CompletedLevel k)
    (he : ∀ x, e x = (σW.continuousExtension σY k k pY x, σW.continuousExtension σL k k pL x))
    (hes : ∀ y z, e.symm (y, z) = σY.continuousExtension σW k k iY y + σL.continuousExtension σW k k iL z)
    (ρY : SY →ₗ[ℝ] SY) (ρL : SL →ₗ[ℝ] SL) (bY : σY.CompletedLevel k ≃L[ℝ] σY.CompletedLevel k) (bL : σL.CompletedLevel k ≃L[ℝ] σL.CompletedLevel k)
    (hbY : ∀ y, bY (σY.toCompletedLevel k y) = σY.toCompletedLevel k (ρY y)) (hbL : ∀ z, bL (σL.toCompletedLevel k z) = σL.toCompletedLevel k (ρL z))
    (hsplit : ∀ w, iL (pL w) + iY (pY w) = w) (u v : SW) (hY : pY v = ρY (pY u)) (hL : pL v = ρL (pL u)) :
    e.trans ((bY.prodCongr bL).trans e.symm) (σW.toCompletedLevel k u) = σW.toCompletedLevel k v := by
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply, he]
  rw [continuousExtension_toCompletedLevel _ _ _ _ _ hpY, continuousExtension_toCompletedLevel _ _ _ _ _ hpL, hbY, hbL, hes, continuousExtension_toCompletedLevel _ _ _ _ _ hiY, continuousExtension_toCompletedLevel _ _ _ _ _ hiL,
    ← map_add, ← hY, ← hL, add_comm, hsplit]
end

section
variable {SX SY SL SA ST SW : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW]

theorem configurationAction_toCompletedLevel [Fact ContinuousExtensionProperties] (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) (hk : 7 ≤ k) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (γ : G) (g : SA)
    (haX : (𝒢.configurationAction γ : _ →L[ℝ] _) = 𝒮.configScale.continuousExtension 𝒮.configScale (k + 1) (k + 1) (𝒮.configRep g))
    (hb : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configRep) (u : SX) :
    𝒢.configurationAction γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.configRep g u) := by
  have hbX := isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hb (k + 1) (k + 1) (by omega) le_rfl).1 g
  rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hbX, ← haX]; rfl

theorem equationAction_toCompletedLevel [Fact ContinuousExtensionProperties] (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) (hk : 7 ≤ k) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (γ : G) (g : SA)
    (haY : (𝒢.equationAction γ : _ →L[ℝ] _) = 𝒮.equationScale.continuousExtension 𝒮.equationScale k k (𝒮.equationRep g))
    (hb : 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationRep) (y : SY) :
    𝒢.equationAction γ (𝒮.equationScale.toCompletedLevel k y) = 𝒮.equationScale.toCompletedLevel k (𝒮.equationRep g y) := by
  have hbY := isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hb k k hk le_rfl).1 g
  rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hbY, ← haY]; rfl

theorem gaugeFixingAction_toCompletedLevel [Fact ContinuousExtensionProperties] (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) (hk : 7 ≤ k) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (γ : G) (g : SA)
    (haL : (𝒢.gaugeFixingAction γ : _ →L[ℝ] _) = 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale k k (𝒮.infinitesimalGaugeRep g))
    (hb : 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeRep) (z : SL) :
    𝒢.gaugeFixingAction γ (𝒮.infinitesimalScale.toCompletedLevel k z) = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.infinitesimalGaugeRep g z) := by
  have hbL := isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hb k k hk le_rfl).1 g
  rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hbL, ← haL]; rfl

theorem orientationActionSign_deformationOperator_of_splitting [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact OrientationActionSignCalculus] (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (σW : InnerProductScale SW)
    (k : ℕ) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (t : ℝ)
    (x₀ : 𝒮.configScale.CompletedLevel (k + 1)) (hx₀ : 𝒮.configScale.toCompletedLevel (k + 1) 0 = x₀) (γ : G) (T : SX →ₗ[ℝ] SW) (pY : SW →ₗ[ℝ] SY) (pL : SW →ₗ[ℝ] SL)
    (iY : SY →ₗ[ℝ] SW) (iL : SL →ₗ[ℝ] SW) (hTb : 𝒮.configScale.IsBoundedLinear σW (k + 1) k T)
    (hpYb : σW.IsBoundedLinear 𝒮.equationScale k k pY) (hpLb : σW.IsBoundedLinear 𝒮.infinitesimalScale k k pL) (hiYb : 𝒮.equationScale.IsBoundedLinear σW k k iY)
    (hiLb : 𝒮.infinitesimalScale.IsBoundedLinear σW k k iL) (hsplit : ∀ w, iL (pL w) + iY (pY w) = w)
    (hpiL : ∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) (hpiY : ∀ y, pY (iY y) = y ∧ pL (iY y) = 0)
    (DF : SX →ₗ[ℝ] SY) (δ : SX →ₗ[ℝ] SL) (hpYT : ∀ u, DF u = pY (T u)) (hpLT : ∀ u, δ u = pL (T u))
    (hDx : 𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) 0) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k DF)
    (hδx : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) 0) = 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k δ)
    (ρY : SY →ₗ[ℝ] SY) (ρL : SL →ₗ[ℝ] SL) (hbY : ∀ y, 𝒢.equationAction γ (𝒮.equationScale.toCompletedLevel k y) = 𝒮.equationScale.toCompletedLevel k (ρY y))
    (hbL : ∀ z, 𝒢.gaugeFixingAction γ (𝒮.infinitesimalScale.toCompletedLevel k z) = 𝒮.infinitesimalScale.toCompletedLevel k (ρL z))
    (hFr : IsFiniteIndex (𝒮.configScale.continuousExtension σW (k + 1) k T)) (sg : ℤ)
    (hCS : ∀ β : σW.CompletedLevel k ≃L[ℝ] σW.CompletedLevel k, (∀ u v, pY v = ρY (pY u) → pL v = ρL (pL u) → β (σW.toCompletedLevel k u) = σW.toCompletedLevel k v) →
      IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) β (𝒮.configScale.continuousExtension σW (k + 1) k T) - 𝒮.configScale.continuousExtension σW (k + 1) k T) ∧
      orientationActionSign (𝒮.configScale.continuousExtension σW (k + 1) k T) (𝒢.configurationAction γ) β = sg) :
    orientationActionSign (𝒢.deformationOperator t x₀) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = sg := by
  subst hx₀
  obtain ⟨e, he, hes⟩ := (Fact.out : SplittingExtendsToCompletedLevel) _ σW _ 𝒮.equationScale _ 𝒮.infinitesimalScale k pY pL iY iL hpYb hpLb hiYb hiLb
    (fun u => by rw [add_comm]; exact hsplit u) (fun y => (hpiY y).1) (fun ξ => (hpiL ξ).1)
    (fun ξ => (hpiL ξ).2) (fun y => (hpiY y).2)
  have hTe : 𝒢.deformationOperator t (𝒮.configScale.toCompletedLevel (k + 1) 0) = (e : σW.CompletedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k × 𝒮.infinitesimalScale.CompletedLevel k) ∘L 𝒮.configScale.continuousExtension σW (k + 1) k T :=
    prod_eq_equiv_comp (𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) 0)) (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) 0)) _ _ _ e he (hDx.trans (continuousExtension_comp_of_eq _ _ _ _ _ _ T pY DF hpYT hTb hpYb))
      (hδx.trans (continuousExtension_comp_of_eq _ _ _ _ _ _ T pL δ hpLT hTb hpLb))
  have hβ := fun u v hY hL => splitting_conj_prodCongr_toCompletedLevel σW 𝒮.equationScale 𝒮.infinitesimalScale k pY pL iY iL hpYb hpLb hiYb hiLb e he hes ρY ρL
    (𝒢.equationAction γ) (𝒢.gaugeFixingAction γ) hbY hbL hsplit u v hY hL
  obtain ⟨hC, hs⟩ := hCS _ hβ
  rw [hTe, orientationActionSign_comp_equiv_prodCongr _ hFr e _ _ _ hC, hs]
end

end DeformationOrientationSign
end MonopoleEquations
