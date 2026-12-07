import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningOperators
open scoped Topology ContDiff RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedThickeningFiniteIndex

lemma eq_on_closure_prod_of_denseRange {A X L B α β : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace L]
    [TopologicalSpace B] [T2Space B] (f g : A × X × L → B) (hf : Continuous f) (hg : Continuous g)
    (s : Set A) (ιX : α → X) (ιL : β → L) (hX : DenseRange ιX) (hL : DenseRange ιL)
    (h : ∀ a ∈ s, ∀ u v, f (a, ιX u, ιL v) = g (a, ιX u, ιL v)) :
    ∀ a ∈ closure s, ∀ x ξ, f (a, x, ξ) = g (a, x, ξ) := by
  have hZ : IsClosed {q | f q = g q} := isClosed_eq hf hg
  have hD : s ×ˢ (range ιX ×ˢ range ιL) ⊆ {q | f q = g q} := by
    rintro ⟨a, _, _⟩ ⟨ha, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact h a ha u v
  have hc := closure_minimal hD hZ
  rw [closure_prod_eq, closure_prod_eq, hX.closure_range, hL.closure_range] at hc
  intro a ha x ξ
  exact hc ⟨ha, trivial, trivial⟩

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)

def completedAlgebraConfigAction (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep a x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1)
    𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) a) a

def thickeningAction (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (ξ : Θ.ExtendedLevel k) : Θ.ExtendedLevel k :=
  (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep a ξ.1, ξ.2)

def smoothPointInclusion (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) : Θ.ExtendedLevel k := (Θ.sectionScale.toCompletedLevel (k + 1) p.1, p.2)

variable [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus]

lemma denseRange_smoothPointInclusion : DenseRange (smoothPointInclusion Θ k) :=
  (denseRange_toCompletedLevel Θ.sectionScale (k + 1)).prodMap denseRange_id

lemma continuous_completedAlgebraConfigAction (t : ℝ) {Z : Type} [TopologicalSpace Z] {a : Z → 𝒮.algebraScale.CompletedLevel (k + 2)}
    {x : Z → 𝒮.configScale.CompletedLevel (k + 1)} (ha : Continuous a) (hx : Continuous x) :
    Continuous fun z => completedAlgebraConfigAction 𝒮 k t (a z) (x z) := by
  unfold completedAlgebraConfigAction; fun_prop

lemma continuous_thickeningAction {Z : Type} [TopologicalSpace Z] {a : Z → 𝒮.algebraScale.CompletedLevel (k + 2)}
    {ξ : Z → Θ.ExtendedLevel k} (ha : Continuous a) (hξ : Continuous ξ) :
    Continuous fun z => thickeningAction Θ 𝒮 k (a z) (ξ z) := by
  unfold thickeningAction; fun_prop

lemma completedAlgebraConfigAction_toCompletedLevel (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (g : SA) (u : SX) :
    completedAlgebraConfigAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t g u) := by
  have h1 : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep := (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1
  have h2 : 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) := (hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t
  have h3 : 𝒮.formScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling := (hV.derivCoupling_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).2
  unfold completedAlgebraConfigAction
  rw [bilinearExtension_toCompletedLevel _ _ _ _ h1, continuousExtension_toCompletedLevel _ _ _ h2, bilinearExtension_toCompletedLevel _ _ _ _ h3, ScaledGaugeSystem.gaugeAction, map_add]

lemma thickeningAction_smoothPointInclusion (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (g : SA) (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    thickeningAction Θ 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) (smoothPointInclusion Θ k p) = smoothPointInclusion Θ k (Θ.sectionRep g p.1, p.2) := by
  have h1 : 𝒮.algebraScale.IsBoundedBilinear Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep := (hΘ.isTameBilinear_domainRep (k + 2) (k + 1) (by omega) (by omega)).1
  simp only [thickeningAction, smoothPointInclusion]
  rw [bilinearExtension_toCompletedLevel _ _ _ _ h1]

lemma completedKernelOperator_smoothPointInclusion (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (v : SX) (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    completedKernelOperator Θ 𝒮 k t (𝒮.configScale.toCompletedLevel (k + 1) v) (smoothPointInclusion Θ k p) = Θ.targetScale.toCompletedLevel k (Θ.kernelOperator t v p) := by
  have hD : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling :=
    isBoundedBilinear_mono _ _ _ _ (hΘ.operator_isValid.2 (k + 1) k (by omega) (by omega)).1 le_rfl (Nat.le_succ k) le_rfl
  have hl : ∀ i, Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t (𝒮.configScale.toCompletedLevel (k + 1) v)) =
      Θ.targetScale.toCompletedLevel k (Θ.thickeningSection i t v) := fun i => by
    rw [(isSmoothExtension_smoothExtension 𝒮.configScale Θ.targetScale (Θ.thickeningSection i) (hΘ.correction_lifts i).1 (k + 1) (by omega)).2, inclusion_toCompletedLevel _ (Nat.le_succ k)]
  rw [completedKernelOperator_apply]
  simp only [smoothPointInclusion, AffineFirstOrderOperator.completedOperator, ContinuousLinearMap.add_apply, hl]
  rw [continuousExtension_toCompletedLevel _ _ _ ((hΘ.operator_isValid.1 k).1 t), bilinearExtension_toCompletedLevel _ _ _ _ hD]
  simp [ThickeningData.kernelOperator, AffineFirstOrderOperator.eval, map_sub, map_sum, map_smul, map_add]

lemma completedEvaluation_smoothPointInclusion (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (v : SX) (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    completedEvaluation Θ 𝒮 k t (𝒮.configScale.toCompletedLevel (k + 1) v) (smoothPointInclusion Θ k p) = 𝒮.equationScale.toCompletedLevel k (Θ.perturbation t v p) := by
  have hl : ∀ i, 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t (𝒮.configScale.toCompletedLevel (k + 1) v)) =
      𝒮.equationScale.toCompletedLevel k (Θ.thickeningEquationSection i t v) := fun i => by
    rw [(isSmoothExtension_smoothExtension 𝒮.configScale 𝒮.equationScale (Θ.thickeningEquationSection i) (hΘ.correction_lifts i).2 (k + 1) (by omega)).2, inclusion_toCompletedLevel _ (Nat.le_succ k)]
  rw [completedEvaluation_apply]
  simp only [smoothPointInclusion, hl]
  rw [continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_mono _ _ _ (hΘ.isBoundedLinear_embedding k) (Nat.le_succ k) le_rfl)]
  simp [ThickeningData.perturbation, map_sum, map_smul, map_add]

lemma completedInnerProduct_smoothPointInclusion (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (p q : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    completedInnerProduct Θ k t (smoothPointInclusion Θ k p) (smoothPointInclusion Θ k q) = Θ.innerProduct t p q := by
  rw [completedInnerProduct_apply]
  simp only [smoothPointInclusion]
  rw [continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_mono _ _ _ ((hΘ.weight_smoothPath 0).1 t) (Nat.zero_le _) le_rfl),
    inclusion_toCompletedLevel _ (Nat.zero_le _), inner_toCompletedLevel]
  rfl
end
end CompletedThickeningFiniteIndex
end MonopoleEquations
