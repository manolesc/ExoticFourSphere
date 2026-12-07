import MonopoleEquations.ProductDecompositionDegree.TransportedOperator
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TransportedOperator
open ContinuousLinearMap

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]
  [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Xs]
  [CompleteSpace Ys]

variable {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {e : L₁ × Lb → G} (H : NonlinearDataHypotheses D 𝒢₁ t₁ e)
include H

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Ys] in
lemma contDiff_ringInverse_fiberAction : ContDiff ℝ ∞ fun η => Ring.inverse (D.fiberAction (e η)) := by
  rw [contDiff_iff_contDiffAt]
  intro η
  let u : (Xs →L[ℝ] Xs)ˣ := ⟨D.fiberAction (e η), D.fiberAction (e η)⁻¹, by
    rw [ContinuousLinearMap.mul_def, ← H.fiberAction_mul, mul_inv_cancel, H.fiberAction_one], by
    rw [ContinuousLinearMap.mul_def, ← H.fiberAction_mul, inv_mul_cancel, H.fiberAction_one]⟩
  exact (contDiffAt_ringInverse ℝ u).comp η H.contDiff_fiberAction_comp_expMap.contDiffAt

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Ys] in
lemma contDiff_localTransportedOperator (l₀ : Xs →L[ℝ] Ys) : ContDiff ℝ ∞ (localTransportedOperator D e l₀) :=
  H.contDiff_fiberEquationAction_comp_expMap.clm_comp (contDiff_const.clm_comp (contDiff_ringInverse_fiberAction H))

omit [CompleteSpace X₁] [CompleteSpace Xb] in
lemma isFiniteRankLimit_fderiv_localTransportedOperator_apply (hI : ApproximableIsClosedIdeal) {l₀ : Xs →L[ℝ] Ys} (hf : IsFiniteRank l₀) (η₀ : L₁ × Lb) (x : Xs) :
    IsFiniteRankLimit (fderiv ℝ (fun η => localTransportedOperator D e l₀ η x) η₀) := by
  have hA : HasFDerivAt (fun η => D.fiberEquationAction (e η)) (fderiv ℝ (fun η => D.fiberEquationAction (e η)) η₀) η₀ :=
    ((H.contDiff_fiberEquationAction_comp_expMap.differentiable (by simp)) η₀).hasFDerivAt
  have hP : HasFDerivAt (fun η => Ring.inverse (D.fiberAction (e η)) x)
      (fderiv ℝ (fun η => Ring.inverse (D.fiberAction (e η)) x) η₀) η₀ :=
    (((contDiff_ringInverse_fiberAction H).clm_apply contDiff_const).differentiable (by simp) η₀).hasFDerivAt
  have hu := l₀.hasFDerivAt.comp η₀ hP
  have hAu := hA.clm_apply hu
  have key : HasFDerivAt (fun η => localTransportedOperator D e l₀ η x) _ η₀ := hAu
  have hc := hA.clm_apply (hasFDerivAt_const (l₀ (Ring.inverse (D.fiberAction (e η₀)) x)) η₀)
  have h2 := H.isFiniteRankLimit_fderiv_fiberEquationAction η₀ (l₀ (Ring.inverse (D.fiberAction (e η₀)) x))
  rw [hc.fderiv, comp_zero, zero_add] at h2
  rw [key.fderiv]
  exact isFiniteRankLimit_add hI _ _ (isFiniteRankLimit_clm_comp hI _ _ (isFiniteRankLimit_comp_clm hI _ _ (isFiniteRankLimit_of_isFiniteRank hI _ hf))) h2

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Xs]
  [CompleteSpace Ys] in
lemma contDiff_action (g : G₁) : ContDiff ℝ ∞ (fun y => 𝒢₁.action t₁ g y) := by
  have : (fun y => 𝒢₁.action t₁ g y) = fun y => 𝒢₁.action t₁ g 0 + 𝒢₁.configurationAction g y := by
    funext y; rw [← sub_zero y, ← H.action_sub_action g y 0]; abel
  rw [this]
  exact contDiff_const.add (𝒢₁.configurationAction g).contDiff

def localFormArgument (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (ξ : ℝ × X₁ → L₁) (χP : Xb →L[ℝ] Lb) (g : G) (p : ℝ × X₁ × Xb) : L₁ × Lb :=
  (ξ (p.1, 𝒢₁.action t₁ (D.groupProjection g) p.2.1), χP (p.2.2 - D.baseTranslation g⁻¹))

variable {y₀ : X₁} {N : Set (ℝ × X₁)} {ξ : ℝ × X₁ → L₁} {sl : ℝ × X₁ → X₁} (hS : GaugeSlice 𝒢₁ t₁ y₀ N ξ sl)
  {l₀ : Xs →L[ℝ] Ys} (hl₀ : l₀ ∘L D.complexStructure = D.targetComplexStructure ∘L l₀) (χP : Xb →L[ℝ] Lb)
  (hχP : ∀ b, D.codifferential (b - D.functionDifferential (χP b)) = 0)

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Xs]
  [CompleteSpace Ys] in
include hS in
lemma contDiffAt_localFormArgument {g : G} {p : ℝ × X₁ × Xb} (hz : (p.1, 𝒢₁.action t₁ (D.groupProjection g) p.2.1) ∈ N) :
    ContDiffAt ℝ ∞ (localFormArgument D 𝒢₁ t₁ ξ χP g) p := by
  have inner : ContDiff ℝ ∞ (fun p : ℝ × X₁ × Xb => (p.1, 𝒢₁.action t₁ (D.groupProjection g) p.2.1)) :=
    contDiff_fst.prodMk ((contDiff_action H _).comp (contDiff_fst.comp contDiff_snd))
  exact ((hS.contDiffOn_coordinate.contDiffAt (hS.isOpen.mem_nhds hz)).comp p inner.contDiffAt).prodMk
    (χP.contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).contDiffAt

omit [CompleteSpace X₁] [CompleteSpace Xb] [CompleteSpace L₁] [CompleteSpace Lb] [CompleteSpace Xs]
  [CompleteSpace Ys] in
include hS hl₀ hχP in
lemma cutoff_smul_transportedOperator_eventuallyEq (χc : ℝ × X₁ → ℝ) {g : G} {p : ℝ × X₁ × Xb} (hz : (p.1, 𝒢₁.action t₁ (D.groupProjection g) p.2.1) ∈ N) :
    ∀ᶠ p' in 𝓝 p, χc (p'.1, p'.2.1) • transportedOperator D 𝒢₁ t₁ y₀ N l₀ p'.1 p'.2 =
      χc (p'.1, p'.2.1) • (D.fiberEquationAction g⁻¹ ∘L localTransportedOperator D e l₀ (localFormArgument D 𝒢₁ t₁ ξ χP g p') ∘L D.fiberAction g) := by
  have inner : ContDiff ℝ ∞ (fun p : ℝ × X₁ × Xb => (p.1, 𝒢₁.action t₁ (D.groupProjection g) p.2.1)) :=
    contDiff_fst.prodMk ((contDiff_action H _).comp (contDiff_fst.comp contDiff_snd))
  filter_upwards [inner.continuous.continuousAt.preimage_mem_nhds (hS.isOpen.mem_nhds hz)] with p' hp'
  obtain ⟨s, y, b⟩ := p'
  rw [transportedOperator_eq_localTransportedOperator H hS hl₀ χP hχP hp']
  rfl

end TransportedOperator
end MonopoleEquations
