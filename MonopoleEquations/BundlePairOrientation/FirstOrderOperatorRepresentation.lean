import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorRepresentation

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem differentiableAt_of_contDiffOn_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

theorem directionalDeriv_add {e : Frame} {i : Fin 4} {f g : RealFourSpace → W} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]
  rw [show fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x from
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem directionalDeriv_smul {e : Frame} {i : Fin 4} {f : RealFourSpace → W} {x : RealFourSpace} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : e.directionalDeriv i (fun y => c • f y) x = c • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv]
  rw [show fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x from
    (hf.hasFDerivAt.const_smul c).fderiv]
  rfl

theorem firstOrderOperator_eq_sum (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ f x = ∑ i, γ i (e.directionalDeriv i f x) + (∑ i, γ i ∘L Γ x i) (f x) := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def firstOrderExpr (G : OrthonormalFrameMetric 𝒜) (γ : Fin 4 → W →L[ℝ] W') (B : 𝒜.LocalFamily (W →L[ℝ] W')) (u : 𝒜.LocalFamily W) :
    𝒜.LocalFamily W' :=
  𝒜.indicatorTarget fun a x => ∑ i, γ i ((G.frame a).directionalDeriv i (u a) x) + B a x (u a x)

def symbolConnectionTerm (Γ : Fin 𝒜.numCharts → Connection W) (γ : Fin 4 → W →L[ℝ] W') : 𝒜.LocalFamily (W →L[ℝ] W') :=
  fun a x => ∑ i, γ i ∘L Γ a x i

theorem firstOrderExpr_of_mem {G : OrthonormalFrameMetric 𝒜} {γ : Fin 4 → W →L[ℝ] W'} {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    {u : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    firstOrderExpr G γ B u a x = ∑ i, γ i ((G.frame a).directionalDeriv i (u a) x) + B a x (u a x) := by
  simp [firstOrderExpr, FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]

theorem firstOrderExpr_of_not_mem {G : OrthonormalFrameMetric 𝒜} {γ : Fin 4 → W →L[ℝ] W'} {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    {u : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∉ 𝒜.chartTarget a) : firstOrderExpr G γ B u a x = 0 := by
  simp [firstOrderExpr, FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]

def firstOrderOperator (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (B : 𝒜.LocalFamily (W →L[ℝ] W')) (hU : ∀ a, IsOpen (𝒜.chartTarget a))
    (hmem : ∀ u : κ.smoothSections, firstOrderExpr G γ B u.1 ∈ κ'.smoothSections) : κ.smoothSections →ₗ[ℝ] κ'.smoothSections where
  toFun u := ⟨firstOrderExpr G γ B u.1, hmem u⟩
  map_add' u v := by
    apply Subtype.ext
    funext a x
    show firstOrderExpr G γ B (u.1 + v.1) a x = firstOrderExpr G γ B u.1 a x + firstOrderExpr G γ B v.1 a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [firstOrderExpr_of_mem hx, firstOrderExpr_of_mem hx, firstOrderExpr_of_mem hx]
      have hu := differentiableAt_of_contDiffOn_of_isOpen (hU a) (u.2.1.1 a) hx
      have hv := differentiableAt_of_contDiffOn_of_isOpen (hU a) (v.2.1.1 a) hx
      have e1 : ∀ i, (G.frame a).directionalDeriv i (u.1 a + v.1 a) x =
          (G.frame a).directionalDeriv i (u.1 a) x + (G.frame a).directionalDeriv i (v.1 a) x := fun i => directionalDeriv_add hu hv
      simp only [Pi.add_apply, e1, map_add, Finset.sum_add_distrib]
      abel
    · simp [firstOrderExpr_of_not_mem hx]
  map_smul' c u := by
    apply Subtype.ext
    funext a x
    show firstOrderExpr G γ B (c • u.1) a x = c • firstOrderExpr G γ B u.1 a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [firstOrderExpr_of_mem hx, firstOrderExpr_of_mem hx]
      have hu := differentiableAt_of_contDiffOn_of_isOpen (hU a) (u.2.1.1 a) hx
      have e1 : ∀ i, (G.frame a).directionalDeriv i (c • u.1 a) x = c • (G.frame a).directionalDeriv i (u.1 a) x :=
        fun i => directionalDeriv_smul c hu
      simp only [Pi.smul_apply, e1, map_smul, Finset.smul_sum, smul_add]
    · simp [firstOrderExpr_of_not_mem hx]

theorem firstOrderOperator_apply_coe (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (B : 𝒜.LocalFamily (W →L[ℝ] W')) (hU : ∀ a, IsOpen (𝒜.chartTarget a))
    (hmem : ∀ u : κ.smoothSections, firstOrderExpr G γ B u.1 ∈ κ'.smoothSections) (u : κ.smoothSections) :
    (firstOrderOperator G γ B hU hmem u).1 = firstOrderExpr G γ B u.1 := rfl

theorem firstOrderOperator_isFirstOrderWithSymbol (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (B : 𝒜.LocalFamily (W →L[ℝ] W')) (hU : ∀ a, IsOpen (𝒜.chartTarget a))
    (hmem : ∀ u : κ.smoothSections, firstOrderExpr G γ B u.1 ∈ κ'.smoothSections) (hB : 𝒜.IsSmooth B) :
    IsFirstOrderWithSymbol G γ (firstOrderOperator G γ B hU hmem) :=
  ⟨B, hB, fun _ _ _ hx => firstOrderExpr_of_mem hx⟩

theorem cut_mem_smoothSections_of_eqOn (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W'} {κ₀ : TransitionCocycle 𝒜 W} (hapi : TransitionCocycle.SmoothSectionCalculus G κ κ₀)
    {f g : 𝒜.LocalFamily W'} (hg : κ.IsSmoothSection g) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    𝒜.indicatorTarget f ∈ κ.smoothSections := by
  refine ⟨hapi.isSmoothSection_congr hg (fun a x hx => ?_), fun a x hx => ?_⟩
  · simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, h a x hx]
  · simp [FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]

theorem symbolConnectionTerm_isSmooth {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : ∀ a, ContDiffOn ℝ ∞ (Γ a) (𝒜.chartTarget a))
    (γ : Fin 4 → W →L[ℝ] W') : 𝒜.IsSmooth (symbolConnectionTerm Γ γ) := fun a => by
  unfold symbolConnectionTerm
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.mp (hΓ a) i)

theorem firstOrderExpr_symbolConnectionTerm_add {G : OrthonormalFrameMetric 𝒜} {γ : Fin 4 → W →L[ℝ] W'} {Γ : Fin 𝒜.numCharts → Connection W}
    {Z : 𝒜.LocalFamily (W →L[ℝ] W')} {u : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    firstOrderExpr G γ (fun a x => symbolConnectionTerm Γ γ a x + Z a x) u a x =
      covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x + Z a x (u a x) := by
  rw [firstOrderExpr_of_mem hx, firstOrderOperator_eq_sum]
  simp only [symbolConnectionTerm, ContinuousLinearMap.add_apply]
  abel
end

end FirstOrderOperatorRepresentation
end MonopoleEquations
