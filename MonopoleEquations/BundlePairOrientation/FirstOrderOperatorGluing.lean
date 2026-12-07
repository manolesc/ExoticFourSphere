import MonopoleEquations.BundlePairOrientation.FirstOrderOperatorLocalForm
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorConstruction

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def firstOrderFamily (G : OrthonormalFrameMetric 𝒜) (γ : Fin 4 → W →L[ℝ] W') (B : 𝒜.LocalFamily (W →L[ℝ] W')) (u : 𝒜.LocalFamily W) :
    𝒜.LocalFamily W' :=
  𝒜.indicatorTarget fun a x => ∑ i, γ i ((G.frame a).directionalDeriv i (u a) x) + B a x (u a x)

def orderZeroPart (Γ : Fin 𝒜.numCharts → Connection W) (γ : Fin 4 → W →L[ℝ] W') : 𝒜.LocalFamily (W →L[ℝ] W') :=
  fun a x => ∑ i, γ i ∘L Γ a x i

theorem firstOrderFamily_of_mem {G : OrthonormalFrameMetric 𝒜} {γ : Fin 4 → W →L[ℝ] W'} {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    {u : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    firstOrderFamily G γ B u a x = ∑ i, γ i ((G.frame a).directionalDeriv i (u a) x) + B a x (u a x) := by
  simp [firstOrderFamily, FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]

theorem firstOrderFamily_of_notMem {G : OrthonormalFrameMetric 𝒜} {γ : Fin 4 → W →L[ℝ] W'} {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    {u : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∉ 𝒜.chartTarget a) : firstOrderFamily G γ B u a x = 0 := by
  simp [firstOrderFamily, FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]

def firstOrderOperator (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (B : 𝒜.LocalFamily (W →L[ℝ] W')) (hU : ∀ a, IsOpen (𝒜.chartTarget a))
    (hmem : ∀ u : κ.smoothSections, firstOrderFamily G γ B u.1 ∈ κ'.smoothSections) : κ.smoothSections →ₗ[ℝ] κ'.smoothSections where
  toFun u := ⟨firstOrderFamily G γ B u.1, hmem u⟩
  map_add' u v := by
    apply Subtype.ext
    funext a x
    show firstOrderFamily G γ B (u.1 + v.1) a x = firstOrderFamily G γ B u.1 a x + firstOrderFamily G γ B v.1 a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [firstOrderFamily_of_mem hx, firstOrderFamily_of_mem hx, firstOrderFamily_of_mem hx]
      have hu := differentiableAt_of_contDiffOn_of_isOpen (hU a) (u.2.1.1 a) hx
      have hv := differentiableAt_of_contDiffOn_of_isOpen (hU a) (v.2.1.1 a) hx
      have e1 : ∀ i, (G.frame a).directionalDeriv i (u.1 a + v.1 a) x =
          (G.frame a).directionalDeriv i (u.1 a) x + (G.frame a).directionalDeriv i (v.1 a) x := fun i => directionalDeriv_add hu hv
      simp only [Pi.add_apply, e1, map_add, Finset.sum_add_distrib]
      abel
    · simp [firstOrderFamily_of_notMem hx]
  map_smul' c u := by
    apply Subtype.ext
    funext a x
    show firstOrderFamily G γ B (c • u.1) a x = c • firstOrderFamily G γ B u.1 a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [firstOrderFamily_of_mem hx, firstOrderFamily_of_mem hx]
      have hu := differentiableAt_of_contDiffOn_of_isOpen (hU a) (u.2.1.1 a) hx
      have e1 : ∀ i, (G.frame a).directionalDeriv i (c • u.1 a) x = c • (G.frame a).directionalDeriv i (u.1 a) x :=
        fun i => directionalDeriv_smul c hu
      simp only [Pi.smul_apply, e1, map_smul, Finset.smul_sum, smul_add]
    · simp [firstOrderFamily_of_notMem hx]

theorem isFirstOrderWithSymbol_firstOrderOperator (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W')
    (B : 𝒜.LocalFamily (W →L[ℝ] W')) (hU : ∀ a, IsOpen (𝒜.chartTarget a))
    (hmem : ∀ u : κ.smoothSections, firstOrderFamily G γ B u.1 ∈ κ'.smoothSections) (hB : 𝒜.IsSmooth B) :
    IsFirstOrderWithSymbol G γ (firstOrderOperator G γ B hU hmem) :=
  ⟨B, hB, fun _ _ _ hx => firstOrderFamily_of_mem hx⟩

theorem indicatorTarget_mem_smoothSections_of_eqOn (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W'} {κ₀ : TransitionCocycle 𝒜 W} (hapi : TransitionCocycle.SmoothSectionCalculus G κ κ₀)
    {f g : 𝒜.LocalFamily W'} (hg : κ.IsSmoothSection g) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    𝒜.indicatorTarget f ∈ κ.smoothSections := by
  refine ⟨hapi.isSmoothSection_congr hg (fun a x hx => ?_), fun a x hx => ?_⟩
  · simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, h a x hx]
  · simp [FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]

theorem isSmooth_orderZeroPart {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : ∀ a, ContDiffOn ℝ ∞ (Γ a) (𝒜.chartTarget a))
    (γ : Fin 4 → W →L[ℝ] W') : 𝒜.IsSmooth (orderZeroPart Γ γ) := fun a => by
  unfold orderZeroPart
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.mp (hΓ a) i)

theorem divergence_comp_eq_sum_directionalDeriv_add (e : Frame) (Γ : Connection W) {γs : Fin 4 → W' →L[ℝ] W} (L : W' →L[ℝ] CotangentTensor W)
    (hL : ∀ v, L v = WithLp.toLp 2 (fun i => γs i v)) {v : RealFourSpace → W'} {x : RealFourSpace}
    (hv : DifferentiableAt ℝ v x) :
    divergence e Γ (fun y => L (v y)) x =
      ∑ i, γs i (e.directionalDeriv i v x) + (∑ i, piLpProj W i ∘L (Γ.cotangentTensor e x i) ∘L L) (v x) := by
  have h1 : ∀ i, e.directionalDeriv i (fun y => L (v y)) x = L (e.directionalDeriv i v x) := fun i => directionalDeriv_clm_apply L hv
  simp only [divergence, covariantDeriv, covariantDerivAlong, h1]
  simp [hL, Finset.sum_add_distrib]
end

end FirstOrderOperatorConstruction
end MonopoleEquations
