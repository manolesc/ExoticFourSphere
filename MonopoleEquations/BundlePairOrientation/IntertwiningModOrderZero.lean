import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace IntertwiningOrderZero

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

def orderZeroCoeff (G : OrthonormalFrameMetric 𝒜) (γ₁ : Fin 4 → W₁ →L[ℝ] W₁') (L : 𝒜.LocalFamily (W →L[ℝ] W₁))
    (L' : 𝒜.LocalFamily (W' →L[ℝ] W₁')) (B : 𝒜.LocalFamily (W →L[ℝ] W')) (B₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁')) :
    𝒜.LocalFamily (W →L[ℝ] W₁') := fun a x =>
  L' a x ∘L B a x - B₁ a x ∘L L a x -
    ∑ i, γ₁ i ∘L fderiv ℝ (L a) x ((G.frame a).basisVector i x)

theorem isSmooth_orderZeroCoeff (γ₁ : Fin 4 → W₁ →L[ℝ] W₁') (L : 𝒜.LocalFamily (W →L[ℝ] W₁))
    (L' : 𝒜.LocalFamily (W' →L[ℝ] W₁')) (B : 𝒜.LocalFamily (W →L[ℝ] W')) (B₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁'))
    (hL : 𝒜.IsSmooth L) (hL' : 𝒜.IsSmooth L') (hB : 𝒜.IsSmooth B) (hB₁ : 𝒜.IsSmooth B₁) : 𝒜.IsSmooth (orderZeroCoeff G γ₁ L L' B B₁) := by
  intro a
  have hdL : ContDiffOn ℝ ∞ (fderiv ℝ (L a)) (𝒜.chartTarget a) :=
    (hL a).fderiv_of_isOpen (isOpen_chartTarget a) (by simp)
  have hv : ∀ i, ContDiffOn ℝ ∞ (fun x => (G.frame a).basisVector i x) (𝒜.chartTarget a) := fun i =>
    ((G.frame_isSmoothOn a).contDiffOn).clm_apply contDiffOn_const
  show ContDiffOn ℝ ∞ (fun x => L' a x ∘L B a x - B₁ a x ∘L L a x -
    ∑ i, γ₁ i ∘L fderiv ℝ (L a) x ((G.frame a).basisVector i x)) (𝒜.chartTarget a)
  refine (((hL' a).clm_comp (hB a)).sub ((hB₁ a).clm_comp (hL a))).sub ?_
  refine ContDiffOn.sum fun i _ => ?_
  exact contDiffOn_const.clm_comp (hdL.clm_apply (hv i))

theorem intertwining_sub_apply_eq_orderZeroCoeff (C : BundlePairWithSymbol 𝒜 W W') (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') (L : 𝒜.LocalFamily (W →L[ℝ] W₁))
    (L' : 𝒜.LocalFamily (W' →L[ℝ] W₁')) (hI : C.IsIso C₁ L L')
    (P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections) (P₁ : C₁.sourceCocycle.smoothSections →ₗ[ℝ] C₁.targetCocycle.smoothSections) (s : C.sourceCocycle.smoothSections →ₗ[ℝ] C₁.sourceCocycle.smoothSections)
    (r : C.targetCocycle.smoothSections →ₗ[ℝ] C₁.targetCocycle.smoothSections) (B : 𝒜.LocalFamily (W →L[ℝ] W')) (B₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁'))
    (hP : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = ∑ i, C.symbol i ((G.frame a).directionalDeriv i (u.1 a) x) + B a x (u.1 a x))
    (hP₁ : ∀ u a, ∀ x ∈ 𝒜.chartTarget a,
      (P₁ u).1 a x = ∑ i, C₁.symbol i ((G.frame a).directionalDeriv i (u.1 a) x) + B₁ a x (u.1 a x))
    (hs : IsPointwiseMultiplication s L) (hr : IsPointwiseMultiplication r L') (u : C.sourceCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ((r ∘ₗ P - P₁ ∘ₗ s) u).1 a x = orderZeroCoeff G C₁.symbol L L' B B₁ a x (u.1 a x) := by
  have hUo : 𝒜.chartTarget a ∈ 𝓝 x := (isOpen_chartTarget a).mem_nhds hx
  have hLd : DifferentiableAt ℝ (L a) x :=
    ((hI.isBundleMap_source.isSmooth a).differentiableOn (by simp) x hx).differentiableAt hUo
  have hud : DifferentiableAt ℝ (u.1 a) x :=
    ((u.2.1.1 a).differentiableOn (by simp) x hx).differentiableAt hUo
  have hev : (s u).1 a =ᶠ[𝓝 x] fun y => L a y (u.1 a y) :=
    Filter.mem_of_superset hUo fun y hy => hs u a y hy
  have hd : ∀ i, (G.frame a).directionalDeriv i ((s u).1 a) x =
      L a x ((G.frame a).directionalDeriv i (u.1 a) x) + fderiv ℝ (L a) x ((G.frame a).basisVector i x) (u.1 a x) := by
    intro i
    simp only [Frame.directionalDeriv, hev.fderiv_eq, fderiv_clm_apply hLd hud]
    rfl
  have hsym : ∀ i w, L' a x (C.symbol i w) = C₁.symbol i (L a x w) := fun i w =>
    DFunLike.congr_fun (hI.comp_symbol_eq_symbol_comp a x hx i) w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub, Pi.sub_apply]
  rw [hr _ a x hx, hP u a x hx, hP₁ _ a x hx]
  simp only [hd]
  rw [hs u a x hx]
  simp only [map_add, map_sum, hsym, Finset.sum_add_distrib, orderZeroCoeff, sub_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_sum,
    Finset.sum_apply]
  abel

end IntertwiningOrderZero

theorem isoIntertwinesModOrderZero : IsoIntertwinesModOrderZero := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C _ W₁ _ _ _ W₁' _ _ _ C₁ _ L L' hI P P₁ s r hP hP₁ hs hr
  obtain ⟨B, hB, hPB⟩ := hP
  obtain ⟨B₁, hB₁, hPB₁⟩ := hP₁
  exact ⟨_, IntertwiningOrderZero.isSmooth_orderZeroCoeff C₁.symbol L L' B B₁ hI.isBundleMap_source.isSmooth hI.isBundleMap_target.isSmooth hB hB₁,
    fun u a x hx => IntertwiningOrderZero.intertwining_sub_apply_eq_orderZeroCoeff C C₁ L L' hI P P₁ s r B B₁ hPB hPB₁ hs hr u a x hx⟩

instance instFactIsoIntertwinesModOrderZero : Fact IsoIntertwinesModOrderZero := ⟨isoIntertwinesModOrderZero⟩

end MonopoleEquations
