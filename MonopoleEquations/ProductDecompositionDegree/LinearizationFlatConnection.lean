import MonopoleEquations.ProductDecompositionDegree.LinearizationPairing
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations InnerProductScale

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem covariantDeriv_congr {e : Frame} {Γ : Connection W} {u v : RealFourSpace → W} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v) :
    covariantDeriv e Γ u x = covariantDeriv e Γ v x := by
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv_congr h, h.eq_of_nhds]

theorem firstOrderOperator_congr {e : Frame} {Γ : Connection W} {γ : Fin 4 → W →L[ℝ] W'} {u v : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] v) : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ v x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv_congr h, h.eq_of_nhds]

theorem covariantDeriv_neg {e : Frame} {Γ : Connection W} (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantDeriv e Γ (fun y => -u y) x = -covariantDeriv e Γ u x := by
  ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv_neg]; abel

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection W) x i j = 0 := by
  simp [curvature]

theorem alternation_eq_zero_of_symm {H : CotangentTensor (CotangentTensor W)} (h : ∀ i j, H i j = H j i) : antisymmetrize W H = 0 := by
  ext i j; simp [antisymmetrize, cotangentTensorEntry, h i j]

theorem divergence_zero (e : Frame) (Γ : Connection W) (x : RealFourSpace) : divergence e Γ (fun _ => (0 : CotangentTensor W)) x = 0 := by
  simp [divergence, covariantDeriv, covariantDerivAlong]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem eventuallyEq_of_eqOn_chart {α : Type} {G : OrthonormalFrameMetric 𝒜} {a : Fin 𝒜.numCharts} {f g : RealFourSpace → α} (h : Set.EqOn f g (𝒜.chartTarget a))
    {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : f =ᶠ[𝓝 x] g :=
  Filter.eventuallyEq_of_mem (((G.frame_isSmoothOn a).isOpen).mem_nhds hx) h

theorem selfDualDeriv_comp_gradient_eq_zero (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hRI : CurvatureIdentities) (hDD : CodiffSelfDualIdentities) (G : OrthonormalFrameMetric 𝒜)
    {κb : TransitionCocycle 𝒜 (CotangentTensor ℝ)} {κy : TransitionCocycle 𝒜 (SelfDualTensor ℝ)} (hκy : κy.IsOrthogonalCocycle) {σb : InnerProductScale κb.smoothSections} {σy : InnerProductScale κy.smoothSections}
    {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections}
    {dP : σb.CompletedLevel (7 + 1) →L[ℝ] σy.CompletedLevel 7} {d0 : σl.CompletedLevel (7 + 2) →L[ℝ] σb.CompletedLevel (7 + 1)}
    (hdP : ExtendsLocalOperator σb σy (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (G.frame a) (0 : Connection ℝ) (u a) x).snd) dP)
    (hd0 : ExtendsLocalOperator σl σb (7 + 2) (7 + 1) (fun u a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u a) x) d0) :
    dP ∘L d0 = 0 := by
  refine continuousLinearMap_ext_of_comp_toCompletedLevel hE σl (7 + 2) fun f => ?_
  obtain ⟨v, hv, e2⟩ := hd0 f
  rw [ContinuousLinearMap.comp_apply, e2, ContinuousLinearMap.zero_apply]
  refine apply_toCompletedLevel_eq_zero_of_extendsLocalOperator hM hκy hdP v fun a x hx => ?_
  simp only [Pi.zero_apply]
  rw [(hDD.firstOrderOperator_eq_divergence_antisymmetrize (G.frame a) (0 : Connection ℝ) (v.1 a) x).2.1]
  have e1 : covariantDeriv (G.frame a) ((0 : Connection ℝ).cotangentTensor (G.frame a)) (v.1 a) x =
      -iteratedCovariantDerivTwo (G.frame a) (0 : Connection ℝ) (f.1 a) x := by
    rw [covariantDeriv_congr (eventuallyEq_of_eqOn_chart (G := G) (hv a) hx), covariantDeriv_neg]; rfl
  have hs : ∀ i j, iteratedCovariantDerivTwo (G.frame a) (0 : Connection ℝ) (f.1 a) x i j = iteratedCovariantDerivTwo (G.frame a) (0 : Connection ℝ) (f.1 a) x j i := by
    intro i j
    have := hRI.secondCovariantDeriv_sub_swap_eq_curvature (Γ := (0 : Connection ℝ)) (G.frame_isSmoothOn a) contDiffOn_const (f.2.1.1 a) x hx i j
    rw [curvature_zero] at this
    exact sub_eq_zero.1 this
  rw [e1, map_neg, alternation_eq_zero_of_symm hs, neg_zero, map_zero]

theorem gradient_toCompletedLevel_const_one_eq_zero (hM : LocalOperatorsExist) (G : OrthonormalFrameMetric 𝒜) {κb : TransitionCocycle 𝒜 (CotangentTensor ℝ)} (hκb : κb.IsOrthogonalCocycle) {σb : InnerProductScale κb.smoothSections}
    {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} {d0 : σl.CompletedLevel (7 + 2) →L[ℝ] σb.CompletedLevel (7 + 1)}
    (hd0 : ExtendsLocalOperator σl σb (7 + 2) (7 + 1) (fun u a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u a) x) d0)
    {u : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} (hu : 𝒜.EqOnTargets u.1 1) : d0 (σl.toCompletedLevel (7 + 2) u) = 0 := by
  refine apply_toCompletedLevel_eq_zero_of_extendsLocalOperator hM hκb hd0 u fun a x hx => ?_
  have h1 : u.1 a =ᶠ[𝓝 x] fun _ => (1 : ℝ) := eventuallyEq_of_eqOn_chart (G := G) (hu a) hx
  simp only [Pi.zero_apply]
  rw [covariantDeriv_congr h1]
  ext i; simp [covariantDeriv, covariantDerivAlong]
end
end MonopoleEquations.LinearizedDeformationComplex
