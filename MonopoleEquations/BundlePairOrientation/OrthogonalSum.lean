import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalSumSections

section
variable {W W' W'' W₁ W₁' W₁'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [NormedAddCommGroup W₁''] [InnerProductSpace ℝ W₁'']

theorem orthogonalSumMap_apply (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (v : OrthogonalSum W W₁) :
    orthogonalSumMap f g v = WithLp.toLp 2 (f v.fst, g v.snd) := rfl

theorem orthogonalSumMap_fst (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (v : OrthogonalSum W W₁) :
    (orthogonalSumMap f g v).fst = f v.fst := rfl

theorem orthogonalSumMap_snd (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (v : OrthogonalSum W W₁) :
    (orthogonalSumMap f g v).snd = g v.snd := rfl

theorem orthogonalSum_ext {v w : OrthogonalSum W W₁} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

theorem add_fst (v w : OrthogonalSum W W₁) : (v + w).fst = v.fst + w.fst := rfl
theorem add_snd (v w : OrthogonalSum W W₁) : (v + w).snd = v.snd + w.snd := rfl
theorem smul_fst (c : ℝ) (v : OrthogonalSum W W₁) : (c • v).fst = c • v.fst := rfl
theorem smul_snd (c : ℝ) (v : OrthogonalSum W W₁) : (c • v).snd = c • v.snd := rfl
theorem zero_fst : (0 : OrthogonalSum W W₁).fst = 0 := rfl
theorem zero_snd : (0 : OrthogonalSum W W₁).snd = 0 := rfl

theorem orthogonalSumMap_comp (f : W' →L[ℝ] W'') (g : W₁' →L[ℝ] W₁'') (f' : W →L[ℝ] W') (g' : W₁ →L[ℝ] W₁') :
    orthogonalSumMap f g ∘L orthogonalSumMap f' g' = orthogonalSumMap (f ∘L f') (g ∘L g') := by
  ext v <;> rfl

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem fst_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W₁) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (orthogonalSumFst W W₁) f s
theorem snd_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W₁) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (orthogonalSumSnd W W₁) f s

def tensorFst (t : CotangentTensor (OrthogonalSum W W₁)) : CotangentTensor W := WithLp.toLp 2 fun i => (t i).fst
def tensorSnd (t : CotangentTensor (OrthogonalSum W W₁)) : CotangentTensor W₁ := WithLp.toLp 2 fun i => (t i).snd

theorem principalSymbol_apply (γ : Fin 4 → W →L[ℝ] W') (t : CotangentTensor W) : principalSymbol γ t = ∑ i, γ i (t i) := by
  simp [principalSymbol]

theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (t : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ t i = ∑ j, O (EuclideanSpace.single i 1) j • κ (t j) := by
  simp [pullbackTensorMap]

theorem principalSymbol_orthogonalSumMap_fst (γ : Fin 4 → W →L[ℝ] W') (γ₁ : Fin 4 → W₁ →L[ℝ] W₁') (t : CotangentTensor (OrthogonalSum W W₁)) :
    (principalSymbol (fun i => orthogonalSumMap (γ i) (γ₁ i)) t).fst = principalSymbol γ (tensorFst t) := by
  rw [principalSymbol_apply, principalSymbol_apply, fst_sum]; rfl
theorem principalSymbol_orthogonalSumMap_snd (γ : Fin 4 → W →L[ℝ] W') (γ₁ : Fin 4 → W₁ →L[ℝ] W₁') (t : CotangentTensor (OrthogonalSum W W₁)) :
    (principalSymbol (fun i => orthogonalSumMap (γ i) (γ₁ i)) t).snd = principalSymbol γ₁ (tensorSnd t) := by
  rw [principalSymbol_apply, principalSymbol_apply, snd_sum]; rfl

theorem tensorFst_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W) (κ₁ : W₁ →L[ℝ] W₁) (t : CotangentTensor (OrthogonalSum W W₁)) :
    tensorFst (pullbackTensorMap O (orthogonalSumMap κ κ₁) t) = pullbackTensorMap O κ (tensorFst t) := by
  ext i
  simp only [tensorFst, PiLp.toLp_apply, cotangentTensorMap_apply, fst_sum]; rfl
theorem tensorSnd_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W) (κ₁ : W₁ →L[ℝ] W₁) (t : CotangentTensor (OrthogonalSum W W₁)) :
    tensorSnd (pullbackTensorMap O (orthogonalSumMap κ κ₁) t) = pullbackTensorMap O κ₁ (tensorSnd t) := by
  ext i
  simp only [tensorSnd, PiLp.toLp_apply, cotangentTensorMap_apply, snd_sum]; rfl

variable (C : BundlePairWithSymbol 𝒜 W W') (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') (G : OrthonormalFrameMetric 𝒜)

theorem inner_orthogonalSum_symbol (hC : C.IsAnticommutingSymbol G) (hC₁ : C₁.IsAnticommutingSymbol G) (i : Fin 4) (v : OrthogonalSum W W₁) (w : OrthogonalSum W' W₁') :
    ⟪(C.orthogonalSum C₁).symbol i v, w⟫ = ⟪v, (C.orthogonalSum C₁).adjointSymbol i w⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (hC.inner_symbol_eq_inner_adjointSymbol i _ _) (hC₁.inner_symbol_eq_inner_adjointSymbol i _ _)

theorem orthogonalSum_adjointSymbol_symbol_anticomm (hC : C.IsAnticommutingSymbol G) (hC₁ : C₁.IsAnticommutingSymbol G) (i j : Fin 4) (v : OrthogonalSum W W₁) :
    (C.orthogonalSum C₁).adjointSymbol i ((C.orthogonalSum C₁).symbol j v) + (C.orthogonalSum C₁).adjointSymbol j ((C.orthogonalSum C₁).symbol i v) =
      if i = j then (2 : ℝ) • v else 0 := by
  have h1 := hC.adjointSymbol_comp_symbol_add_swap i j v.fst
  have h2 := hC₁.adjointSymbol_comp_symbol_add_swap i j v.snd
  split_ifs at h1 h2 ⊢ with h
  · exact orthogonalSum_ext h1 h2
  · exact orthogonalSum_ext h1 h2

theorem orthogonalSum_symbol_adjointSymbol_anticomm (hC : C.IsAnticommutingSymbol G) (hC₁ : C₁.IsAnticommutingSymbol G) (i j : Fin 4) (w : OrthogonalSum W' W₁') :
    (C.orthogonalSum C₁).symbol i ((C.orthogonalSum C₁).adjointSymbol j w) + (C.orthogonalSum C₁).symbol j ((C.orthogonalSum C₁).adjointSymbol i w) =
      if i = j then (2 : ℝ) • w else 0 := by
  have h1 := hC.symbol_comp_adjointSymbol_add_swap i j w.fst
  have h2 := hC₁.symbol_comp_adjointSymbol_add_swap i j w.snd
  split_ifs at h1 h2 ⊢ with h
  · exact orthogonalSum_ext h1 h2
  · exact orthogonalSum_ext h1 h2

theorem orthogonalSum_isConstantBundleMap_principalSymbol (hC : C.IsAnticommutingSymbol G) (hC₁ : C₁.IsAnticommutingSymbol G) :
    ((C.orthogonalSum C₁).sourceCocycle.cotangentTensor G).IsConstantBundleMap (C.orthogonalSum C₁).targetCocycle (principalSymbol (C.orthogonalSum C₁).symbol) := by
  intro a b x hx
  have h1 := ContinuousLinearMap.ext_iff.mp (hC.isConstantBundleMap_principalSymbol a b x hx)
  have h2 := ContinuousLinearMap.ext_iff.mp (hC₁.isConstantBundleMap_principalSymbol a b x hx)
  ext t
  apply orthogonalSum_ext
  · show C.targetCocycle a b x ((principalSymbol (fun i => orthogonalSumMap (C.symbol i) (C₁.symbol i)) t).fst) =
      (principalSymbol (fun i => orthogonalSumMap (C.symbol i) (C₁.symbol i)) (pullbackTensorMap (G.transitionRotation a b x) (orthogonalSumMap (C.sourceCocycle a b x) (C₁.sourceCocycle a b x)) t)).fst
    rw [principalSymbol_orthogonalSumMap_fst, principalSymbol_orthogonalSumMap_fst, tensorFst_cotangentTensorMap]
    exact h1 (tensorFst t)
  · show C₁.targetCocycle a b x ((principalSymbol (fun i => orthogonalSumMap (C.symbol i) (C₁.symbol i)) t).snd) =
      (principalSymbol (fun i => orthogonalSumMap (C.symbol i) (C₁.symbol i)) (pullbackTensorMap (G.transitionRotation a b x) (orthogonalSumMap (C.sourceCocycle a b x) (C₁.sourceCocycle a b x)) t)).snd
    rw [principalSymbol_orthogonalSumMap_snd, principalSymbol_orthogonalSumMap_snd, tensorSnd_cotangentTensorMap]
    exact h2 (tensorSnd t)
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

def orthogonalSumInl (W W₁ : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] : W →L[ℝ] OrthogonalSum W W₁ := orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0
def orthogonalSumInr (W W₁ : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] : W₁ →L[ℝ] OrthogonalSum W W₁ := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W₁)

theorem orthogonalSumMap_eq_inl_comp_add_inr_comp (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') :
    orthogonalSumMap f g = orthogonalSumInl W' W₁' ∘L (f ∘L orthogonalSumFst W W₁) + orthogonalSumInr W' W₁' ∘L (g ∘L orthogonalSumSnd W W₁) := by
  ext v
  apply orthogonalSum_ext
  · show f v.fst = f v.fst + 0; simp
  · show g v.snd = 0 + g v.snd; simp

theorem contDiffOn_orthogonalSumMap {s : Set RealFourSpace} {f : RealFourSpace → W →L[ℝ] W'} {g : RealFourSpace → W₁ →L[ℝ] W₁'}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => orthogonalSumMap (f x) (g x)) s := by
  simp only [orthogonalSumMap_eq_inl_comp_add_inr_comp]
  exact (contDiffOn_const.clm_comp (hf.clm_comp contDiffOn_const)).add
    (contDiffOn_const.clm_comp (hg.clm_comp contDiffOn_const))

theorem isInvertible_orthogonalSumMap {f : W →L[ℝ] W'} {g : W₁ →L[ℝ] W₁'} (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (orthogonalSumMap f g).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e₁, rfl⟩ := hg
  refine ⟨ContinuousLinearEquiv.equivOfInverse (orthogonalSumMap (e : W →L[ℝ] W') (e₁ : W₁ →L[ℝ] W₁'))
    (orthogonalSumMap (e.symm : W' →L[ℝ] W) (e₁.symm : W₁' →L[ℝ] W₁)) ?_ ?_, rfl⟩
  · intro v; exact orthogonalSum_ext (e.symm_apply_apply _) (e₁.symm_apply_apply _)
  · intro v; exact orthogonalSum_ext (e.apply_symm_apply _) (e₁.apply_symm_apply _)

variable (C : BundlePairWithSymbol 𝒜 W W') (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁')

theorem orthogonalSum_isIso {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)}
    {L₁' : 𝒜.LocalFamily (W₁' →L[ℝ] W₁')} (h : C.IsIso C L L') (h₁ : C₁.IsIso C₁ L₁ L₁') :
    (C.orthogonalSum C₁).IsIso (C.orthogonalSum C₁) (fun a x => orthogonalSumMap (L a x) (L₁ a x)) (fun a x => orthogonalSumMap (L' a x) (L₁' a x)) := by
  refine ⟨⟨fun a => contDiffOn_orthogonalSumMap (h.isBundleMap_source.isSmooth a) (h₁.isBundleMap_source.isSmooth a), fun a b x hx => ?_⟩,
    ⟨fun a => contDiffOn_orthogonalSumMap (h.isBundleMap_target.isSmooth a) (h₁.isBundleMap_target.isSmooth a), fun a b x hx => ?_⟩,
    fun a x hx => ⟨isInvertible_orthogonalSumMap (h.isInvertible_apply a x hx).1 (h₁.isInvertible_apply a x hx).1,
      isInvertible_orthogonalSumMap (h.isInvertible_apply a x hx).2 (h₁.isInvertible_apply a x hx).2⟩, fun a x hx i => ?_⟩
  · show orthogonalSumMap _ _ ∘L orthogonalSumMap _ _ = orthogonalSumMap _ _ ∘L orthogonalSumMap _ _
    rw [orthogonalSumMap_comp, orthogonalSumMap_comp, h.isBundleMap_source.comp_transition_eq a b x hx, h₁.isBundleMap_source.comp_transition_eq a b x hx]
  · show orthogonalSumMap _ _ ∘L orthogonalSumMap _ _ = orthogonalSumMap _ _ ∘L orthogonalSumMap _ _
    rw [orthogonalSumMap_comp, orthogonalSumMap_comp, h.isBundleMap_target.comp_transition_eq a b x hx, h₁.isBundleMap_target.comp_transition_eq a b x hx]
  · show orthogonalSumMap _ _ ∘L orthogonalSumMap _ _ = orthogonalSumMap _ _ ∘L orthogonalSumMap _ _
    rw [orthogonalSumMap_comp, orthogonalSumMap_comp, h.comp_symbol_eq_symbol_comp a x hx i, h₁.comp_symbol_eq_symbol_comp a x hx i]
end
end OrthogonalSumSections
end MonopoleEquations
