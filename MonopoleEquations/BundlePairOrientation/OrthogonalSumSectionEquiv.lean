import MonopoleEquations.BundlePairOrientation.OrthogonalSum
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalSumSections

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem fst_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily (OrthogonalSum W W₁)} (hu : u ∈ (κ.orthogonalSum κ₁).smoothSections) :
    (fun a x => (u a x).fst) ∈ κ.smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  refine ⟨⟨fun a => (orthogonalSumFst W W₁).contDiff.comp_contDiffOn (hs a), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · show (u a x).fst = _; rw [hsec a b x hx]; rfl
  · show (u a x).fst = 0; rw [hj a x hx]; rfl

theorem snd_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily (OrthogonalSum W W₁)} (hu : u ∈ (κ.orthogonalSum κ₁).smoothSections) :
    (fun a x => (u a x).snd) ∈ κ₁.smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  refine ⟨⟨fun a => (orthogonalSumSnd W W₁).contDiff.comp_contDiffOn (hs a), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · show (u a x).snd = _; rw [hsec a b x hx]; rfl
  · show (u a x).snd = 0; rw [hj a x hx]; rfl

theorem pair_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W₁} (hu : u ∈ κ.smoothSections)
    (hv : v ∈ κ₁.smoothSections) : (fun a x => WithLp.toLp 2 (u a x, v a x)) ∈ (κ.orthogonalSum κ₁).smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  obtain ⟨⟨hs₁, hsec₁⟩, hj₁⟩ := hv
  refine ⟨⟨fun a => (WithLp.prodContinuousLinearEquiv 2 ℝ W W₁).symm.contDiff.comp_contDiffOn
    ((hs a).prodMk (hs₁ a)), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · exact orthogonalSum_ext (hsec a b x hx) (hsec₁ a b x hx)
  · exact orthogonalSum_ext (hj a x hx) (hj₁ a x hx)

def sectionsEquivProd (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) : (κ.orthogonalSum κ₁).smoothSections ≃ₗ[ℝ] κ.smoothSections × κ₁.smoothSections where
  toFun u := (⟨_, fst_mem_smoothSections u.2⟩, ⟨_, snd_mem_smoothSections u.2⟩)
  invFun p := ⟨_, pair_mem_smoothSections p.1.2 p.2.2⟩
  map_add' u v := rfl
  map_smul' c u := rfl
  left_inv u := rfl
  right_inv p := rfl

theorem sectionsEquivProd_fst (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (u : (κ.orthogonalSum κ₁).smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (sectionsEquivProd κ κ₁ u).1.1 a x = (u.1 a x).fst := rfl
theorem sectionsEquivProd_snd (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (u : (κ.orthogonalSum κ₁).smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (sectionsEquivProd κ κ₁ u).2.1 a x = (u.1 a x).snd := rfl
theorem sectionsEquivProd_symm_apply_val (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (p : κ.smoothSections × κ₁.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    ((sectionsEquivProd κ κ₁).symm p).1 a x = WithLp.toLp 2 (p.1.1 a x, p.2.1 a x) := rfl

def sumMap {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {κ' : TransitionCocycle 𝒜 W'} {κ₁' : TransitionCocycle 𝒜 W₁'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (P₁ : κ₁.smoothSections →ₗ[ℝ] κ₁'.smoothSections) : (κ.orthogonalSum κ₁).smoothSections →ₗ[ℝ] (κ'.orthogonalSum κ₁').smoothSections :=
  (sectionsEquivProd κ' κ₁').symm.toLinearMap ∘ₗ P.prodMap P₁ ∘ₗ (sectionsEquivProd κ κ₁).toLinearMap

theorem directionalDeriv_fst (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → OrthogonalSum W W₁} (hf : ContDiffOn ℝ ∞ f U)
    (i : Fin 4) {x : RealFourSpace} (hx : x ∈ U) : e.directionalDeriv i (fun y => (f y).fst) x = (e.directionalDeriv i f x).fst := by
  have hd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  unfold Frame.directionalDeriv
  have : (fun y => (f y).fst) = (orthogonalSumFst W W₁) ∘ f := rfl
  rw [this, fderiv_comp x (orthogonalSumFst W W₁).differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

theorem directionalDeriv_snd (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → OrthogonalSum W W₁} (hf : ContDiffOn ℝ ∞ f U)
    (i : Fin 4) {x : RealFourSpace} (hx : x ∈ U) : e.directionalDeriv i (fun y => (f y).snd) x = (e.directionalDeriv i f x).snd := by
  have hd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  unfold Frame.directionalDeriv
  have : (fun y => (f y).snd) = (orthogonalSumSnd W W₁) ∘ f := rfl
  rw [this, fderiv_comp x (orthogonalSumSnd W W₁).differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

theorem isFirstOrderWithSymbol_sumMap (G : OrthonormalFrameMetric 𝒜) (C : BundlePairWithSymbol 𝒜 W W') (C₁ : BundlePairWithSymbol 𝒜 W₁ W₁') {P : C.sourceCocycle.smoothSections →ₗ[ℝ] C.targetCocycle.smoothSections}
    {P₁ : C₁.sourceCocycle.smoothSections →ₗ[ℝ] C₁.targetCocycle.smoothSections} (hP : IsFirstOrderWithSymbol G C.symbol P) (hP₁ : IsFirstOrderWithSymbol G C₁.symbol P₁) :
    IsFirstOrderWithSymbol G (C.orthogonalSum C₁).symbol (sumMap P P₁) := by
  obtain ⟨B, hB, hPB⟩ := hP
  obtain ⟨B₁, hB₁, hPB₁⟩ := hP₁
  refine ⟨fun a x => orthogonalSumMap (B a x) (B₁ a x), fun a => contDiffOn_orthogonalSumMap (hB a) (hB₁ a), fun u a x hx => ?_⟩
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hs := u.2.1.1 a
  apply orthogonalSum_ext
  · show (P (sectionsEquivProd _ _ u).1).1 a x = _
    rw [hPB _ a x hx, add_fst, fst_sum]
    simp only [sectionsEquivProd_fst]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (C.symbol i) (directionalDeriv_fst (G.frame a) hU hs i hx)
  · show (P₁ (sectionsEquivProd _ _ u).2).1 a x = _
    rw [hPB₁ _ a x hx, add_snd, snd_sum]
    simp only [sectionsEquivProd_snd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (C₁.symbol i) (directionalDeriv_snd (G.frame a) hU hs i hx)

theorem isPointwiseMultiplication_prodCongr {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)}
    {a : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections} {a₁ : κ₁.smoothSections ≃ₗ[ℝ] κ₁.smoothSections} (ha : IsPointwiseMultiplication a.toLinearMap L)
    (ha₁ : IsPointwiseMultiplication a₁.toLinearMap L₁) :
    IsPointwiseMultiplication ((sectionsEquivProd κ κ₁).symm.symm.trans ((a.prodCongr a₁).trans (sectionsEquivProd κ κ₁).symm)).toLinearMap
      (fun b x => orthogonalSumMap (L b x) (L₁ b x)) := by
  intro u b x hx
  exact orthogonalSum_ext (ha (sectionsEquivProd κ κ₁ u).1 b x hx) (ha₁ (sectionsEquivProd κ κ₁ u).2 b x hx)
end
end OrthogonalSumSections
end MonopoleEquations
