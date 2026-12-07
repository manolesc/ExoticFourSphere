import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeModelGluing
open BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (p : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace p) = p := by
  ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

variable [Fact OrthogonalComplexStructureFacts]

theorem contDiff_realFourSpaceToComplexPair : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  obtain ⟨L, -, hL⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← hL]; exact L.symm.contDiff

theorem eventually_comp_realFourSpaceToComplexPair {P : ComplexTwoSpace → Prop} {p : ComplexTwoSpace} (h : ∀ᶠ q in 𝓝 p, P q) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), P (realFourSpaceToComplexPair y) := by
  have := contDiff_realFourSpaceToComplexPair.continuous.tendsto (complexPairToRealFourSpace p)
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  exact this.eventually h

theorem isSmoothNear_comp_realFourSpaceToComplexPair {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ComplexTwoSpace → A} {y : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair y)) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) y :=
  ((contDiff_realFourSpaceToComplexPair.continuous.tendsto y).eventually h).mono fun y' hy' =>
    hy'.comp y' contDiff_realFourSpaceToComplexPair.contDiffAt

theorem complexStructureCLM_apply (v : RealFourSpace) : complexStructureCLM v = complexStructure v := rfl

theorem complexLinearPart_apply_complexStructure (T : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) : complexLinearPart T (complexStructure v) = complexStructure (complexLinearPart T v) := by
  have hJJ : ∀ v, complexStructureCLM (complexStructureCLM v) = -v := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure
  simp only [complexLinearPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ← complexStructureCLM_apply, hJJ, map_neg, map_smul, map_sub]
  module

theorem isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

theorem complexStructureSign_eq_one_of_comp_eq {O K G : RealFourSpace →L[ℝ] RealFourSpace} (hO : IsOrientedOrthogonalNormalizingIf O True) (hK : K.IsInvertible)
    (hKJ : ∀ v, K (complexStructure v) = complexStructure (K v)) (hGJ : ∀ v, G (complexStructure v) = complexStructure (G v)) (hKO : K ∘L O = G) :
    complexStructureSign O = 1 := by
  have hOJ : ∀ v, O (complexStructure v) = complexStructure (O v) := by
    intro v
    apply hK.injective
    have h1 := congrArg (fun M : RealFourSpace →L[ℝ] RealFourSpace => M (complexStructure v)) hKO
    have h2 := congrArg (fun M : RealFourSpace →L[ℝ] RealFourSpace => M v) hKO
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, hKJ, h2, hGJ]
  rcases (Fact.out : OrthogonalComplexStructureFacts).commute_or_anticommute_complexStructure hO with h | h
  · exact h.1
  · exfalso
    obtain ⟨-, h⟩ := h
    have h3 : complexStructure (O (EuclideanSpace.single 0 1)) = 0 := by
      have h5 := (hOJ (EuclideanSpace.single 0 1)).symm.trans (h _)
      have h6 : (2 : ℝ) • complexStructure (O (EuclideanSpace.single 0 1)) = 0 := by
        rw [two_smul]; nth_rewrite 1 [h5]; simp
      exact (smul_eq_zero.mp h6).resolve_left two_ne_zero
    have h4 : ‖(EuclideanSpace.single 0 1 : RealFourSpace)‖ = 0 := by
      rw [← hO.1, ← (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure, h3, norm_zero]
    simp at h4

theorem carriesFrameFunctionAt_congr_target {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {sg : ℝ} {x : RealFourSpace}
    (h : CarriesFrameFunctionAt e e' f f' φ sg x) (h' : ∀ᶠ y in 𝓝 x, e'' (φ y) = e' (φ y) ∧ f'' (φ y) = f' (φ y)) :
    CarriesFrameFunctionAt e e'' f f'' φ sg x := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, h'] with y hy hy'
  have hc : frameChangeDerivative e e'' φ y = frameChangeDerivative e e' φ y := by
    simp only [frameChangeDerivative, Frame.coframe, hy'.1]
  rw [hc, hy'.2]
  exact hy

end MonopoleEquations.TubeModelGluing
