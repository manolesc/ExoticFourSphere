import MonopoleEquations.ControlledCharts.ComplexPairIdentification
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FrameCarryingCovering
open MonopoleEquations MonopoleEquations.BubbleGluing

variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact FrameChangeSignEqCoframeSign]

lemma isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

lemma frameChangeDerivative_potentialFrame_of_isHolomorphicWithSignAt {u u' : ComplexTwoSpace → ℝ} {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {q : ComplexTwoSpace} (hΦ : IsHolomorphicWithSignAt Φ σ q) (hu' : IsSmoothNear u' (Φ q))
    (hu : u =ᶠ[𝓝 q] volumeFormPullback u' Φ) (hH : complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ q)) ∈ posDefComplexLinearOperators) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame (u ∘ realFourSpaceToComplexPair)) (potentialFrame (u' ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q)) True ∧
    complexStructureSign (frameChangeDerivative (potentialFrame (u ∘ realFourSpaceToComplexPair)) (potentialFrame (u' ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q)) = σ ∧
    potentialLogVolume (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) = potentialLogVolume (u' ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace q)) := by
  obtain ⟨-, hlev, -, hiff, hpotF⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential u' Φ σ q hΦ hu'
  obtain ⟨hloc, -, -, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ σ q hΦ
  obtain ⟨-, -, hinv⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ q hloc
  set A := fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) with hA
  have hφq : realMapOfComplexPairMap Φ (complexPairToRealFourSpace q) = complexPairToRealFourSpace (Φ q) := by
    show complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair (complexPairToRealFourSpace q))) = complexPairToRealFourSpace (Φ q)
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hU : (u ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 (complexPairToRealFourSpace q)] (volumeFormPullback u' Φ ∘ realFourSpaceToComplexPair) := (tendsto_realFourSpaceToComplexPair q).eventually hu
  have hL := ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq hU).self_of_nhds
  have hlevU : complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) = adjointConj A (complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ q))) := by rw [hL, hlev]
  have hHU : complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) ∈ posDefComplexLinearOperators := by rw [hL]; exact hiff.2 hH
  have hH' : complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace q)) ∈ posDefComplexLinearOperators := by rwa [hφq]
  have hinner : ∀ v w, ⟪complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace q)) (A v), A w⟫ = ⟪complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) v, w⟫ := by
    intro v w
    rw [hlevU, hφq]
    simp only [adjointConj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hJ := fderiv_complexStructure_of_isHolomorphicWithSignAt hΦ
  have hNJ : NormalizesComplexStructure A := by
    rcases hJ with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  have hdet : 0 < A.det := (Fact.out : OrthogonalComplexStructureFacts).det_pos_of_normalizesComplexStructure hinv hNJ
  have hcomp : (fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace q)) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) =
      A ∘L (fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (complexPairToRealFourSpace q) := by
    ext v; rfl
  have hpot := (Fact.out : FrameOfMetricCalculus).potentialFrame_eq_frameOfMetric
  refine ⟨?_, ?_, ?_⟩
  · rw [hpot, hpot]
    exact (Fact.out : FrameOfMetricCalculus).isOrientedOrthogonal_frameChangeDerivative (θ := fun _ => 1) (H := complexSecondDeriv (u ∘ realFourSpaceToComplexPair)) (θ' := fun _ => 1)
      (H' := complexSecondDeriv (u' ∘ realFourSpaceToComplexPair)) (φ := realMapOfComplexPairMap Φ) (x := complexPairToRealFourSpace q) A True isInvertible_one isInvertible_one hHU.1 hH'.1 hcomp
      hinner hdet (fun _ => ⟨hNJ, hHU, hH'⟩)
  · rw [hpot, hpot]
    have hsg : FrameChangeSignEqCoframeSign := Fact.out (p := FrameChangeSignEqCoframeSign)
    have hs := @hsg (fun _ => 1) (complexSecondDeriv (u ∘ realFourSpaceToComplexPair)) (fun _ => 1) (complexSecondDeriv (u' ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace q) A
      isInvertible_one isInvertible_one hHU hH' hcomp hinner
    rcases hJ with ⟨hσ, h⟩ | ⟨hσ, h⟩
    · rw [hσ]; exact hs.1 h
    · rw [hσ]; exact hs.2 h
  · have e1 : potentialLogVolume (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) = potentialLogVolume (volumeFormPullback u' Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) := by
      simp only [potentialLogVolume, potentialFrame, Frame.volumeDensity, hL, hU.self_of_nhds]
    rw [e1, hpotF hH, hφq]

theorem carriesFrameFunctionAt_potentialFrame : ∀ (u u' : ComplexTwoSpace → ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) σ p, IsHolomorphicWithSignAt Φ σ p → IsSmoothNear u' (Φ p) → u =ᶠ[𝓝 p] volumeFormPullback u' Φ →
    complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators →
    CarriesFrameFunctionAt (potentialFrame (u ∘ realFourSpaceToComplexPair)) (potentialFrame (u' ∘ realFourSpaceToComplexPair)) (potentialLogVolume (u ∘ realFourSpaceToComplexPair)) (potentialLogVolume (u' ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) σ (complexPairToRealFourSpace p) := by
  intro u u' Φ σ p hΦ hu' hu hH
  obtain ⟨hloc, hev, -, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ σ p hΦ
  obtain ⟨-, hsmR, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ p hloc
  have hct : ContinuousAt (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) := (Filter.Eventually.self_of_nhds hsmR).continuousAt
  have hΦeq : Φ = realFourSpaceToComplexPair ∘ realMapOfComplexPairMap Φ ∘ complexPairToRealFourSpace := by
    funext z
    show Φ z = realFourSpaceToComplexPair (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair (complexPairToRealFourSpace z))))
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hΦc : ContinuousAt Φ p := by
    rw [hΦeq]
    exact continuous_realFourSpaceToComplexPair.continuousAt.comp (ContinuousAt.comp (x := p) hct continuous_complexPairToRealFourSpace.continuousAt)
  have hsm' : IsSmoothNear (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) := isSmoothNear_comp_realFourSpaceToComplexPair (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])
  have hHev := (((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ _ hsm').2 hH).1
  have e2 : ∀ᶠ q in 𝓝 p, IsSmoothNear u' (Φ q) := hΦc.eventually (Filter.Eventually.eventually_nhds hu')
  have e3 : ∀ᶠ q in 𝓝 p, u =ᶠ[𝓝 q] volumeFormPullback u' Φ := hu.eventuallyEq_nhds
  have e4 : ∀ᶠ q in 𝓝 p, complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ q)) ∈ posDefComplexLinearOperators :=
    (continuous_complexPairToRealFourSpace.continuousAt.comp hΦc).eventually hHev
  refine ⟨hsmR, ?_⟩
  filter_upwards [(tendsto_realFourSpaceToComplexPair p).eventually (hev.and (e2.and (e3.and e4)))] with y ⟨h1, h2, h3, h4⟩
  have := frameChangeDerivative_potentialFrame_of_isHolomorphicWithSignAt h1 h2 h3 h4
  rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this

omit [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact FrameChangeSignEqCoframeSign] in
theorem carriesFrameFunctionAt_congr : ∀ {e e' f f' φ φ' σ x}, CarriesFrameFunctionAt e e' f f' φ σ x → φ' =ᶠ[𝓝 x] φ → CarriesFrameFunctionAt e e' f f' φ' σ x := by
  intro e e' f f' φ φ' σ x h heq
  obtain ⟨hs, hev⟩ := h
  refine ⟨?_, ?_⟩
  · unfold IsSmoothNear at *
    filter_upwards [hs, heq.eventuallyEq_nhds] with y hy hy'
    exact hy.congr_of_eventuallyEq hy'
  · filter_upwards [hev, heq.eventuallyEq_nhds] with y ⟨hL, hsg, hf⟩ hy'
    have h1 : fderiv ℝ φ' y = fderiv ℝ φ y := hy'.fderiv_eq
    have h2 : φ' y = φ y := hy'.self_of_nhds
    rw [show frameChangeDerivative e e' φ' y = frameChangeDerivative e e' φ y by simp only [frameChangeDerivative, h1, h2], h2]
    exact ⟨hL, hsg, hf⟩

omit [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact FrameChangeSignEqCoframeSign] in
theorem carriesFrameFunctionAt_trans : ∀ {e e' e'' f f' f'' φ ψ σ σ' x}, CarriesFrameFunctionAt e e' f f' φ σ x → CarriesFrameFunctionAt e' e'' f' f'' ψ σ' (φ x) →
    (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e e'' f f'' (ψ ∘ φ) (σ * σ') x := by
  intro e e' e'' f f' f'' φ ψ σ σ' x h1 h2 hinv
  obtain ⟨hs1, hev1⟩ := h1
  obtain ⟨hs2, hev2⟩ := h2
  have hc : ContinuousAt φ x := (Filter.Eventually.self_of_nhds hs1).continuousAt
  have hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ (φ y) := hc.eventually hs2
  have hB := hc.eventually hev2
  have hC := hc.eventually hinv
  refine ⟨?_, ?_⟩
  · unfold IsSmoothNear at *
    filter_upwards [hs1, hA] with y hy1 hy2
    exact hy2.comp y hy1
  · filter_upwards [hs1, hA, hB, hC, hev1] with y hy1 hy2 ⟨hL2, hsg2, hf2⟩ hinv' ⟨hL1, hsg1, hf1⟩
    have hd : fderiv ℝ (ψ ∘ φ) y = fderiv ℝ ψ (φ y) ∘L fderiv ℝ φ y :=
      fderiv_comp y (hy2.differentiableAt (by simp)) (hy1.differentiableAt (by simp))
    have hch : frameChangeDerivative e e'' (ψ ∘ φ) y = frameChangeDerivative e' e'' ψ (φ y) ∘L frameChangeDerivative e e' φ y := by
      ext1 v
      simp only [frameChangeDerivative, hd, Frame.coframe, Function.comp_apply, ContinuousLinearMap.comp_apply,
        hinv'.self_apply_inverse]
    rw [hch]
    refine ⟨(Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_comp hL2 hL1, ?_, ?_⟩
    · rw [(Fact.out : OrthogonalComplexStructureFacts).complexStructureSign_comp hL2 hL1, hsg2, hsg1, mul_comm]
    · rw [hf1, hf2]; rfl

omit [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact FrameChangeSignEqCoframeSign] in
theorem carriesFrameFunctionAt_symm : ∀ {e e' f f' φ ψ σ x}, CarriesFrameFunctionAt e e' f f' φ σ x → IsSmoothNear ψ (φ x) → ψ (φ x) = x →
    (∀ᶠ y in 𝓝 (φ x), φ (ψ y) = y) → (∀ᶠ y in 𝓝 x, (e y).IsInvertible) →
    (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e' e f' f ψ σ (φ x) := by
  intro e e' f f' φ ψ σ x h hψ hψx hid hinv hinv'
  obtain ⟨hs, hev⟩ := h
  have hc : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by
    have := (Filter.Eventually.self_of_nhds hψ).continuousAt.tendsto
    rwa [hψx] at this
  refine ⟨hψ, ?_⟩
  have hψ' : ∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ ψ y := hψ
  have hs' : ∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ φ (ψ y) := hc.eventually hs
  filter_upwards [hψ', hs', hc.eventually hev, hc.eventually hinv, hinv', hid.eventually_nhds, hid]
    with y hy1 hy2 ⟨hL, hsg, hf⟩ hi hi' hid' hidy
  set O := frameChangeDerivative e e' φ (ψ y) with hO
  have hd : ∀ w, fderiv ℝ φ (ψ y) (fderiv ℝ ψ y w) = w := by
    have h1 : fderiv ℝ (φ ∘ ψ) y = fderiv ℝ φ (ψ y) ∘L fderiv ℝ ψ y :=
      fderiv_comp y (hy2.differentiableAt (by simp)) (hy1.differentiableAt (by simp))
    have h2 : fderiv ℝ (φ ∘ ψ) y = fderiv ℝ id y := Filter.EventuallyEq.fderiv_eq hid'
    rw [fderiv_id, h1] at h2
    intro w
    have := congrArg (fun T => T w) h2
    simpa using this
  have hOR : O ∘L frameChangeDerivative e' e ψ y = 1 := by
    ext1 v
    simp only [hO, frameChangeDerivative, Frame.coframe, ContinuousLinearMap.comp_apply, hi.self_apply_inverse, hd, hidy,
      hi'.inverse_apply_self]
    rfl
  obtain ⟨hOi, hLi⟩ := (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_inverse hL
  have hR : frameChangeDerivative e' e ψ y = O.inverse := by
    calc frameChangeDerivative e' e ψ y = (O.inverse ∘L O) ∘L frameChangeDerivative e' e ψ y := by
          rw [hOi.inverse_comp_self, ContinuousLinearMap.id_comp]
      _ = O.inverse ∘L (O ∘L frameChangeDerivative e' e ψ y) := by rw [ContinuousLinearMap.comp_assoc]
      _ = O.inverse := by rw [hOR]; rfl
  rw [hR]
  refine ⟨hLi, ?_, ?_⟩
  · have hm := (Fact.out : OrthogonalComplexStructureFacts).complexStructureSign_comp hL hLi
    rw [hOi.self_comp_inverse] at hm
    have h1 : complexStructureSign (ContinuousLinearMap.id ℝ RealFourSpace) = 1 := complexStructureSign_one
    rw [h1] at hm
    rw [← hsg]
    rcases (Fact.out : OrthogonalComplexStructureFacts).commute_or_anticommute_complexStructure hL with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hm ⊢ <;> linarith
  · rw [hf, hidy]

end MonopoleEquations.FrameCarryingCovering

namespace MonopoleEquations.BubbleGluing

theorem carriesFrameFunctionProperties_holds [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus]
    [Fact FrameChangeSignEqCoframeSign] : CarriesFrameFunctionProperties :=
  ⟨FrameCarryingCovering.carriesFrameFunctionAt_potentialFrame, FrameCarryingCovering.carriesFrameFunctionAt_trans, FrameCarryingCovering.carriesFrameFunctionAt_symm, FrameCarryingCovering.carriesFrameFunctionAt_congr⟩

instance instFactCarriesFrameFunctionProperties
    [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact FrameChangeSignEqCoframeSign] :
    Fact CarriesFrameFunctionProperties := ⟨carriesFrameFunctionProperties_holds⟩

end MonopoleEquations.BubbleGluing
