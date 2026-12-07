import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameCarryingCovering

theorem frameChangeDerivative_comp {e e' e'' : Frame} {φ φ' : RealFourSpace → RealFourSpace} {y : RealFourSpace}
    (hφ : DifferentiableAt ℝ φ y) (hφ' : DifferentiableAt ℝ φ' (φ y)) (he : (e' (φ y)).IsInvertible) :
    frameChangeDerivative e e'' (φ' ∘ φ) y = frameChangeDerivative e' e'' φ' (φ y) ∘L frameChangeDerivative e e' φ y := by
  obtain ⟨M, hM⟩ := he
  have hid : e' (φ y) ∘L e'.coframe (φ y) = ContinuousLinearMap.id ℝ RealFourSpace := by
    simp only [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]
    ext v; simp
  simp only [frameChangeDerivative, fderiv_comp y hφ' hφ, Function.comp_apply]
  ext v
  have := congrArg (fun L => L ((fderiv ℝ φ y) (e y v))) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
  rw [this]

theorem carriesFrameFunctionAt_comp [Fact OrthogonalComplexStructureFacts] {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ φ' : RealFourSpace → RealFourSpace} {sg sg' : ℝ} {x : RealFourSpace}
    (hinv : ∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) (h1 : CarriesFrameFunctionAt e e' f f' φ sg x)
    (h2 : CarriesFrameFunctionAt e' e'' f' f'' φ' sg' (φ x)) : CarriesFrameFunctionAt e e'' f f'' (φ' ∘ φ) (sg * sg') x := by
  have A : OrthogonalComplexStructureFacts := Fact.out
  obtain ⟨hs1, hc1⟩ := h1
  obtain ⟨hs2, hc2⟩ := h2
  have hcont : ContinuousAt φ x := (hs1.self_of_nhds).continuousAt
  have ht : Tendsto φ (𝓝 x) (𝓝 (φ x)) := hcont
  have hs2' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ' (φ y) := ht.eventually hs2
  have hc2' := ht.eventually hc2
  have hinv' := ht.eventually hinv
  constructor
  · filter_upwards [hs1, hs2'] with y h1 h2 using h2.comp y h1
  · filter_upwards [hs1, hs2', hc1, hc2', hinv'] with y h1 h2 h3 h4 h5
    have hd1 : DifferentiableAt ℝ φ y := h1.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ φ' (φ y) := h2.differentiableAt (by simp)
    rw [frameChangeDerivative_comp hd1 hd2 h5]
    refine ⟨A.isOrientedOrthogonalNormalizingIf_comp h4.1 h3.1, ?_, ?_⟩
    · rw [A.complexStructureSign_comp h4.1 h3.1, h4.2.1, h3.2.1, mul_comm]
    · rw [h3.2.2, h4.2.2]; rfl

theorem frameRelatedGerms_of_carriesFrameFunctionAt {X : Type} [TopologicalSpace X] (Ω : Set X) {p p' : RealFourSpace → X} {e e' : ℝ → Frame}
    {f f' : ℝ → RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace}
    (hc : ∀ s, ∃ sg, CarriesFrameFunctionAt (e s) (e' s) (f s) (f' s) φ sg x) (hp : p' ∘ φ =ᶠ[𝓝 x] p) :
    FrameRelatedGerms Ω p p' e e' x (φ x) ∧ ∀ s, f s x = f' s (φ x) := by
  refine ⟨⟨φ, rfl, (hc 0).choose_spec.1, hp, fun s => ?_⟩, fun s => ?_⟩
  · obtain ⟨sg, _, h⟩ := hc s
    obtain ⟨h1, h2, _⟩ := h.self_of_nhds.1
    exact ⟨h1, h2, fun _ => h.self_of_nhds.1.2.2 trivial⟩
  · obtain ⟨sg, _, h⟩ := hc s
    exact h.self_of_nhds.2.2

theorem isOrientedOrthogonalNormalizingIf_of_imp {O : RealFourSpace →L[ℝ] RealFourSpace} {p q : Prop} (h : IsOrientedOrthogonalNormalizingIf O p) (hqp : q → p) : IsOrientedOrthogonalNormalizingIf O q :=
  ⟨h.1, h.2.1, fun hq => h.2.2 (hqp hq)⟩

theorem scaledComplexGradient_add_const (e : Frame) (c : ℝ) (f : RealFourSpace → ℝ) (k : ℝ) :
    e.scaledComplexGradient c (fun y => f y + k) = e.scaledComplexGradient c f := by
  funext x
  simp only [Frame.scaledComplexGradient, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, fderiv_add_const, Pi.zero_apply, zero_apply]

theorem isApproxParallelComplexStructureAt_add_const_iff (e : Frame) (f : RealFourSpace → ℝ) (k ε : ℝ) (x : RealFourSpace) : e.IsApproxParallelComplexStructureAt (fun y => f y + k) ε x ↔ e.IsApproxParallelComplexStructureAt f ε x := by
  simp only [Frame.IsApproxParallelComplexStructureAt, scaledComplexGradient_add_const]

theorem isApproxParallelComplexStructureAt_mono (e : Frame) (f : RealFourSpace → ℝ) (ε ε' : ℝ) (x : RealFourSpace) (h : ε ≤ ε') (hk : e.IsApproxParallelComplexStructureAt f ε x) : e.IsApproxParallelComplexStructureAt f ε' x :=
  ⟨hk.1.trans h, hk.2.1.trans h, hk.2.2.trans h⟩

end FrameCarryingCovering

theorem frameCarryingLaws_holds [Fact OrthogonalComplexStructureFacts] : FrameCarryingLaws where
  carries_comp := FrameCarryingCovering.carriesFrameFunctionAt_comp
  link_of_carries := by
    intro X _ Ω p p' e e' f f' φ x hc hp
    exact FrameCarryingCovering.frameRelatedGerms_of_carriesFrameFunctionAt Ω hc hp
  linearCondition_of_imp := FrameCarryingCovering.isOrientedOrthogonalNormalizingIf_of_imp
  isApproxParallelComplexStructureAt_add_const_iff := FrameCarryingCovering.isApproxParallelComplexStructureAt_add_const_iff
  isApproxParallelComplexStructureAt_mono := FrameCarryingCovering.isApproxParallelComplexStructureAt_mono

instance instFactFrameCarryingLaws [Fact OrthogonalComplexStructureFacts] : Fact FrameCarryingLaws := ⟨frameCarryingLaws_holds⟩

end MonopoleEquations
