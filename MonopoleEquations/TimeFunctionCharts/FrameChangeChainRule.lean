import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations.FrameChangeChainRule
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma frameChangeDerivative_comp {e e' e'' : Frame} {φ ψ : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hφ : ContDiffAt ℝ ∞ φ y)
    (hψ : ContDiffAt ℝ ∞ ψ (φ y)) (hi : (e' (φ y)).IsInvertible) :
    frameChangeDerivative e e'' (ψ ∘ φ) y = frameChangeDerivative e' e'' ψ (φ y) ∘L frameChangeDerivative e e' φ y := by
  have hd : fderiv ℝ (ψ ∘ φ) y = fderiv ℝ ψ (φ y) ∘L fderiv ℝ φ y :=
    fderiv_comp y (hψ.differentiableAt (by simp)) (hφ.differentiableAt (by simp))
  ext1 v
  simp only [frameChangeDerivative, hd, Frame.coframe, Function.comp_apply, ContinuousLinearMap.comp_apply,
    hi.self_apply_inverse]

end MonopoleEquations.FrameChangeChainRule

namespace MonopoleEquations.BubbleGluing

theorem carriesFrameFunctionCancelRight_holds [Fact OrthogonalComplexStructureFacts] : CarriesFrameFunctionCancelRight := by
  intro e e' e'' f f' f'' φ ψ x h1 h2 hφ hinv
  obtain ⟨-, hev1⟩ := h1
  obtain ⟨hs2, hev2⟩ := h2
  have hc : ContinuousAt φ x := (Filter.Eventually.self_of_nhds hφ).continuousAt
  refine ⟨hφ, ?_⟩
  have hφ' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y := hφ
  filter_upwards [hφ', hc.eventually hs2, hc.eventually hev2, hc.eventually hinv, hev1]
    with y hy1 hy2 ⟨hLB, hsgB, hfB⟩ hi ⟨hLA, hsgA, hfA⟩
  have hA := FrameChangeChainRule.frameChangeDerivative_comp (e := e) (e'' := e'') hy1 hy2 hi
  obtain ⟨hBi, hLi⟩ := (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_inverse hLB
  have hC : frameChangeDerivative e e' φ y = (frameChangeDerivative e' e'' ψ (φ y)).inverse ∘L frameChangeDerivative e e'' (ψ ∘ φ) y := by
    rw [hA, ← ContinuousLinearMap.comp_assoc, hBi.inverse_comp_self, ContinuousLinearMap.id_comp]
  have hLC : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e' φ y) True := by
    rw [hC]
    exact (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_comp hLi hLA
  refine ⟨hLC, ?_, ?_⟩
  · have hm := (Fact.out : OrthogonalComplexStructureFacts).complexStructureSign_comp hLB hLC
    rw [← hA, hsgA, hsgB] at hm
    linarith
  · rw [hfA, hfB]; rfl

instance instFactCarriesFrameFunctionCancelRight [Fact OrthogonalComplexStructureFacts] : Fact CarriesFrameFunctionCancelRight := ⟨carriesFrameFunctionCancelRight_holds⟩

end MonopoleEquations.BubbleGluing
