import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.ProperCompletedGaugeAction
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale ProperGaugeAction
namespace EventuallyBoundedSequence

lemma exists_forall_norm_le_of_isEventuallyBounded {E : Type} [NormedAddCommGroup E] {a : ℕ → E} (h : IsEventuallyBounded a) : ∃ C, ∀ n, ‖a n‖ ≤ C := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  refine ⟨max B (∑ i ∈ Finset.range N, ‖a i‖), fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact (Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.2 h)).trans (le_max_right _ _)
  · exact (hN n h).trans (le_max_left _ _)

end EventuallyBoundedSequence
open EventuallyBoundedSequence

theorem sliceCompletionAdmissible_holds [Fact SmoothBumpFunctionProperties] [Fact ContinuousExtensionProperties] [Fact SliceCompletionGlobalAxioms] [Fact SliceCompletionProperAction] [Fact SliceCompletionFiniteIndex]
    [Fact AdmissibleOfProperFiniteIndex] : SliceCompletionAdmissible := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  have hF := (Fact.out : SliceCompletionFiniteIndex) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR
  refine ⟨⟨(Fact.out : SmoothBumpFunctionProperties).1 _, fun ξ y => hF.2.2.2.2 y ξ, ?_⟩, fun hJ => ?_⟩
  · intro z g z₀ C _ hz hC
    have hm : ∀ γ, val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := fun γ => hR.range_eq_closure ▸ mem_range_self γ
    have hact : ∀ t γ x, 𝒢.action t γ x = completedAction 𝒮 k t (val γ) x := fun t γ x => by
      rw [hR.action_eq, hR.configurationAction_eq]; rfl
    have hb := isEventuallyBounded_of_completedAction hV hk (fun n => hm (g n)) ((continuous_fst.tendsto _).comp hz)
      (IsEventuallyBounded.of_tendsto ((continuous_snd.tendsto _).comp hz))
      ⟨C, Eventually.of_forall fun n => by have := hC n; rw [hact] at this; exact this⟩
    obtain ⟨B, hB⟩ := exists_forall_norm_le_of_isEventuallyBounded hb
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    set MY := 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction
    set MS := 𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star
    have hY : ∀ γ, ‖(𝒢.equationAction γ : 𝒮.equationScale.CompletedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k)‖ ≤ ‖MY‖ * ‖val γ‖ := fun γ => by
      have : (𝒢.equationAction γ : 𝒮.equationScale.CompletedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k) = MY (val γ) := by
        ext y
        exact hR.equationAction_eq γ y
      rw [this]
      exact MY.le_opNorm _
    have h1 : ∀ n, ‖MY‖ * ‖val (g n)‖ ≤ ‖MY‖ * B := fun n =>
      mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
    have h2 : ∀ n, ‖MY‖ * ‖val (g n)⁻¹‖ ≤ ‖MY‖ * (‖MS‖ * B) := fun n => by
      rw [hR.val_inv]
      exact mul_le_mul_of_nonneg_left ((MS.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))) (norm_nonneg _)
    have h3 : 0 ≤ ‖MY‖ * B := mul_nonneg (norm_nonneg _) hB0
    have h4 : 0 ≤ ‖MY‖ * (‖MS‖ * B) := mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB0)
    refine ⟨‖MY‖ * (‖MS‖ * B) + ‖MY‖ * B, fun n => ⟨?_, ?_⟩⟩
    · exact ((hY _).trans (h2 n)).trans (le_add_of_nonneg_right h3)
    · exact ((hY _).trans (h1 n)).trans (le_add_of_nonneg_left h4)
  · exact (Fact.out : AdmissibleOfProperFiniteIndex) _ _ _ _ _ 𝒢 J
      ((Fact.out : SliceCompletionGlobalAxioms) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR)
      ((Fact.out : SliceCompletionProperAction) SX SY SL SW SA ST 𝒮 hV k hk J G 𝒢 val hR)
      (fun t x => (hF.1 t x).1) hJ hR.domain_eq

instance instFactSliceCompletionAdmissible
    [Fact SmoothBumpFunctionProperties] [Fact ContinuousExtensionProperties] [Fact SliceCompletionGlobalAxioms] [Fact SliceCompletionProperAction] [Fact SliceCompletionFiniteIndex]
    [Fact AdmissibleOfProperFiniteIndex] : Fact SliceCompletionAdmissible := ⟨sliceCompletionAdmissible_holds⟩

end MonopoleEquations
