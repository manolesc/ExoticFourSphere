import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedActionConvergentSubsequence
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale CompletedActionProperness
namespace BoundedGaugeSequences

lemma exists_forall_norm_le_of_eventuallyBounded {E : Type} [NormedAddCommGroup E] {a : ℕ → E} (h : EventuallyBounded a) : ∃ C, ∀ n, ‖a n‖ ≤ C := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  refine ⟨max B (∑ i ∈ Finset.range N, ‖a i‖), fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact (Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.2 h)).trans (le_max_right _ _)
  · exact (hN n h).trans (le_max_left _ _)

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSystem SX SY SL SA ST}

lemma eventuallyBounded_of_eventuallyBounded_action (hV : 𝒮.IsAdmissible) {k : ℕ} (hk : 7 ≤ k) {t : ℕ → ℝ} {t₀ : ℝ}
    {x : ℕ → 𝒮.configScale.CompletedLevel (k + 1)} {x₀ : 𝒮.configScale.CompletedLevel (k + 1)} {a : ℕ → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (ha : ∀ n, a n ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (ht : Tendsto t atTop (𝓝 t₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : EventuallyBounded fun n => completedAction 𝒮 k (t n) (a n) (x n)) : EventuallyBounded a := by
  have hN : ∀ j, Tendsto (fun n => 𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv (t n))) atTop
      (𝓝 (𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv t₀))) := fun j =>
    ((hV.smoothFirstOrder_covariantDeriv j).2.continuous.tendsto t₀).comp ht
  have hest := fun j => exists_norm_le_continuousExtension_add_inclusion 𝒮.algebraScale 𝒮.formScale j (𝒮.covDeriv t₀) ((hV.smoothFirstOrder_covariantDeriv j).1 t₀) (hV.levelNorm_succ_le_covariantDeriv t₀ j)
  have hbd : ∀ j, j ≤ k + 2 → EventuallyBounded fun n => 𝒮.algebraScale.inclusion (k + 2) j (a n) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, hC⟩ := exists_norm_inclusion_zero_le hV (k + 2)
      exact ⟨C, Eventually.of_forall fun n => hC _ (ha n)⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      obtain ⟨C, hC, est⟩ := hest j
      refine eventuallyBounded_of_norm_le_mul_add hC (hN j) est ?_ ?_
      · simp only [fun n => covDeriv_inclusion_eq_sub_of_mem_closure hV hk (t n) (j := j) (by omega) (ha n) (x n)]
        exact (EventuallyBounded.bilinear _ ih (EventuallyBounded.of_tendsto hx)).sub (EventuallyBounded.bilinear _ hy ih)
      · simp only [scaleInclusion_scaleInclusion 𝒮.algebraScale hj (Nat.le_succ j)]
        exact ih
  simpa [scaleInclusion_self] using hbd (k + 2) le_rfl

end BoundedGaugeSequences
open BoundedGaugeSequences

theorem scaledGaugeSystem_admissible [Fact SmoothBumpFunctionProperties] [Fact ContinuousExtensionProperties] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionIsProperAction] [Fact LevelCompletionFiniteIndex]
    [Fact AdmissibleOfProperFiniteIndex] : ScaledSystemAdmissible := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  have hF := (Fact.out : LevelCompletionFiniteIndex) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  refine ⟨⟨(Fact.out : SmoothBumpFunctionProperties).1 _, fun ξ y => hF.2.2.2.2 y ξ, ?_⟩, fun hJ => ?_⟩
  · intro z g z₀ C _ hz hC
    have hm : ∀ γ, val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := fun γ => hR.range_eq_closure ▸ mem_range_self γ
    have hact : ∀ t γ x, 𝒢.action t γ x = completedAction 𝒮 k t (val γ) x := fun t γ x => by
      rw [hR.action_eq, hR.configurationAction_eq]; rfl
    have hb := eventuallyBounded_of_eventuallyBounded_action hV hk (fun n => hm (g n)) ((continuous_fst.tendsto _).comp hz)
      ((continuous_snd.tendsto _).comp hz)
      ⟨C, Eventually.of_forall fun n => by have := hC n; rw [hact] at this; exact this⟩
    obtain ⟨B, hB⟩ := exists_forall_norm_le_of_eventuallyBounded hb
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    set MY := 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep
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
      rw [hR.map_inv]
      exact mul_le_mul_of_nonneg_left ((MS.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))) (norm_nonneg _)
    have h3 : 0 ≤ ‖MY‖ * B := mul_nonneg (norm_nonneg _) hB0
    have h4 : 0 ≤ ‖MY‖ * (‖MS‖ * B) := mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB0)
    refine ⟨‖MY‖ * (‖MS‖ * B) + ‖MY‖ * B, fun n => ⟨?_, ?_⟩⟩
    · exact ((hY _).trans (h2 n)).trans (le_add_of_nonneg_right h3)
    · exact ((hY _).trans (h1 n)).trans (le_add_of_nonneg_left h4)
  · exact (Fact.out : AdmissibleOfProperFiniteIndex) _ _ _ _ _ 𝒢 J
      ((Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR)
      ((Fact.out : LevelCompletionIsProperAction) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR)
      (fun t x => (hF.1 t x).1) hJ hR.domain_eq

instance instFactScaledSystemAdmissible
    [Fact SmoothBumpFunctionProperties] [Fact ContinuousExtensionProperties] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionIsProperAction] [Fact LevelCompletionFiniteIndex]
    [Fact AdmissibleOfProperFiniteIndex] : Fact ScaledSystemAdmissible := ⟨scaledGaugeSystem_admissible⟩

end MonopoleEquations
