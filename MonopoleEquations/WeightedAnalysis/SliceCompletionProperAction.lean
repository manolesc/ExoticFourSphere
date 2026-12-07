import MonopoleEquations.WeightedAnalysis.ProperCompletedGaugeAction
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open ProperGaugeAction

theorem sliceCompletionProperAction_of_approximableIsClosedIdeal [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] : SliceCompletionProperAction := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR z g z₀ y hz hy
  have hm : ∀ γ, val γ ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := fun γ => hR.range_eq_closure ▸ mem_range_self γ
  have hact : ∀ t γ x, 𝒢.action t γ x = completedAction 𝒮 k t (val γ) x := fun t γ x => by
    rw [hR.action_eq, hR.configurationAction_eq]; rfl
  simp only [hact] at hy
  obtain ⟨φ, a₀, hφ, ha⟩ := exists_tendsto_subseq_of_tendsto_completedAction hV hk (fun n => hm (g n)) ((continuous_fst.tendsto _).comp hz)
    ((continuous_snd.tendsto _).comp hz) hy
  have h0 : a₀ ∈ range val := by
    rw [hR.range_eq_closure]
    exact isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n => hm _)
  obtain ⟨g₀, rfl⟩ := h0
  have h1 : Tendsto (fun n => val (g₀⁻¹ * g (φ n))) atTop (𝓝 (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one)) := by
    rw [← hR.map_one, ← inv_mul_cancel g₀]
    simp only [hR.map_mul]
    exact ((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul (val g₀⁻¹)).continuous.tendsto _).comp ha
  obtain ⟨ψ, hψ, hψ'⟩ := exists_log_of_mem_closure_gaugeGroup hV (m := k + 2) (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually hψ')
  refine ⟨fun n => φ (n + N), g₀, fun n => ψ (val (g₀⁻¹ * g (φ (n + N)))),
    fun a b h => hφ (Nat.add_lt_add_right h N),
    (hψ.comp h1).comp (tendsto_add_atTop_nat N), fun n => ?_⟩
  have : 𝒢.expMap (ψ (val (g₀⁻¹ * g (φ (n + N))))) = g₀⁻¹ * g (φ (n + N)) := by
    apply hR.injective
    rw [hR.val_expMap]
    exact hN (n + N) (by omega) (hm _)
  simp only [this, mul_inv_cancel_left]

instance instFactSliceCompletionProperAction [Fact ContinuousExtensionProperties] [Fact InclusionProperties]
    [Fact ApproximableIsClosedIdeal] : Fact SliceCompletionProperAction := ⟨sliceCompletionProperAction_of_approximableIsClosedIdeal⟩

end MonopoleEquations
