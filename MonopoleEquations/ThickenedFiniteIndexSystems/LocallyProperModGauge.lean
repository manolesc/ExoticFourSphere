import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeSliceExistence
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

theorem locallyProperModGauge [Fact FiniteIndexParametrixCriterion] : LocallyProperModGauge := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hW z₀ hz₀ N₀ hN₀
  obtain ⟨t₀, x₀⟩ := z₀
  set δ₀ := 𝒢.gaugeFixing t₀ x₀ with hδ₀
  let f : ℝ × X → Y := fun z => 𝒢.fieldEquation z.1 z.2
  have hfc : ContDiffAt ℝ ∞ f (t₀, x₀) := hW.contDiffOn_fieldEquation.contDiffAt (hW.isOpen_invariant_domain.1.mem_nhds hz₀)
  set D := fderiv ℝ f (t₀, x₀) with hD_def
  have hD : HasStrictFDerivAt f D (t₀, x₀) := hfc.hasStrictFDerivAt (by simp)
  have hA : ∀ h, 𝒢.linearizedEquation t₀ x₀ h = D (0, h) := by
    have hg : HasFDerivAt (fun x : X => ((t₀, x) : ℝ × X))
        ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) x₀ :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x₀)
    have hc := hD.hasFDerivAt.comp x₀ hg
    have : 𝒢.linearizedEquation t₀ x₀ = D.comp ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) := hc.fderiv
    intro h; rw [this]; simp
  have hT : IsFiniteIndex ((𝒢.linearizedEquation t₀ x₀).prod δ₀) := hW.isFiniteIndex_deformationOperator t₀ x₀ hz₀
  obtain ⟨ρ₂, hρ₂, hprop⟩ := GaugeSliceExistence.exists_subseq_tendsto_on_kernel_of_isFiniteIndex f (t₀, x₀) D hD (𝒢.linearizedEquation t₀ x₀) hA δ₀ hT
  have hNΩ : N₀ ∩ 𝒢.domain ∈ 𝓝 ((t₀, x₀) : ℝ × X) := inter_mem hN₀ (hW.isOpen_invariant_domain.1.mem_nhds hz₀)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hNΩ
  set ρ := min (ε / 2) ρ₂ with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) hρ₂
  have hcb : Metric.closedBall ((t₀, x₀) : ℝ × X) ρ ⊆ N₀ ∩ 𝒢.domain := fun z hz =>
    hεsub (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hz)
  obtain ⟨N', hN', hslice⟩ := GaugeSliceExistence.exists_action_mem_closedBall_gaugeFixing_eq_zero 𝒢 hW (t₀, x₀) hz₀ ρ hρ
  refine ⟨interior N' ∩ Metric.ball (t₀, x₀) ε,
    {z | z ∈ Metric.closedBall ((t₀, x₀) : ℝ × X) ρ ∧ δ₀ (z.2 - x₀) = 0}, 2,
    isOpen_interior.inter Metric.isOpen_ball,
    ⟨mem_interior_iff_mem_nhds.2 hN', Metric.mem_ball_self hε⟩,
    fun z hz => hεsub hz.2, ?_, fun z hz => hcb hz.1, ?_, ?_, ?_⟩
  · exact Metric.isClosed_closedBall.inter
      (isClosed_eq (δ₀.continuous.comp (continuous_snd.sub continuous_const)) continuous_const)
  · intro z hz
    obtain ⟨g, hg1, hg2, hg3⟩ := hslice z (interior_subset hz.1)
    exact ⟨g, ⟨hg1, hg2⟩, hg3⟩
  · exact ⟨ρ, hρ, fun z hz hδ => ⟨hz, hδ⟩⟩
  · intro z y hz hy
    exact hprop z y (fun n => ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) (hz n).1,
      (hz n).2⟩) hy

instance instFactLocallyProperModGauge [Fact FiniteIndexParametrixCriterion] : Fact LocallyProperModGauge := ⟨locallyProperModGauge⟩

end MonopoleEquations
