import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizedGaugeFixing

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {G : Type} [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))

theorem equation_zero_eq_zero_of_smooth_equation_zero (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (hf : 𝒮.constantTerm 0 = 0) : 𝒢.fieldEquation 0 0 = 0 := by
  rw [hR.fieldEquation_eq]; simp [hf]

theorem gaugeFixing_comp_infinitesimalAction_eq_extension [Fact LevelCompletionExtendsSmoothData] [Fact ContinuousExtensionProperties] (hv : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) :
    𝒢.gaugeFixing 0 0 ∘L 𝒢.infinitesimalAction 0 0 = 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale (7 + 2) 7 (𝒮.sliceOperator 0 0 ∘ₗ 𝒮.infinitesimalAction 0 0) := by
  obtain ⟨-, hbd, -, hbδ, hd, -, hδ⟩ :=
    ((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ 𝒮 hv 7 le_rfl univ G 𝒢 val hR).2.2.2.2 0 0
  have h0 : (0 : 𝒮.configScale.CompletedLevel (7 + 1)) = 𝒮.configScale.toCompletedLevel (7 + 1) 0 := (map_zero _).symm
  rw [h0, hd, hδ]
  exact ((((Fact.out : ContinuousExtensionProperties) SL 𝒮.infinitesimalScale SX 𝒮.configScale (7 + 2) (7 + 1)).2.2.2.2.2.2.2.2.2.2.2
    SL 𝒮.infinitesimalScale 7).1 _ _ hbd hbδ).2.symm

theorem finiteIndex_gaugeFixing_comp_infinitesimalAction [Fact LevelCompletionExtendsSmoothData] [Fact ContinuousExtensionProperties] (hv : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) :
    IsFiniteIndex (𝒢.gaugeFixing 0 0 ∘L 𝒢.infinitesimalAction 0 0) := by
  rw [gaugeFixing_comp_infinitesimalAction_eq_extension 𝒮 𝒢 val hv hR]; exact ((hv.hasEllipticRegularity_gaugeFixing_comp_orbit 0 0).1.isFiniteIndex_and_index_eq 7).1

theorem exists_smooth_of_gaugeFixing_infinitesimalAction_eq_zero [Fact LevelCompletionExtendsSmoothData] [Fact ContinuousExtensionProperties] [Fact HypoellipticConsequences] (hv : 𝒮.IsAdmissible)
    (hR : 𝒮.IsLevelCompletion 7 univ 𝒢 val) (ξ : 𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (h : 𝒢.gaugeFixing 0 0 (𝒢.infinitesimalAction 0 0 ξ) = 0) :
    ∃ u, 𝒮.infinitesimalScale.toCompletedLevel (7 + 2) u = ξ ∧ 𝒮.infinitesimalAction 0 0 u = 0 := by
  have h1 : 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale (7 + 2) 7 (𝒮.sliceOperator 0 0 ∘ₗ 𝒮.infinitesimalAction 0 0) ξ = 𝒮.infinitesimalScale.toCompletedLevel 7 0 := by
    rw [map_zero, ← gaugeFixing_comp_infinitesimalAction_eq_extension 𝒮 𝒢 val hv hR]; exact h
  obtain ⟨u, hu, hu0⟩ :=
    ((Fact.out : HypoellipticConsequences) SL 𝒮.infinitesimalScale SL 𝒮.infinitesimalScale 2 _ hv.infinitesimalGauge_isAdmissible hv.infinitesimalGauge_isAdmissible (hv.hasEllipticRegularity_gaugeFixing_comp_orbit 0 0).1).1 7 ξ 0 h1
  refine ⟨u, hu, ?_⟩
  have : u ∈ LinearMap.ker (𝒮.sliceOperator 0 0 ∘ₗ 𝒮.infinitesimalAction 0 0) := hu0
  rw [(hv.hasEllipticRegularity_gaugeFixing_comp_orbit 0 0).2.2] at this
  exact this

theorem dense_range_infinitesimalScale_toCompletedLevel [Fact ContinuousExtensionProperties] : Dense (LinearMap.range (𝒮.infinitesimalScale.toCompletedLevel 7) : Set (𝒮.infinitesimalScale.CompletedLevel 7)) := by
  rw [LinearMap.coe_range]; exact ((Fact.out : ContinuousExtensionProperties) SL 𝒮.infinitesimalScale SL 𝒮.infinitesimalScale 7 7).2.2.1
end

theorem mem_closure_smooth_ker_of_eval_eq_zero {S H W : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : S →ₗ[ℝ] H) (hι : DenseRange ι) (ev : H →L[ℝ] W) (e : S →ₗ[ℝ] W) (he : ∀ ζ, ev (ι ζ) = e ζ)
    (hs : Function.Surjective e) (ξ : H) (hξ : ev ξ = 0) :
    ξ ∈ closure {η | ∃ ζ, ι ζ = η ∧ e ζ = 0} := by
  obtain ⟨s, hs'⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hes : ∀ w, e (s w) = w := fun w => LinearMap.congr_fun hs' w
  let p : H → H := fun η => η - (ι ∘ₗ s) (ev η)
  have hpc : Continuous p :=
    continuous_id.sub ((LinearMap.continuous_of_finiteDimensional (ι ∘ₗ s)).comp ev.continuous)
  have hp : p ξ = ξ := by simp [p, hξ]
  rw [← hp]
  refine map_mem_closure hpc (hι.closure_eq ▸ mem_univ ξ) ?_
  rintro _ ⟨ζ, rfl⟩
  refine ⟨ζ - s (e ζ), ?_, ?_⟩
  · simp [p, he, map_sub]
  · simp [map_sub, hes]

end LinearizedGaugeFixing
end MonopoleEquations
