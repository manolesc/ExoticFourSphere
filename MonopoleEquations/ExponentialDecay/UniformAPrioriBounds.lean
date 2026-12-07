import MonopoleEquations.ExponentialDecay.CoshWeightVolumeDensity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedDefectEstimates

theorem uniformAPrioriBounds_holds [Fact WeightedSolutionUniformBound] [Fact DefectIntegralUniformBound] [Fact FarDiscNearOrbitBounds] [Fact InteriorPotentialBound] [Fact PerturbationCombinationSmallness] [Fact InterpolatedMetricFamilyProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] : UniformAPrioriBounds := by
  intro t₀ t' h₀ h'
  obtain ⟨⟨U₀, hU₀⟩, -⟩ := (Fact.out : WeightedSolutionUniformBound) t₀ t' h₀ h'
  obtain ⟨E₀, hE₀⟩ := (Fact.out : DefectIntegralUniformBound) t₀ t' h₀ h'
  obtain ⟨ML, hL⟩ := (Fact.out : FarDiscNearOrbitBounds) t₀ t' h₀ h' U₀
  obtain ⟨b₁, hb₁, hL1⟩ := hL 1 one_pos
  have hq1 : 0 ≤ 4 * (|E₀| + 1) / b₁ := by positivity
  obtain ⟨M', hM'⟩ := (Fact.out : InteriorPotentialBound) t₀ t' h₀ h' (max U₀ ML) (7 + 4 * (|E₀| + 1) / b₁) (by linarith)
  refine ⟨max (max U₀ ML) (max M' E₀), fun δ hδ => ?_⟩
  obtain ⟨bδ, hbδ, hLδ⟩ := hL δ hδ
  have hqδ : 0 ≤ 4 * (|E₀| + 1) / bδ := by positivity
  refine ⟨max (max 8 (7 + 4 * (|E₀| + 1) / b₁ + 7)) (7 + 4 * (|E₀| + 1) / bδ + 6),
    le_max_of_le_left (le_max_left _ _), fun R₁ hR₁ R₂ N e hp => ?_⟩
  have hR₁a : 7 + 4 * (|E₀| + 1) / b₁ + 7 ≤ R₁ :=
    le_trans (le_max_of_le_left (le_max_right _ _)) hR₁
  obtain ⟨ε₁, hε₁, hD⟩ := hE₀ R₁ (by linarith) R₂ N e hp
  obtain ⟨ε₂, hε₂, hC⟩ := ((Fact.out : PerturbationCombinationSmallness) R₁ R₂ (-Real.pi) N e hp).1 (min b₁ bδ) (lt_min hb₁ hbδ) 6
  refine ⟨min (min ε₁ ε₂) 1, by positivity, min_le_right _ _, fun τ y l c good hl hN => ?_⟩
  have hl1 : ‖l‖ < ε₁ := lt_of_lt_of_le hl (le_trans (min_le_left _ _) (min_le_left _ _))
  have hl2 : ‖l‖ < ε₂ := lt_of_lt_of_le hl (le_trans (min_le_left _ _) (min_le_right _ _))
  have hez : ∀ z : ℂ, ‖z‖ ≤ R₁ → linearCombination l e z = 0 := fun z hz =>
    linearCombination_eq_zero_of_forall l e z fun j => (hp j).eq_zero_of_norm_le_or_ge z (Or.inl hz)
  have hU := hU₀ τ y R₁ (linearCombination l e) c good (by linarith) hez hN
  obtain ⟨hint, hE⟩ := hD τ y l c good hl1 hN
  have hCk := hC l hl2
  have hsm := contDiff_linearCombination l e fun j => (hp j).contDiff
  have heqv := fun z => linearCombination_isEquivariant l e z fun j => (hp j).isEquivariant z
  have hdisc : ∀ b, min b₁ bδ ≤ b → 0 < b → ∀ z₀ : ℂ, 7 + 4 * (|E₀| + 1) / b ≤ ‖z₀‖ →
      SmallDefectDiscSolution t₀ t' U₀ b z₀ c (linearCombination l e) := fun b hb hb0 z₀ hz =>
    smallDefectDiscSolution_of_weightedSolution Fact.out Fact.out Fact.out h₀ h' good hN.1 hsm heqv hb0 hU hint hE
      (fun i hi x hx => (hCk i hi x hx).trans hb) hz
  have hfarB : ∀ z : ℂ, 7 + 4 * (|E₀| + 1) / b₁ ≤ ‖z‖ → ‖firstFiberPotential c z‖ ≤ ML ∧ ‖secondFiberPotential c z‖ ≤ ML :=
    fun z hz => (hL1 z c _ (hdisc b₁ (min_le_left _ _) hb₁ z hz)).2
  have hin := hM' τ y c good hN.1.weightedConfiguration (fun z hz hzr => by
      refine ⟨?_, le_max_of_le_left (hU z hz)⟩
      have h0 := hN.1.perturbedEquations_eq_zero z hz
      simp only [perturbedEquations] at h0
      rw [hez z (by linarith), zero_eval, sub_zero] at h0
      exact h0)
    (fun z hz => by
      have h := hfarB z hz.ge
      exact ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩)
  refine ⟨⟨fun z hz => ?_, hint, hE.trans (le_max_of_le_right (le_max_right _ _))⟩, fun z hz => ?_⟩
  · refine ⟨(hU z hz).trans (le_max_of_le_left (le_max_left _ _)), ?_⟩
    by_cases hzR : ‖z‖ ≤ 7 + 4 * (|E₀| + 1) / b₁
    · have h := hin z hz hzR
      exact ⟨h.1.trans (le_max_of_le_right (le_max_left _ _)),
        h.2.trans (le_max_of_le_right (le_max_left _ _))⟩
    · have h := hfarB z (le_of_not_ge hzR)
      exact ⟨h.1.trans (le_max_of_le_left (le_max_right _ _)),
        h.2.trans (le_max_of_le_left (le_max_right _ _))⟩
  · have h6 : 7 + 4 * (|E₀| + 1) / bδ + 6 ≤ max (max 8 (7 + 4 * (|E₀| + 1) / b₁ + 7))
        (7 + 4 * (|E₀| + 1) / bδ + 6) := le_max_right _ _
    exact (hLδ z c _ (hdisc bδ (min_le_right _ _) hbδ z (by linarith))).1

instance instFactUniformAPrioriBounds
    [Fact WeightedSolutionUniformBound] [Fact DefectIntegralUniformBound] [Fact FarDiscNearOrbitBounds] [Fact InteriorPotentialBound] [Fact PerturbationCombinationSmallness] [Fact InterpolatedMetricFamilyProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] : Fact UniformAPrioriBounds := ⟨uniformAPrioriBounds_holds⟩

theorem solutionsNearOrbitAtInfinity_holds [Fact WeightedSolutionUniformBound] [Fact DefectIntegralUniformBound] [Fact FarDiscNearOrbitBounds] [Fact InteriorPotentialBound] [Fact PerturbationCombinationSmallness] [Fact InterpolatedMetricFamilyProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] : SolutionsNearOrbitAtInfinity := by
  intro t₀ t' h₀ h' δ hδ
  obtain ⟨M, hM⟩ := uniformAPrioriBounds_holds t₀ t' h₀ h'
  obtain ⟨R₀, hR₀8, hR⟩ := hM δ hδ
  refine ⟨R₀, by linarith, fun τ y c good hW z hz => ?_, fun R₁ hR₁ R₂ N e hp => ?_⟩
  · obtain ⟨R₁, hR₁, hN⟩ := ((Fact.out : WeightedSolutionUniformBound) t₀ t' h₀ h').2 τ y c good hW R₀
    obtain ⟨ε, hε, -, hε'⟩ := hR R₁ hR₁ 0 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have hc : linearCombination (0 : RealCoordinateSpace 0) (fun j => Fin.elim0 j) = (0 : ℂ → BoundedPolynomialMap) := by
      funext z; simp [linearCombination]
    exact (hε' τ y 0 c good (by simpa using hε) (by rw [hc]; exact hN)).2 z (by linarith)
  · obtain ⟨ε, hε, -, hε'⟩ := hR R₁ hR₁ R₂ N e hp
    exact ⟨ε, hε, fun τ y l c good hl hN z hz => (hε' τ y l c good hl hN).2 z (by linarith)⟩

instance instFactSolutionsNearOrbitAtInfinity
    [Fact WeightedSolutionUniformBound] [Fact DefectIntegralUniformBound] [Fact FarDiscNearOrbitBounds] [Fact InteriorPotentialBound] [Fact PerturbationCombinationSmallness] [Fact InterpolatedMetricFamilyProperties]
    [Fact SeedReferenceProperties] [Fact WeightedGaugeGroupAction] : Fact SolutionsNearOrbitAtInfinity := ⟨solutionsNearOrbitAtInfinity_holds⟩

end MonopoleEquations
