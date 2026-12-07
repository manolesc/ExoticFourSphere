import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ConfigurationOnSubset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem chartTargetOver_univ (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver Set.univ a = 𝒜.chartTarget a := by
  simp [FiniteAtlas.chartTargetOver]

theorem chartTargetOver_mono (𝒜 : FiniteAtlas X) {Ω Ω' : Set X} (h : Ω' ⊆ Ω) (a : Fin 𝒜.numCharts) :
    𝒜.chartTargetOver Ω' a ⊆ 𝒜.chartTargetOver Ω a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem overlap_subset_chartTarget (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) : 𝒜.overlap a b ⊆ 𝒜.chartTarget a :=
  fun _ hx => hx.1

theorem IsSolutionOn.mono {t : GaugeFactor r s → ℝ} {e : Frame} {U U' : Set RealFourSpace} {η : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    {A : GaugePotential r s} {Φ : RealFourSpace → V} (h : P.IsSolutionOn t e U η A Φ) (hU : U' ⊆ U) :
    P.IsSolutionOn t e U' η A Φ :=
  ⟨h.contDiffOn_potential.mono hU, h.contDiffOn_section.mono hU, fun x hx => h.curvatureResidual_eq x (hU hx), fun x hx => h.chiralOperator_eq_zero x (hU hx)⟩

theorem isSmoothConfigurationOn_univ_iff (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : M.IsSmoothConfigurationOn Set.univ c ↔ M.IsSmoothConfiguration c := by
  constructor
  · intro h
    refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a => ?_, fun a b x hx => ?_⟩
    · simpa [chartTargetOver_univ] using h.contDiffOn_potential a
    · exact (h.eq_transition_on_overlap a b x ⟨hx, by simpa [chartTargetOver_univ] using overlap_subset_chartTarget 𝒜 a b hx⟩).1
    · simpa [chartTargetOver_univ] using h.contDiffOn_matterField a
    · exact (h.eq_transition_on_overlap a b x ⟨hx, by simpa [chartTargetOver_univ] using overlap_subset_chartTarget 𝒜 a b hx⟩).2
  · intro h
    refine ⟨fun a => ?_, fun a => ?_, fun a b x hx => ⟨h.isConnection.eq_transitionPotential a b x hx.1, h.isSmoothSection.2 a b x hx.1⟩⟩
    · simpa [chartTargetOver_univ] using h.isConnection.smooth a
    · simpa [chartTargetOver_univ] using h.isSmoothSection.1 a

theorem isSolutionOn_univ_iff (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (c : Configuration 𝒜 r s V) :
    M.IsSolutionOn t Set.univ c ↔ M.IsSolution t 0 c := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨(isSmoothConfigurationOn_univ_iff M c).1 h, fun a => ?_⟩
    have := h' a
    rw [chartTargetOver_univ] at this
    exact this
  · intro h
    refine ⟨(isSmoothConfigurationOn_univ_iff M c).2 h.isSmoothConfiguration, fun a => ?_⟩
    rw [chartTargetOver_univ]
    exact h.isSolutionOn a

theorem isGaugeEquivalentOn_univ_iff (M : CompatibleMetric B) (c c' : Configuration 𝒜 r s V) :
    M.IsGaugeEquivalentOn Set.univ c c' ↔ M.IsGaugeEquivalent c c' := by
  constructor
  · rintro ⟨g, h1, h2, h3, h4⟩
    simp only [chartTargetOver_univ] at h1 h2 h4
    refine ⟨g, ⟨h1, h2, fun a b x hx => h3 a b x ⟨hx, ?_⟩⟩, fun a x hx => (h4 a x hx).1,
      fun a x hx => (h4 a x hx).2⟩
    rw [chartTargetOver_univ]
    exact overlap_subset_chartTarget 𝒜 a b hx
  · rintro ⟨g, hg, h1, h2⟩
    refine ⟨g, ?_, ?_, fun a b x hx => hg.mul_gaugePart_eq a b x hx.1, ?_⟩
    · simp only [chartTargetOver_univ]
      exact hg.smooth
    · simpa only [chartTargetOver_univ] using hg.mem_unitary
    · simp only [chartTargetOver_univ]
      exact fun a x hx => ⟨h1 a hx, h2 a hx⟩

theorem isSmoothConfigurationOn_mono (M : CompatibleMetric B) {Ω Ω' : Set X} (hΩ : Ω' ⊆ Ω) {c : Configuration 𝒜 r s V}
    (h : M.IsSmoothConfigurationOn Ω c) : M.IsSmoothConfigurationOn Ω' c :=
  ⟨fun a => (h.contDiffOn_potential a).mono (chartTargetOver_mono 𝒜 hΩ a), fun a => (h.contDiffOn_matterField a).mono (chartTargetOver_mono 𝒜 hΩ a),
    fun a b x hx => h.eq_transition_on_overlap a b x ⟨hx.1, chartTargetOver_mono 𝒜 hΩ a hx.2⟩⟩

theorem isSolutionOn_mono (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) {Ω Ω' : Set X} (hΩ : Ω' ⊆ Ω) {c : Configuration 𝒜 r s V}
    (h : M.IsSolutionOn t Ω c) : M.IsSolutionOn t Ω' c :=
  ⟨isSmoothConfigurationOn_mono M hΩ h.1, fun a => IsSolutionOn.mono (h.2 a) (chartTargetOver_mono 𝒜 hΩ a)⟩

theorem isGaugeEquivalentOn_mono (M : CompatibleMetric B) {Ω Ω' : Set X} (hΩ : Ω' ⊆ Ω) {c c' : Configuration 𝒜 r s V}
    (h : M.IsGaugeEquivalentOn Ω c c') : M.IsGaugeEquivalentOn Ω' c c' := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  exact ⟨g, fun a => (h1 a).mono (chartTargetOver_mono 𝒜 hΩ a), fun a x hx => h2 a x (chartTargetOver_mono 𝒜 hΩ a hx),
    fun a b x hx => h3 a b x ⟨hx.1, chartTargetOver_mono 𝒜 hΩ a hx.2⟩,
    fun a x hx => h4 a x (chartTargetOver_mono 𝒜 hΩ a hx)⟩

end ConfigurationOnSubset

theorem localNotionsUnivIffAndRestrict_holds : LocalNotionsUnivIffAndRestrict := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M t c c'
  exact ⟨ConfigurationOnSubset.isSmoothConfigurationOn_univ_iff M c, ConfigurationOnSubset.isSolutionOn_univ_iff M t c, ConfigurationOnSubset.isGaugeEquivalentOn_univ_iff M c c',
    fun Ω Ω' h => ⟨ConfigurationOnSubset.isSmoothConfigurationOn_mono M h, ConfigurationOnSubset.isSolutionOn_mono M t h, ConfigurationOnSubset.isGaugeEquivalentOn_mono M h⟩⟩

instance instFactLocalNotionsUnivIffAndRestrict : Fact LocalNotionsUnivIffAndRestrict := ⟨localNotionsUnivIffAndRestrict_holds⟩

end MonopoleEquations
