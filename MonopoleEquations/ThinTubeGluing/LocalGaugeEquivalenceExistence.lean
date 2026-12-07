import MonopoleEquations.ThinTubeGluing.LocalGaugeEquivalenceFarZone
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace}

theorem exists_mem_tube_coveringMap_eq_of_not_mem_farZone [Fact TubeChartRadiusProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀') {p : X} (hp : p ∉ T.farZone R) :
    ∃ x ∈ tube ρ, T.coveringMap x = p := by
  have top := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T h.standard.admissible.hasDiagonalTransitions
  have : p ∈ {p | T.radius p < ρ} := by
    show T.radius p < ρ
    have : ¬ R < T.radius p := hp
    linarith [h.radius_lt]
  rw [top.2.2.2.1 ρ le_rfl] at this
  exact this

theorem exists_localGaugeEquivalence_of_not_mem_farZone [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    {p : X} (hp : p ∉ T.farZone R) : ∃ V a F, LocalGaugeEquivalence T R H H' c₀ c₀' p V a F := by
  have hd : B.HasDiagonalTransitions := h.standard.admissible.hasDiagonalTransitions
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  have top := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd
  have spec := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨x₀, hx₀, rfl⟩ := exists_mem_tube_coveringMap_eq_of_not_mem_farZone h hp
  obtain ⟨W₁, σ, hW₁o, hx₀W₁, hW₁sub, -, hσ, hσsm⟩ := top.2.2.2.2.2.1 x₀ hx₀
  set a := 𝒜.chartIndex (T.coveringMap x₀)
  have ha : T.coveringMap x₀ ∈ (𝒜.chart a).source := hadm.mem_chart_chartIndex_source _
  obtain ⟨k, W₂, hk, hx₀W₂⟩ := spec.1 a x₀ ⟨hx₀, ha⟩
  have hW₂o : IsOpen W₂ := (spec.2 a W₂ k hk).1
  have hWsub : W₁ ∩ W₂ ⊆ tube ρ := fun w hw => hW₁sub hw.1
  set Fk : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun z => star (k z).2.2 * tubeGaugeMap H H' z * (k z).2.2
  have hHs : ContDiffOn ℝ ∞ H (W₁ ∩ W₂) := h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.contDiffOn.mono hWsub
  have hH's : ContDiffOn ℝ ∞ H' (W₁ ∩ W₂) := h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.contDiffOn.mono hWsub
  have hKs : ContDiffOn ℝ ∞ (fun z => (k z).2.2) (W₁ ∩ W₂) :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hk.transition.contDiffOn).mono inter_subset_right
  have hFk : ContDiffOn ℝ ∞ Fk (W₁ ∩ W₂) := ((contDiffOn_star hKs).mul (hH's.mul (contDiffOn_star hHs))).mul hKs
  have hFu : ∀ w ∈ W₁ ∩ W₂, Fk w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w hw => by
    have hKu := (mem_unitary_components_of_mem_unitary (hk.transition.mem_unitary w hw.2)).2
    exact unitary_mul_mem (unitary_mul_mem (star_mem_unitary hKu) (unitary_mul_mem (h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary w (hWsub hw))
      (star_mem_unitary (h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary w (hWsub hw))))) hKu
  refine ⟨T.coveringMap '' (W₁ ∩ W₂), a, fun q => Fk (σ q), top.2.2.2.2.1 _ hWsub (hW₁o.inter hW₂o),
    ⟨x₀, ⟨hx₀W₁, hx₀W₂⟩, rfl⟩, ?_, fun a' => ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hk.subset hw.2).2
  · have hsub : 𝒜.chartTargetOver (T.coveringMap '' (W₁ ∩ W₂)) a' ⊆ 𝒜.chartTargetOver (T.coveringMap '' W₁) a' :=
      fun y hy => ⟨hy.1, image_mono inter_subset_left hy.2⟩
    have hmaps : MapsTo (σ ∘ (𝒜.chart a').symm) (𝒜.chartTargetOver (T.coveringMap '' (W₁ ∩ W₂)) a') (W₁ ∩ W₂) := by
      intro y hy
      obtain ⟨w, hw, hwy⟩ := hy.2
      show σ ((𝒜.chart a').symm y) ∈ W₁ ∩ W₂
      rw [← hwy, hσ w hw.1]; exact hw
    exact hFk.comp ((hσsm a').mono hsub) hmaps
  · rintro _ ⟨w, hw, rfl⟩
    show Fk (σ (T.coveringMap w)) ∈ _
    rw [hσ w hw.1]; exact hFu w hw
  · rintro _ ⟨w, hw, rfl⟩ hqo
    show CarriesMatterField c₀ c₀' a (T.coveringMap w) (Fk (σ (T.coveringMap w)))
    rw [hσ w hw.1]
    exact carriesMatterField_conj_tubeGaugeMap T hd h.isRealization h.second_isRealization (hWsub hw) hqo hk hw.2
  · rintro _ ⟨w, hw, rfl⟩ x hx hψx b W k' hk' hxW
    show transportGauge B b a (T.coveringMap w) (Fk (σ (T.coveringMap w))) * _ ∈ ineffectiveKernel
    rw [hσ w hw.1]
    exact conj_tubeGaugeMap_sheets_mem_ineffectiveKernel hd h.isRealization.isDeckGaugeIntertwiner h.second_isRealization.isDeckGaugeIntertwiner (hWsub hw) hx hψx.symm hk hw.2 hk' hxW

theorem exists_localGaugeEquivalence [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (p : X) : ∃ V a F, LocalGaugeEquivalence T R H H' c₀ c₀' p V a F := by
  by_cases hp : p ∈ T.farZone R
  · exact exists_localGaugeEquivalence_of_mem_farZone h hp
  · exact exists_localGaugeEquivalence_of_not_mem_farZone h hp

theorem mul_star_transportGauge_mem_ineffectiveKernel [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    {p p' : X} {V V' : Set X} {a a' : Fin 𝒜.numCharts} {F F' : X → GaugeAmbientAlgebra 2 2} (hg : LocalGaugeEquivalence T R H H' c₀ c₀' p V a F)
    (hg' : LocalGaugeEquivalence T R H H' c₀ c₀' p' V' a' F') {q : X} (hq : q ∈ V) (hq' : q ∈ V') :
    F q * star (transportGauge B a a' q (F' q)) ∈ ineffectiveKernel := by
  have hd : B.HasDiagonalTransitions := h.standard.admissible.hasDiagonalTransitions
  have ha := hg.subset_source hq
  have ha' := hg'.subset_source hq'
  by_cases ho : q ∈ T.farZone R
  · have c2 := carriesMatterField_transportGauge S.metric h.isRealization.seed_on_farZone.isConfigurationOver h.second_isRealization.seed_on_farZone.isConfigurationOver ho ha ha' (hg'.carries_of_mem_outer q hq' ho)
    exact mul_star_mem_ineffectiveKernel_of_carriesMatterField h.tube (h.second_isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a) ho ha (hg.mem_unitary q hq) (transportGauge_mem_unitary ha ha' (hg'.mem_unitary q hq')) (hg.carries_of_mem_outer q hq ho) c2
  · obtain ⟨x, hx, rfl⟩ := exists_mem_tube_coveringMap_eq_of_not_mem_farZone h ho
    obtain ⟨k, W, hk, hxW⟩ := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd).1 a x ⟨hx, ha⟩
    have r1 := hg.mul_star_conj_mem_of_lift _ hq x hx rfl a W k hk hxW
    have r2 := hg'.mul_star_conj_mem_of_lift _ hq' x hx rfl a W k hk hxW
    rw [transportGauge_self ha] at r1
    have hKu := (mem_unitary_components_of_mem_unitary (hk.transition.mem_unitary x hxW)).2
    have hMu : star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      unitary_mul_mem (unitary_mul_mem (star_mem_unitary hKu) (unitary_mul_mem (h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx) (star_mem_unitary (h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx)))) hKu
    have key : ∀ (A T M : GaugeAmbientAlgebra 2 2), M ∈ unitary (GaugeAmbientAlgebra 2 2) → A * star M * star (T * star M) = A * star T := by
      intro A T M hM
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star M) M, unitary_star_mul_self hM, one_mul]
    have := mul_mem_ineffectiveKernel r1 (star_mem_ineffectiveKernel r2)
    rwa [key _ _ _ hMu] at this

end
end RealizationUniqueness
end MonopoleEquations
