import MonopoleEquations.ThinTubeGluing.FibreRelationDeckTransform
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem zero_mem_normalSlice : (0 : RepresentationSpace) ∈ normalSlice := fun _ => inner_zero_right _

theorem mul_star_mem_ineffectiveKernel_of_carriesMatterField {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace} {O : Set X} {a : Fin 𝒜.numCharts}
    {A' : GaugePotential 2 2} (hloc : ((S.metric.localConfiguration c₀' a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent A' (fun _ => firstRepBasePointAtOne)) {p : X} (hpO : p ∈ O)
    (ha : p ∈ (𝒜.chart a).source) {G₁ G₂ : GaugeAmbientAlgebra 2 2} (h₁ : G₁ ∈ unitary (GaugeAmbientAlgebra 2 2)) (h₂ : G₂ ∈ unitary (GaugeAmbientAlgebra 2 2))
    (c₁ : CarriesMatterField c₀ c₀' a p G₁) (c₂ : CarriesMatterField c₀ c₀' a p G₂) : G₁ * star G₂ ∈ ineffectiveKernel := by
  obtain ⟨r, hr, u, -, hu, hgu⟩ := hloc (𝒜.chart a p) (chart_mem_chartTargetOver ha hpO)
  have e : bifundamentalDoubletFirstRep.groupAction (u (𝒜.chart a p)) (c₀'.matterField a (𝒜.chart a p)) = firstRepBasePointAtOne := (hgu _ (mem_ball_self hr)).2
  have hux := hu.mem_unitary _ (mem_ball_self hr)
  have hWu : G₁ * star G₂ ∈ unitary (GaugeAmbientAlgebra 2 2) := unitary_mul_mem h₁ (star_mem_unitary h₂)
  have hW : bifundamentalDoubletFirstRep.groupAction (G₁ * star G₂) (c₀'.matterField a (𝒜.chart a p)) = c₀'.matterField a (𝒜.chart a p) := by
    rw [groupAction_mul_apply, groupAction_star_apply_of_eq h₂ c₂]; exact c₁
  have hΓu : u (𝒜.chart a p) * (G₁ * star G₂) * star (u (𝒜.chart a p)) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    unitary_mul_mem (unitary_mul_mem hux hWu) (star_mem_unitary hux)
  have hΓ : bifundamentalDoubletFirstRep.groupAction (u (𝒜.chart a p) * (G₁ * star G₂) * star (u (𝒜.chart a p))) (firstRepBasePointAtOne + 0) = firstRepBasePointAtOne + 0 := by
    rw [add_zero, groupAction_mul_apply, groupAction_mul_apply, groupAction_star_apply_of_eq hux e, hW, e]
  have huq := hT.eq_of_groupAction_seed_add_eq _ hΓu 0 zero_mem_normalSlice 0 zero_mem_normalSlice (by simpa using hT.radius_pos_and_le.1) (by simpa using hT.radius_pos_and_le.1) hΓ
  refine ⟨hWu, ?_⟩
  ext1 v
  have : G₁ * star G₂ = star (u (𝒜.chart a p)) * (u (𝒜.chart a p) * (G₁ * star G₂) * star (u (𝒜.chart a p))) *
      u (𝒜.chart a p) := by
    simp only [mul_assoc]; rw [unitary_star_mul_self hux, mul_one, star_mul_mul_cancel_left_of_mem_unitary hux]
  rw [this, groupAction_mul_apply, groupAction_mul_apply, huq.2.1]
  simp only [ContinuousLinearMap.one_apply]
  rw [← groupAction_mul_apply, unitary_star_mul_self hux, groupAction_one_apply]

variable (T : TubeCoveringChart S.metric Ω L ρ)

structure RealizationPairHypotheses (δ₀ : ℝ) (n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2) (R : ℝ) (yy : Fin 4 → ℝ) (H H' : RealFourSpace → GaugeAmbientAlgebra 2 2)
    (c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace) : Prop where
  tube : OrbitTubularNeighborhood δ₀ n
  standard : T.IsAdapted
  radius_lt : R < ρ
  isRealization : T.IsRealization yy R H c₀
  second_isRealization : T.IsRealization yy R H' c₀'

structure LocalGaugeEquivalence (R : ℝ) (H H' : RealFourSpace → GaugeAmbientAlgebra 2 2) (c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace) (p : X) (V : Set X) (a : Fin 𝒜.numCharts)
    (F : X → GaugeAmbientAlgebra 2 2) : Prop where
  isOpen : IsOpen V
  mem : p ∈ V
  subset_source : V ⊆ (𝒜.chart a).source
  contDiffOn : ∀ a', ContDiffOn ℝ ∞ (F ∘ (𝒜.chart a').symm) (𝒜.chartTargetOver V a')
  mem_unitary : ∀ q ∈ V, F q ∈ unitary (GaugeAmbientAlgebra 2 2)
  carries_of_mem_outer : ∀ q ∈ V, q ∈ T.farZone R → CarriesMatterField c₀ c₀' a q (F q)
  mul_star_conj_mem_of_lift : ∀ q ∈ V, ∀ x ∈ tube ρ, T.coveringMap x = q → ∀ (b : Fin 𝒜.numCharts) (W : Set RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2), T.DiagonalLift b W k →
    x ∈ W → transportGauge B b a q (F q) * star (star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2) ∈ ineffectiveKernel

variable {T}
variable {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace}

theorem exists_localGaugeEquivalence_of_mem_farZone [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀') {p : X}
    (hp : p ∈ T.farZone R) : ∃ V a F, LocalGaugeEquivalence T R H H' c₀ c₀' p V a F := by
  have hd : B.HasDiagonalTransitions := h.standard.admissible.hasDiagonalTransitions
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  set a := 𝒜.chartIndex p
  have ha : p ∈ (𝒜.chart a).source := hadm.mem_chart_chartIndex_source p
  have hy₀ : 𝒜.chart a p ∈ 𝒜.chartTargetOver (T.farZone R) a := chart_mem_chartTargetOver ha hp
  obtain ⟨r, hr, u, hball, hu, hgu⟩ := h.isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a _ hy₀
  obtain ⟨r', hr', u', hball', hu', hgu'⟩ := h.second_isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a _ hy₀
  set r₀ := min r r'
  have hb1 : ball (𝒜.chart a p) r₀ ⊆ ball (𝒜.chart a p) r := ball_subset_ball (min_le_left _ _)
  have hb2 : ball (𝒜.chart a p) r₀ ⊆ ball (𝒜.chart a p) r' := ball_subset_ball (min_le_right _ _)
  set D : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun y => star (u' y) * u y
  have hD : ContDiffOn ℝ ∞ D (ball (𝒜.chart a p) r₀) :=
    (contDiffOn_star (hu'.contDiffOn.mono hb2)).mul (hu.contDiffOn.mono hb1)
  refine ⟨(𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball (𝒜.chart a p) r₀, a, fun q => D (𝒜.chart a q), ?_⟩
  have hV : ∀ q ∈ (𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball (𝒜.chart a p) r₀, q ∈ T.farZone R := by
    intro q hq
    have := (hball (hb1 hq.2)).2
    rwa [Set.mem_preimage, (𝒜.chart a).left_inv hq.1] at this
  refine ⟨(𝒜.chart a).continuousOn.isOpen_inter_preimage (𝒜.chart a).open_source isOpen_ball,
    ⟨ha, mem_ball_self (lt_min hr hr')⟩, inter_subset_left, fun a' => ?_, fun q hq => ?_,
    fun q hq _ => ?_, fun q hq x hx hψx b W k hk hxW => ?_⟩
  · have hsub : 𝒜.chartTargetOver ((𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball (𝒜.chart a p) r₀) a' ⊆ 𝒜.overlap a' a :=
      fun y hy => ⟨hy.1, hy.2.1⟩
    have hmaps : MapsTo (𝒜.transition a' a) (𝒜.chartTargetOver ((𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball (𝒜.chart a p) r₀) a')
        (ball (𝒜.chart a p) r₀) := fun y hy => hy.2.2
    exact hD.comp ((hadm.contDiffOn_transition a' a).mono hsub) hmaps
  · exact unitary_mul_mem (star_mem_unitary (hu'.mem_unitary _ (hb2 hq.2))) (hu.mem_unitary _ (hb1 hq.2))
  · have e : bifundamentalDoubletFirstRep.groupAction (u (𝒜.chart a q)) (c₀.matterField a (𝒜.chart a q)) = firstRepBasePointAtOne := (hgu _ (hb1 hq.2)).2
    have e' : bifundamentalDoubletFirstRep.groupAction (u' (𝒜.chart a q)) (c₀'.matterField a (𝒜.chart a q)) = firstRepBasePointAtOne := (hgu' _ (hb2 hq.2)).2
    show bifundamentalDoubletFirstRep.groupAction (star (u' (𝒜.chart a q)) * u (𝒜.chart a q)) (c₀.matterField a (𝒜.chart a q)) = c₀'.matterField a (𝒜.chart a q)
    rw [groupAction_mul_apply, e, groupAction_star_apply_of_eq (hu'.mem_unitary _ (hb2 hq.2)) e']
  · have hqo := hV q hq
    subst hψx
    have hb : T.coveringMap x ∈ (𝒜.chart b).source := (hk.subset hxW).2
    have c1 := carriesMatterField_conj_tubeGaugeMap T hd h.isRealization h.second_isRealization hx hqo hk hxW
    have hFu : D (𝒜.chart a (T.coveringMap x)) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      unitary_mul_mem (star_mem_unitary (hu'.mem_unitary _ (hb2 hq.2))) (hu.mem_unitary _ (hb1 hq.2))
    have hcar : CarriesMatterField c₀ c₀' a (T.coveringMap x) (D (𝒜.chart a (T.coveringMap x))) := by
      have e : bifundamentalDoubletFirstRep.groupAction (u (𝒜.chart a (T.coveringMap x))) (c₀.matterField a (𝒜.chart a (T.coveringMap x))) = firstRepBasePointAtOne := (hgu _ (hb1 hq.2)).2
      have e' : bifundamentalDoubletFirstRep.groupAction (u' (𝒜.chart a (T.coveringMap x))) (c₀'.matterField a (𝒜.chart a (T.coveringMap x))) = firstRepBasePointAtOne := (hgu' _ (hb2 hq.2)).2
      show bifundamentalDoubletFirstRep.groupAction (star (u' _) * u _) _ = _
      rw [groupAction_mul_apply, e, groupAction_star_apply_of_eq (hu'.mem_unitary _ (hb2 hq.2)) e']
    have c2 := carriesMatterField_transportGauge S.metric h.isRealization.seed_on_farZone.isConfigurationOver h.second_isRealization.seed_on_farZone.isConfigurationOver hqo hb hq.1 hcar
    have hKu := (mem_unitary_components_of_mem_unitary (hk.transition.mem_unitary x hxW)).2
    have hMu : star (k x).2.2 * tubeGaugeMap H H' x * (k x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      unitary_mul_mem (unitary_mul_mem (star_mem_unitary hKu) (unitary_mul_mem (h.second_isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx) (star_mem_unitary (h.isRealization.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx)))) hKu
    exact mul_star_mem_ineffectiveKernel_of_carriesMatterField h.tube (h.second_isRealization.seed_on_farZone.locallyGaugeEquivalent_seed b) hqo hb (transportGauge_mem_unitary hb hq.1 hFu) hMu c2 c1

end
end RealizationUniqueness
end MonopoleEquations
