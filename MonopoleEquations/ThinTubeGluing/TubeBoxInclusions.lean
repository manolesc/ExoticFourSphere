import MonopoleEquations.ThinTubeGluing.TubePullbackConfiguration
import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem box_subset_tube_of_lt {a r r' : ℝ} (h : r < r') : box a r ⊆ tube r' := fun _ hx => lt_of_le_of_lt hx.2.2 h

theorem annularBox_subset_box {a r₁ r₂ : ℝ} : annularBox a r₁ r₂ ⊆ box a r₂ := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩

theorem box_mono {a a' r r' : ℝ} (ha : a ≤ a') (hr : r ≤ r') : box a r ⊆ box a' r' :=
  fun _ hx => ⟨hx.1.trans ha, hx.2.1.trans ha, hx.2.2.trans hr⟩

theorem isCloseToModel_mono {k : ℕ} {θ θ' J J' : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (h : IsCloseToModel k θ J N₀ L e N) (hθ : θ ≤ θ') (hJ : J' ≤ J) : IsCloseToModel k θ' J' N₀ L e N :=
  ⟨h.mesh_le.trans hθ, fun x hx j hj => (h.norm_iteratedFDeriv_frame_sub_le x (box_mono le_rfl hJ hx) j hj).trans hθ,
    fun x hx v j hj => (h.norm_iteratedFDeriv_rhs_sub_le x (box_mono le_rfl hJ hx) v j hj).trans hθ⟩

theorem iteratedFDeriv_sub_eq_zero_of_eqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (h : EqOn f g U) {x : RealFourSpace} (hx : x ∈ U) (j : ℕ) : iteratedFDeriv ℝ j (f - g) x = 0 := by
  have : (f - g) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [h hy]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this j).eq_of_nhds]
  simp [iteratedFDeriv_fun_zero]

theorem jetLe_sub_of_eqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : RealFourSpace → W} {U K : Set RealFourSpace}
    (hU : IsOpen U) (h : EqOn f g U) (hK : K ⊆ U) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : JetNormLeOn K k θ (f - g) :=
  fun x hx j _ => by rw [iteratedFDeriv_sub_eq_zero_of_eqOn hU h (hK hx) j, norm_zero]; exact hθ

theorem isUnitarizable_mono {y : Fin 4 → ℝ} {δ δ' : ℝ} {x : RealFourSpace} {v : MatterSpace} (h : IsUnitaryGaugeOfType y δ x v) (hδ : δ ≤ δ') : IsUnitaryGaugeOfType y δ' x v := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, h1, lt_of_lt_of_le h2 hδ, h3⟩

theorem isDeckEquivariantField_sub {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {f g : RealFourSpace → FieldSpace} (hf : IsDeckEquivariantField L ρ h f) (hg : IsDeckEquivariantField L ρ h g) :
    IsDeckEquivariantField L ρ h (f - g) := fun x hx => ⟨by
      rw [Pi.sub_apply, Pi.sub_apply, (hf x hx).1, (hg x hx).1, map_sub], by
      rw [Pi.sub_apply, Pi.sub_apply, ← (hf x hx).2, ← (hg x hx).2]⟩

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem actP_one_one_eq_groupAction (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_valid.quaternionMul_one]

theorem one_one_mem_unitary_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext (by simp) (Prod.ext (by simp) ?_), Prod.ext (by simp) (Prod.ext (by simp) ?_)⟩
  · exact Unitary.star_mul_self_of_mem hg
  · exact Unitary.mul_star_self_of_mem hg

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem finiteAtlas_chartProperties (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold inferInstance) 𝒜

theorem chosenLift_self_mem_unitary [Fact TubeChartPullbackViaAnyLift] (T : TubeCoveringChart M Ω L ρ) (hd : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.chosenLift x x ∈ unitary (SpinGaugeMonoid 2 2) := by
  have hmem : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source _
  have hex : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W :=
    ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hd).1 _ x ⟨hx, hmem⟩
  unfold TubeCoveringChart.chosenLift
  rw [dif_pos hex]
  obtain ⟨W, hW, hxW⟩ := hex.choose_spec
  exact hW.transition.mem_unitary x hxW

theorem radius_coveringMap_eq_threeHalvesRadius [Fact TubeChartRadiusProperties] (T : TubeCoveringChart M Ω L ρ) (hd : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) : T.radius (T.coveringMap x) = threeHalvesRadius x :=
  ((Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hd).1 x hx

theorem isOpen_farZone [Fact TubeChartRadiusProperties] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) (r : ℝ) : IsOpen (T.farZone r) :=
  isOpen_lt continuous_const ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).2.2.1

theorem isSmoothConfigurationOn_of_isSmoothConfiguration {S : ConformalStructureData B} {Y : Set X} {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) : S.metric.IsSmoothConfigurationOn Y c :=
  (((@Fact.out LocalNotionsUnivIffAndRestrict inferInstance) S.metric firstRepCouplings c c).2.2.2 univ Y (subset_univ _)).1 (isSmoothConfigurationOver_univ hc)

theorem unitaryGauge_pullbackConfig_of_isUnitaryGaugeOver [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact SmoothEquivariantSliceCorrection] [Fact RotatingSeedSliceProperties] [Fact RotatingSeedProperties]
    {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {c₀ c : Configuration 𝒜 2 2 RepresentationSpace} {r θ' δ' : ℝ}
    {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) (hc₀ : S.metric.IsSmoothConfigurationOn (T.farZone r) c₀) (hc : S.metric.IsSmoothConfiguration c)
    (hu : IsUnitaryGaugeOver c₀ c (T.farZone r) θ') (hδ : θ' < δ') {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryOn H (tube ρ))
    (hrea : ∀ x ∈ tube ρ, r < threeHalvesRadius x → T.pullbackConfig c₀ x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x)
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hr : r < threeHalvesRadius x) :
    IsUnitaryGaugeOfType y δ' x (bifundamentalDoubletFirstRep.groupAction (star (H x)) (T.pullbackConfig c x).snd) := by
  have hs := radius_coveringMap_eq_threeHalvesRadius T hd hx
  have hYo := isOpen_farZone T hd r
  have hpY : T.coveringMap x ∈ T.farZone r := by show r < T.radius (T.coveringMap x); rw [hs]; exact hr
  have hxU : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (T.farZone r) := ⟨hx, hpY⟩
  obtain ⟨-, -, -, -, hYf, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, hv, -, hcf⟩ := hYf (T.farZone r) hYo
  obtain ⟨-, -, -, hdiff, -, -⟩ := hcf c₀ hc₀
  obtain ⟨hsm, hEq, -⟩ := hdiff c (isSmoothConfigurationOn_of_isSmoothConfiguration hc)
  have hnorm := ((hv _ hsm).2 x hxU).2.2.2
  rw [hEq hxU] at hnorm
  have hmem : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source _
  have hy' : T.chartCoord x ∈ 𝒜.chartTargetOver (T.farZone r) (T.chartIndex x) :=
    ⟨(𝒜.chart (T.chartIndex x)).map_source hmem, by
      show (𝒜.chart (T.chartIndex x)).symm (𝒜.chart (T.chartIndex x) (T.coveringMap x)) ∈ T.farZone r
      rw [(𝒜.chart (T.chartIndex x)).left_inv hmem]; exact hpY⟩
  obtain ⟨hsl, hle⟩ := hu (T.chartIndex x) (T.chartCoord x) hy'
  obtain ⟨_, _, _, _, _, _, _, _, _, hXi⟩ := (Fact.out : SmoothEquivariantSliceCorrection)
  obtain ⟨δ₁, -, KU, -, hUA⟩ := (Fact.out : RotatingSeedSliceProperties)
  have hHu := hH.mem_unitary x hx
  have hsd : rotatingSeedOfType y x = bifundamentalDoubletFirstRep.groupAction (star (H x)) (T.pullbackConfig c₀ x).snd := by
    rw [hrea x hx hr]
    show rotatingSeedOfType y x = bifundamentalDoubletFirstRep.groupAction (star (H x)) (bifundamentalDoubletFirstRep.groupAction (H x) (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd)
    rw [show ∀ w, bifundamentalDoubletFirstRep.groupAction (star (H x)) (bifundamentalDoubletFirstRep.groupAction (H x) w) = (bifundamentalDoubletFirstRep.groupAction (star (H x)) * bifundamentalDoubletFirstRep.groupAction (H x)) w from
      fun _ => rfl, bifundamentalDoubletFirstRep_valid.groupAction_star_mul_self hHu, ((Fact.out : RotatingSeedProperties) y hy).2.2.1 x]
    rfl
  have hk := chosenLift_self_mem_unitary T hd hx
  have hd' : (T.pullbackConfig c x).snd - (T.pullbackConfig c₀ x).snd =
      bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x) - c₀.matterField (T.chartIndex x) (T.chartCoord x)) := by
    rw [map_sub]; rfl
  rw [(hUA y hy).2.2.1, hsd, ← map_sub, hd']
  constructor
  · intro ξ
    have h1 : IsSlice (bifundamentalDoubletFirstRep.groupAction (star (H x)) (T.pullbackConfig c₀ x).snd)
        (bifundamentalDoubletFirstRep.groupAction (star (H x)) (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x) - c₀.matterField (T.chartIndex x) (T.chartCoord x)))) := by
      rw [← actP_one_one_eq_groupAction, (hXi _ (one_one_mem_unitary_of_mem_unitary (Unitary.star_mem hHu)) _ 0 _).2]
      show IsSlice (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c₀.matterField (T.chartIndex x) (T.chartCoord x))) _
      rw [(hXi _ hk _ 0 _).2]
      exact hsl
    show ⟪infinitesimalRepresentation ξ (rotatingSeedOfType y x), _⟫ = 0
    rw [hsd]; exact h1 ξ
  · rw [bifundamentalDoubletFirstRep_valid.norm_groupAction (Unitary.star_mem hHu), ← hd']
    have : ‖(T.pullbackConfig c x).snd - (T.pullbackConfig c₀ x).snd‖ = ‖c.matterField (T.chartIndex x) (T.chartCoord x) - c₀.matterField (T.chartIndex x) (T.chartCoord x)‖ := by
      rw [show WithLp.snd (T.pullbackConfig c x) - WithLp.snd (T.pullbackConfig c₀ x) = WithLp.snd ((T.pullbackConfig c - T.pullbackConfig c₀) x) from rfl, hnorm]; rfl
    rw [this]; linarith

end

end TubeModelComparison
end MonopoleEquations
