import MonopoleEquations.ThinTubeGluing.IneffectiveKernelSubgroup
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval

section
variable [Fact CoverCoordinateDeckProperties]
theorem coverCoordinateDeckProperties_holds : CoverCoordinateDeckProperties := Fact.out
theorem threeHalvesRadius_eq_norm_complexCoord_rpow (x : RealFourSpace) : threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) := (coverCoordinateDeckProperties_holds.2.2.2.2.2.1 x).1
theorem continuous_threeHalvesRadius : Continuous threeHalvesRadius := coverCoordinateDeckProperties_holds.2.2.2.1
theorem contDiffOn_threeHalvesRadius : ContDiffOn ℝ ∞ threeHalvesRadius {x | planeComplexCoord x ≠ 0} := coverCoordinateDeckProperties_holds.2.2.2.2.1
theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := coverCoordinateDeckProperties_holds.2.2.2.2.2.2.2.2.1
theorem isOpen_complexCoord_ne_zero : IsOpen {x : RealFourSpace | planeComplexCoord x ≠ 0} := isOpen_ne_fun contDiff_complexCoord.continuous continuous_const
theorem complexCoord_ne_zero_of_threeHalvesRadius_pos {x : RealFourSpace} (h : 0 < threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  intro h0; rw [threeHalvesRadius_eq_norm_complexCoord_rpow, h0, norm_zero, Real.zero_rpow (by norm_num)] at h; linarith
theorem isOpen_tube (ρ : ℝ) : IsOpen (tube ρ) := ((coverCoordinateDeckProperties_holds.2.2.2.2.2.2.2.2.2.2.1) ρ).1
theorem isCompact_box (a ρ : ℝ) : IsCompact (box a ρ) := ((coverCoordinateDeckProperties_holds.2.2.2.2.2.2.2.2.2.2.2.1) a ρ).1
theorem threeHalvesRadius_deckTransform (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) : threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x :=
  (((coverCoordinateDeckProperties_holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) L).2.2.2.2.1 a b x).1
theorem threeHalvesRadius_screwMotion (L : DeckLattice) (x : RealFourSpace) : threeHalvesRadius (L.screwMotion x) = threeHalvesRadius x := threeHalvesRadius_deckTransform L 1 0 x
theorem threeHalvesRadius_translation (L : DeckLattice) (x : RealFourSpace) : threeHalvesRadius (L.translation x) = threeHalvesRadius x := threeHalvesRadius_deckTransform L 0 1 x
theorem branchedCoverMetric_orthonormalFrame_isSmoothOn : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := coverCoordinateDeckProperties_holds.1
end

def radialCutoff (R : ℝ) (x : RealFourSpace) : ℝ := Real.smoothTransition (16 * (threeHalvesRadius x - (R - 2)))

theorem radialCutoff_eq_zero_of_le {R : ℝ} {x : RealFourSpace} (h : threeHalvesRadius x ≤ R - 2) : radialCutoff R x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)
theorem radialCutoff_eq_one_of_le {R : ℝ} {x : RealFourSpace} (h : R - 2 + 1 / 16 ≤ threeHalvesRadius x) : radialCutoff R x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_radialCutoff [Fact CoverCoordinateDeckProperties] {R : ℝ} (hR : 3 ≤ R) : ContDiff ℝ ∞ (radialCutoff R) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : threeHalvesRadius x < R - 2
  · have : radialCutoff R =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_threeHalvesRadius.continuousAt (Iio_mem_nhds hx)] with z hz using radialCutoff_eq_zero_of_le (le_of_lt hz)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
    have hs : ContDiffAt ℝ ∞ threeHalvesRadius x := contDiffOn_threeHalvesRadius.contDiffAt (isOpen_complexCoord_ne_zero.mem_nhds hpz)
    exact Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.mul (hs.sub contDiffAt_const))

theorem radialCutoff_screwMotion [Fact CoverCoordinateDeckProperties] (R : ℝ) (L : DeckLattice) (x : RealFourSpace) : radialCutoff R (L.screwMotion x) = radialCutoff R x := by
  simp only [radialCutoff, threeHalvesRadius_screwMotion]
theorem radialCutoff_translation [Fact CoverCoordinateDeckProperties] (R : ℝ) (L : DeckLattice) (x : RealFourSpace) : radialCutoff R (L.translation x) = radialCutoff R x := by
  simp only [radialCutoff, threeHalvesRadius_translation]

def unitarizingMap (R : ℝ) (y : Fin 4 → ℝ) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (p : RealFourSpace × MatterSpace) : GaugeAlgebra :=
  radialCutoff R p.1 • Ze (p.1, p.2 - rotatingSeedOfType y p.1)
def unitarizingGroupMap (R : ℝ) (y : Fin 4 → ℝ) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (p : RealFourSpace × MatterSpace) : GaugeAmbientAlgebra 2 2 := normalizedOneAdd (unitarizingMap R y Ze p)
def unitarizingDomain (R δ₂ : ℝ) (y : Fin 4 → ℝ) : Set (RealFourSpace × MatterSpace) :=
  {p | threeHalvesRadius p.1 < R - 2} ∪ {p | R - 3 < threeHalvesRadius p.1 ∧ ‖p.2 - rotatingSeedOfType y p.1‖ < δ₂}

section
variable [Fact CoverCoordinateDeckProperties] {R δ₁ δ₂ : ℝ} {y : Fin 4 → ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra}

theorem isOpen_unitarizingDomain (hR : 3 ≤ R) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0}) : IsOpen (unitarizingDomain R δ₂ y) := by
  refine (isOpen_lt (continuous_threeHalvesRadius.comp continuous_fst) continuous_const).union ?_
  have hS : IsOpen {p : RealFourSpace × MatterSpace | R - 3 < threeHalvesRadius p.1} := isOpen_lt continuous_const (continuous_threeHalvesRadius.comp continuous_fst)
  have hc : ContinuousOn (fun p : RealFourSpace × MatterSpace => ‖p.2 - rotatingSeedOfType y p.1‖) {p : RealFourSpace × MatterSpace | R - 3 < threeHalvesRadius p.1} := by
    refine (continuous_snd.continuousOn.sub ?_).norm
    exact hsd.continuousOn.comp continuous_fst.continuousOn fun p hp => complexCoord_ne_zero_of_threeHalvesRadius_pos (by
      have : R - 3 < threeHalvesRadius p.1 := hp; linarith)
  have := hc.isOpen_inter_preimage hS (isOpen_Iio (a := δ₂))
  exact this

theorem unitarizingMap_eq_zero_of_le {p : RealFourSpace × MatterSpace} (h : threeHalvesRadius p.1 ≤ R - 2) : unitarizingMap R y Ze p = 0 := by
  simp [unitarizingMap, radialCutoff_eq_zero_of_le h]

theorem contDiffAt_unitarizingMap (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {p : RealFourSpace × MatterSpace} (hp : p ∈ unitarizingDomain R δ₂ y) :
    ContDiffAt ℝ ∞ (unitarizingMap R y Ze) p := by
  rcases hp with hp | ⟨hp1, hp2⟩
  · have hp' : threeHalvesRadius p.1 < R - 2 := hp
    have : unitarizingMap R y Ze =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(continuous_threeHalvesRadius.comp continuous_fst).continuousAt (Iio_mem_nhds hp')] with q hq
      exact unitarizingMap_eq_zero_of_le (le_of_lt hq)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hpz : planeComplexCoord p.1 ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos (by linarith)
    have hsdA : ContDiffAt ℝ ∞ (rotatingSeedOfType y) p.1 := hsd.contDiffAt (isOpen_complexCoord_ne_zero.mem_nhds hpz)
    have hmem : (p.1, p.2 - rotatingSeedOfType y p.1) ∈ {x : RealFourSpace | planeComplexCoord x ≠ 0} ×ˢ ball (0 : MatterSpace) δ₁ :=
      ⟨hpz, by rw [mem_ball_zero_iff]; exact hp2.trans_le hδ⟩
    have hZA : ContDiffAt ℝ ∞ Ze (p.1, p.2 - rotatingSeedOfType y p.1) :=
      hZe.contDiffAt ((isOpen_complexCoord_ne_zero.prod isOpen_ball).mem_nhds hmem)
    have h1 : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => (q.1, q.2 - rotatingSeedOfType y q.1)) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub (hsdA.comp p contDiffAt_fst))
    exact ((contDiff_radialCutoff (by linarith)).contDiffAt.comp p contDiffAt_fst).smul (hZA.comp p h1)

theorem contDiffOn_unitarizingMap (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) : ContDiffOn ℝ ∞ (unitarizingMap R y Ze) (unitarizingDomain R δ₂ y) :=
  fun p hp => (contDiffAt_unitarizingMap hR hδ hsd hZe hp).contDiffWithinAt

theorem contDiffOn_unitarizingGroupMap [Fact NormalizedOneAddIsGaugeChart] (hR : 3 ≤ R) (hδ : δ₂ ≤ δ₁) (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hZe : ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) : ContDiffOn ℝ ∞ (unitarizingGroupMap R y Ze) (unitarizingDomain R δ₂ y) :=
  (Fact.out : NormalizedOneAddIsGaugeChart).1.comp_contDiffOn (contDiffOn_unitarizingMap hR hδ hsd hZe)

end

theorem normalizedOneAdd_mem_unitary [Fact NormalizedOneAddIsGaugeChart] (ξ : GaugeAlgebra) : normalizedOneAdd ξ ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.1 ξ).1
theorem unitarizingGroupMap_mem_unitary [Fact NormalizedOneAddIsGaugeChart] (R : ℝ) (y : Fin 4 → ℝ) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra) (p : RealFourSpace × MatterSpace) :
    unitarizingGroupMap R y Ze p ∈ unitary (GaugeAmbientAlgebra 2 2) := normalizedOneAdd_mem_unitary _

theorem groupAction_mul_orbitProjectionInFrame_eq_rotatingSeed [Fact FrameChangeActionProperties] [Fact NormalizedOneAddIsGaugeChart] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {y : Fin 4 → ℝ} {K : ℝ}
    (huni : ∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ) {x : RealFourSpace} {w : MatterSpace} {ξ : GaugeAlgebra}
    (hZ : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd ξ) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd ξ) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x‖ ≤ K * ‖w‖)
    {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {v : MatterSpace} (hw : bifundamentalDoubletFirstRep.groupAction g v = rotatingSeedOfType y x + w)
    (hKw : K * ‖w‖ < δ₀) (hdS : framedDistSeedOrbit x v < δ₀) : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd ξ * g) (orbitProjectionInFrame δ₀ x v) = rotatingSeedOfType y x := by
  have hm : normalizedOneAdd ξ * g ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ (normalizedOneAdd_mem_unitary ξ) hg
  rw [← orbitProjectionInFrame_groupAction hT x hm hdS, groupAction_mul_apply, hw]
  exact orbitProjectionInFrame_eq_rotatingSeed_of_isUnitaryGauge hT le_rfl ((huni δ₀ x _).2 ⟨hZ.1, hZ.2.trans_lt hKw⟩)

end UnitarizingGaugeMap
end MonopoleEquations
