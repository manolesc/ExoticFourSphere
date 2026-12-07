import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensity
open PlanarFieldEquations DeckPeriodicTubeSolutions

def clampedRamp (s : ℝ) : ℝ := min 1 (max 0 (2 * s - 3))

theorem continuous_clampedRamp : Continuous clampedRamp := by unfold clampedRamp; fun_prop
theorem clampedRamp_nonneg (s : ℝ) : 0 ≤ clampedRamp s := by unfold clampedRamp; exact le_min zero_le_one (le_max_left _ _)
theorem clampedRamp_eq_zero_of_le {s : ℝ} (h : s ≤ 3 / 2) : clampedRamp s = 0 := by
  unfold clampedRamp; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
theorem clampedRamp_eq_one_of_le {s : ℝ} (h : 2 ≤ s) : clampedRamp s = 1 := by
  unfold clampedRamp; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

def distSeedOrbitOffAxis (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : ℝ := if planeComplexCoord x = 0 then 0 else framedDistSeedOrbit x (c x).snd
def defectAddSqDistSeedOrbit (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : ℝ := frameDefectDensity branchedCoverMetric.orthonormalFrame c x + framedDistSeedOrbit x (c x).snd ^ 2
def cutoffEnergyDensity (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : ℝ := clampedRamp (threeHalvesRadius x) * (frameDefectDensity branchedCoverMetric.orthonormalFrame c x + distSeedOrbitOffAxis c x ^ 2)

theorem defectDensity_nonneg (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : 0 ≤ frameDefectDensity branchedCoverMetric.orthonormalFrame c x := by
  have := (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 (c x).snd).2 le_rfl (by norm_num)
  unfold frameDefectDensity; positivity

theorem defectAddSqDistSeedOrbit_nonneg (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : 0 ≤ defectAddSqDistSeedOrbit c x := by
  have := defectDensity_nonneg c x; unfold defectAddSqDistSeedOrbit; positivity

theorem cutoffEnergyDensity_nonneg (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : 0 ≤ cutoffEnergyDensity c x := by
  have := defectDensity_nonneg c x; have := clampedRamp_nonneg (threeHalvesRadius x); unfold cutoffEnergyDensity; positivity

theorem complexCoord_ne_zero_of_pos [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (h : 0 < threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  intro h0
  have := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x).1
  rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at this
  linarith

theorem cutoffEnergyDensity_eq_of_le [Fact CoverCoordinateDeckProperties] (c : RealFourSpace → FieldSpace) {x : RealFourSpace} (hx : 2 ≤ threeHalvesRadius x) : cutoffEnergyDensity c x = defectAddSqDistSeedOrbit c x := by
  have hp := complexCoord_ne_zero_of_pos (x := x) (by linarith)
  simp [cutoffEnergyDensity, defectAddSqDistSeedOrbit, distSeedOrbitOffAxis, hp, clampedRamp_eq_one_of_le hx]

theorem orthonormalFrame_isSmoothOn_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) :=
  ⟨((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1, (Fact.out : CoverCoordinateDeckProperties).1.contDiffOn.mono (subset_univ _),
    fun x _ => (Fact.out : CoverCoordinateDeckProperties).1.isInvertible x (mem_univ _)⟩

theorem continuousOn_defectDensity [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] {ρ : ℝ} {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c (tube ρ)) :
    ContinuousOn (frameDefectDensity branchedCoverMetric.orthonormalFrame c) (tube ρ) := by
  have := ((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) 0 c (orthonormalFrame_isSmoothOn_tube ρ) contDiffOn_const hc
    (fun x _ g _ v => by simp)).2.2.1
  exact this.continuousOn

theorem continuousOn_framedDistSeedOrbit [Fact RightHandSideProperties] {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} (hc : ContinuousOn c U) (hU : ∀ x ∈ U, planeComplexCoord x ≠ 0) :
    ContinuousOn (fun x => framedDistSeedOrbit x (c x).snd) U := by
  have h : ContinuousOn (fun p : RealFourSpace × MatterSpace => framedDistSeedOrbit p.1 p.2) {p | planeComplexCoord p.1 ≠ 0} :=
    (Fact.out : RightHandSideProperties).2.2.2.2.2.2.1
  have hs : Continuous (fun w : FieldSpace => w.snd) := WithLp.continuous_snd 2 _ _
  have hp : ContinuousOn (fun x : RealFourSpace => ((x, (c x).snd) : RealFourSpace × MatterSpace)) U :=
    continuousOn_id.prodMk (hs.comp_continuousOn hc)
  have hm : MapsTo (fun x : RealFourSpace => ((x, (c x).snd) : RealFourSpace × MatterSpace)) U {p : RealFourSpace × MatterSpace | planeComplexCoord p.1 ≠ 0} :=
    fun x hx => hU x hx
  have := h.comp hp hm
  exact this.congr (fun x _ => by simp only [Function.comp_apply])

theorem continuousOn_defectAddSqDistSeedOrbit [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact RightHandSideProperties] {ρ : ℝ} {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContinuousOn (defectAddSqDistSeedOrbit c) {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ} := by
  have hsub : {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ} ⊆ tube ρ := fun x hx => hx.2
  have h1 := (continuousOn_defectDensity hc).mono hsub
  have h2 := continuousOn_framedDistSeedOrbit (hc.continuousOn.mono hsub) (fun x hx => complexCoord_ne_zero_of_pos (by linarith [hx.1]))
  exact h1.add (h2.pow 2)

theorem continuousOn_cutoffEnergyDensity [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] [Fact RightHandSideProperties] {ρ : ℝ} {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContinuousOn (cutoffEnergyDensity c) (tube ρ) := by
  have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  intro x hx
  by_cases hs : threeHalvesRadius x < 3 / 2
  · have hev : cutoffEnergyDensity c =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hsR.continuousAt.eventually (gt_mem_nhds hs)] with y hy
      simp [cutoffEnergyDensity, clampedRamp_eq_zero_of_le hy.le]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · push Not at hs
    have hU : IsOpen (tube ρ ∩ {y | 1 < threeHalvesRadius y}) :=
      ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1.inter (isOpen_lt continuous_const hsR)
    have hxU : x ∈ tube ρ ∩ {y | 1 < threeHalvesRadius y} := ⟨hx, by simp; linarith⟩
    have hg : ContinuousOn (distSeedOrbitOffAxis c) (tube ρ ∩ {y | 1 < threeHalvesRadius y}) := by
      have h2 := continuousOn_framedDistSeedOrbit (hc.continuousOn.mono inter_subset_left)
        (fun y hy => complexCoord_ne_zero_of_pos (x := y) (by linarith [(show 1 < threeHalvesRadius y from hy.2)]))
      refine h2.congr fun y hy => ?_
      simp [distSeedOrbitOffAxis, complexCoord_ne_zero_of_pos (by linarith [(show 1 < threeHalvesRadius y from hy.2)] : 0 < threeHalvesRadius y)]
    have hc' : ContinuousOn (cutoffEnergyDensity c) (tube ρ ∩ {y | 1 < threeHalvesRadius y}) :=
      ((continuous_clampedRamp.comp hsR).continuousOn).mul (((continuousOn_defectDensity hc).mono inter_subset_left).add (hg.pow 2))
    exact ((hc'.continuousAt (hU.mem_nhds hxU)).continuousWithinAt)

theorem cutoffEnergyDensity_isDeckInvariant [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorDeckEquivariance] [Fact OrthonormalFrameIsTubeBackground] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2}
    {c : RealFourSpace → FieldSpace} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : ContDiffOn ℝ ∞ c (tube ρ)) (he : IsDeckEquivariantField L ρ h c) :
    IsDeckInvariant L ρ (cutoffEnergyDensity c) := by
  have hE := ((Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame 0 ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ)).2 h hh c hc he
  have hd := hE.1
  have hg := hE.2.2.2.1
  have hs := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.1
  intro x hx
  refine ⟨?_, ?_⟩
  · simp only [cutoffEnergyDensity, distSeedOrbitOffAxis]
    rw [show threeHalvesRadius (L.screwMotion x) = threeHalvesRadius x from (hs 1 0 x).1, (hd x hx).1]
    have := (hg x hx).1
    simp only at this
    rw [this]
  · simp only [cutoffEnergyDensity, distSeedOrbitOffAxis]
    rw [show threeHalvesRadius (L.translation x) = threeHalvesRadius x from (hs 0 1 x).1, (hd x hx).2]
    have := (hg x hx).2
    simp only at this
    rw [this]

end CutoffEnergyDensity
end MonopoleEquations
