import MonopoleEquations.ThinTubeGluing.CutoffEnergyDensity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem volumeDensity_nonneg (e : Frame) (y : RealFourSpace) : 0 ≤ e.volumeDensity y := by
  unfold Frame.volumeDensity; positivity

theorem integral_energy_le_integral_defectAddSqDistSeedOrbit (D : LocalConfiguration 2 2 RepresentationSpace) (c : RealFourSpace → FieldSpace) (χ : RealFourSpace → RealFourSpace)
    (hpt : ∀ y ∈ ball (0 : RealFourSpace) 1, distSeedOrbit (D.spinor y) = framedDistSeedOrbit (χ y) (c (χ y)).snd ∧
      ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ frameDefectDensity branchedCoverMetric.orthonormalFrame c (χ y))
    {r : ℝ} (hr : r < 1) (hI : IntegrableOn (fun y => defectAddSqDistSeedOrbit c (χ y) * D.frame.volumeDensity y) (ball (0 : RealFourSpace) r)) :
    (∫ y in ball (0 : RealFourSpace) r, (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 +
      distSeedOrbit (D.spinor y) ^ 2) * D.frame.volumeDensity y) ≤ ∫ y in ball (0 : RealFourSpace) r, defectAddSqDistSeedOrbit c (χ y) * D.frame.volumeDensity y := by
  by_cases hE : IntegrableOn (fun y => (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 +
      distSeedOrbit (D.spinor y) ^ 2) * D.frame.volumeDensity y) (ball (0 : RealFourSpace) r)
  · refine setIntegral_mono_on hE hI measurableSet_ball fun y hy => ?_
    have hy1 : y ∈ ball (0 : RealFourSpace) 1 := ball_subset_ball hr.le hy
    obtain ⟨h1, h2⟩ := hpt y hy1
    refine mul_le_mul_of_nonneg_right ?_ (volumeDensity_nonneg _ _)
    rw [h1]; unfold defectAddSqDistSeedOrbit; linarith
  · rw [integral_undef hE]
    exact setIntegral_nonneg measurableSet_ball fun y _ =>
      mul_nonneg (defectAddSqDistSeedOrbit_nonneg c _) (volumeDensity_nonneg _ _)

theorem setIntegral_defectAddSqDistSeedOrbit_eq_cutoff [Fact CoverCoordinateDeckProperties] (c : RealFourSpace → FieldSpace) (x₀ : RealFourSpace) (p q : ℝ) (hs : 3 ≤ threeHalvesRadius x₀) :
    (∫ x in {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / p ∧ |x 3 - x₀ 3| ≤ 1 / q ∧
        threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}, defectAddSqDistSeedOrbit c x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
      ∫ x in {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / p ∧ |x 3 - x₀ 3| ≤ 1 / q ∧
        threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}, cutoffEnergyDensity c x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  have hc : IsClosed {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / p ∧ |x 3 - x₀ 3| ≤ 1 / q ∧
      threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1} := by
    simp only [ofPred_and]
    refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)))
      <;> fun_prop
  refine setIntegral_congr_fun hc.measurableSet fun x hx => ?_
  rw [cutoffEnergyDensity_eq_of_le c (by linarith [hx.2.2.1])]

theorem normalizedIntegral_cutoffEnergyDensity_eq [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (c : RealFourSpace → FieldSpace) {R₃ ρ₂ : ℝ} (hR : 2 ≤ R₃) :
    L.normalizedIntegral R₃ ρ₂ (cutoffEnergyDensity c) = L.normalizedIntegral R₃ ρ₂ (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame c x + framedDistSeedOrbit x (c x).snd ^ 2) := by
  have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  have hcell : MeasurableSet L.fundamentalCell := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.1
  have hm : MeasurableSet (L.fundamentalCell ∩ {x | R₃ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) := by
    refine hcell.inter ?_
    simp only [ofPred_and]
    exact (measurableSet_le measurable_const hsR.measurable).inter
      (measurableSet_lt hsR.measurable measurable_const)
  unfold DeckLattice.normalizedIntegral
  congr 1
  refine setIntegral_congr_fun hm fun x hx => ?_
  simp only
  rw [cutoffEnergyDensity_eq_of_le c (by linarith [hx.2.1]), defectAddSqDistSeedOrbit]

theorem four_mul_inv_add_mul_inv_add_mul_le {p q m s N M η R θ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm0 : 0 ≤ m) (hmθ : m ≤ θ)
    (hθ1 : θ ≤ 1) (hθ : θ ≤ η / (24 * M)) (hM : 0 < M) (hη : 0 < η) (hR : 8 * M / η ≤ R)
    (hs : R ≤ s) (hpq : s ≤ p * q) (hN0 : 0 ≤ N) (hNM : N ≤ M) :
    4 * (1 / p + m) * (1 / q + m) * N ≤ η := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hpq0 : 0 < p * q := by positivity
  have h1 : 1 / p * (1 / q) ≤ η / (8 * M) := by
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hpq0 (by positivity), one_mul]
    have : 8 * M ≤ η * R := by rw [div_le_iff₀ hη] at hR; linarith
    nlinarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  have hq1 : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
  have hp0 : 0 ≤ 1 / p := by positivity
  have hq0 : 0 ≤ 1 / q := by positivity
  have hX : (1 / p + m) * (1 / q + m) ≤ η / (4 * M) := by
    have e : (1 / p + m) * (1 / q + m) = 1 / p * (1 / q) + m * (1 / p) + m * (1 / q) + m * m := by ring
    have a1 : m * (1 / p) ≤ θ := by nlinarith
    have a2 : m * (1 / q) ≤ θ := by nlinarith
    have a3 : m * m ≤ θ := by nlinarith
    have : η / (8 * M) + 3 * (η / (24 * M)) = η / (4 * M) := by field_simp; ring
    linarith
  have hX0 : 0 ≤ (1 / p + m) * (1 / q + m) := by positivity
  calc 4 * (1 / p + m) * (1 / q + m) * N = 4 * ((1 / p + m) * (1 / q + m)) * N := by ring
    _ ≤ 4 * (η / (4 * M)) * M := by gcongr
    _ = η := by field_simp

end CutoffEnergyDensity
end MonopoleEquations
