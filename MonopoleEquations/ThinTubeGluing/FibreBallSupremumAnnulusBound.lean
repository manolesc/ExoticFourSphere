import MonopoleEquations.ThinTubeGluing.FibreBallSupremum
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreBallSupremum
open PlanarFieldEquations DeckPeriodicTubeSolutions

def fibreBallSupNorm (Nz : ℂ → MatterSpace → EquationSpace) (x : RealFourSpace) : ℝ := supClosedBallTen fun v => ‖rhsFromZetaFrame Nz x v‖

theorem setIntegral_sq_fibreBallSupNorm_le_annulus [Fact CoverCoordinateDeckProperties] (Nz : ℂ → MatterSpace → EquationSpace) (om : ℂ → ℝ) (hom : Continuous om) (R₁ R₂ : ℝ)
    (hGc : Continuous (fibreBallSupNorm Nz)) (hG0 : ∀ x, 0 ≤ fibreBallSupNorm Nz x) (hGom : ∀ x, fibreBallSupNorm Nz x ≤ om (threeHalvesPow (planeComplexCoord x))) :
    (∫ z in {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < R₂}, fibreBallSupNorm Nz (ofCoords z 0 0) ^ 2 * branchedCoverMetric.volumeDensity z) ≤
      ∫ u in {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ R₂}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u := by
  obtain ⟨-, hvol, hvc, -, -, hsR, hpz, -, -, hpt, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hzn : ∀ z : ℂ, ‖threeHalvesPow z‖ = ‖z‖ ^ (3 / 2 : ℝ) := fun z => by
    have := (hsR (ofCoords z 0 0)).1
    simp only [threeHalvesRadius, (hpz z 0 0).1] at this
    exact this
  have hptc : Continuous fun z : ℂ => ofCoords z 0 0 :=
    hpt.continuous.comp (continuous_id.prodMk continuous_const : Continuous fun z : ℂ => (z, ((0 : ℝ), (0 : ℝ))))
  have hvolc : Continuous branchedCoverMetric.volumeDensity := by
    refine (hvc.comp hptc).congr fun z => ?_
    simp only [Function.comp_apply, (hpz z 0 0).1]
  have hvol0 : ∀ z, 0 ≤ branchedCoverMetric.volumeDensity z := fun z => by
    have := (hvol (ofCoords z 0 0)).2
    rw [(hpz z 0 0).1] at this
    exact this.le
  set r := max 1 R₂
  have hsub : {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ R₂} ⊆ closedBall 0 r := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hc
    rw [not_le] at hc
    have h1z : 1 ≤ ‖z‖ := (le_max_left _ _).trans hc.le
    have : ‖z‖ ≤ ‖threeHalvesPow z‖ := by
      rw [hzn]
      calc ‖z‖ = ‖z‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖z‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1z (by norm_num)
    linarith [hz.2, le_max_right 1 R₂]
  have hzm : Measurable threeHalvesPow := by unfold threeHalvesPow; exact measurable_id.pow_const _
  have hm : Measurable fun z : ℂ => ‖threeHalvesPow z‖ := hzm.norm
  have hA : MeasurableSet {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < R₂} := by
    rw [setOf_and]; exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hB : MeasurableSet {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ ≤ R₂} := by
    rw [setOf_and]; exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hAB : {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < R₂} ⊆ {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ ≤ R₂} :=
    fun z hz => ⟨hz.1, hz.2.le⟩
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) R₂).exists_bound_of_continuousOn hom.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hvolc.continuousOn
  have hhi : IntegrableOn (fun u => om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u) {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ R₂} := by
    refine Measure.integrableOn_of_bounded (M := C1 ^ 2 * C2)
      ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne ?_ ?_
    · exact (((hom.measurable.comp hzm).pow_const 2).mul hvolc.measurable).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hB fun z hz => ?_
      have hz1 : threeHalvesPow z ∈ closedBall (0 : ℂ) R₂ := by rw [mem_closedBall, dist_zero_right]; exact hz.2
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC1 _ hz1) 2) (hC2 _ (hsub hz)) (norm_nonneg _)
        (by positivity)
  have hgc : Continuous fun z => fibreBallSupNorm Nz (ofCoords z 0 0) ^ 2 * branchedCoverMetric.volumeDensity z := ((hGc.comp hptc).pow 2).mul hvolc
  have hgi : IntegrableOn (fun z => fibreBallSupNorm Nz (ofCoords z 0 0) ^ 2 * branchedCoverMetric.volumeDensity z) {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < R₂} :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set (hAB.trans hsub)
  calc _ ≤ ∫ u in {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ < R₂}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u :=
        setIntegral_mono_on hgi (hhi.mono_set hAB) hA fun z _ => by
          have h := hGom (ofCoords z 0 0)
          rw [(hpz z 0 0).1] at h
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hG0 _) h 2) (hvol0 z)
    _ ≤ _ := setIntegral_mono_set hhi
        (ae_restrict_of_forall_mem hB fun z _ => mul_nonneg (sq_nonneg _) (hvol0 z)) hAB.eventuallyLE

end FibreBallSupremum
end MonopoleEquations
