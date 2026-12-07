import MonopoleEquations.ThinTubeGluing.CutoffPerturbedEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedCoverPerturbedEquations
namespace CutoffModelSolution

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem norm_firstRepBasePointAtOne_le [Fact SeedReferenceProperties] : ‖firstRepBasePointAtOne‖ ≤ 7 / 4 := by
  have h : ‖basePointSpinor‖ ^ 2 = 3 := (Fact.out : SeedReferenceProperties).2.2.1
  have h0 : 0 ≤ ‖basePointSpinor‖ := norm_nonneg _
  show ‖basePointSpinor‖ ≤ 7 / 4
  nlinarith

theorem le_norm_of_le_norm_rpow {R₁ : ℝ} (hR : 0 ≤ R₁) {u : ℂ} (h : R₁ ≤ ‖u‖ ^ (3 / 2 : ℝ)) : R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ := by
  have h1 := Real.rpow_le_rpow hR h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rwa [← Real.rpow_mul (norm_nonneg _), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h1

theorem volumeDensity_branchedCoverMetric_nonneg [Fact BranchedCoverMetricProperties] (u : ℂ) : 0 ≤ branchedCoverMetric.volumeDensity u := by
  have h := (Fact.out : BranchedCoverMetricProperties).1.fiberWarps_pos u (Set.mem_univ u)
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg h.1.le h.2.le)

end CutoffModelSolution

open CutoffModelSolution in
theorem modelSolutionCutoffExists [Fact ExistsEquivariantFrameFunction] [Fact ExistsOrbitTubularNeighborhood] [Fact RotatingSeedProperties] [Fact ExactTubeSeedProperties] [Fact SeedReferenceProperties] [Fact PlaneLiftCompatibility]
    [Fact FrameChangeActionProperties] [Fact WeightedGaugeGroupAction] [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact TypeClassificationProperties]
    [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] : ModelSolutionCutoffExists := by
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  obtain ⟨Fr, hFsm, hF10, hFeqv, hFsl, hFzK⟩ := (Fact.out : ExistsEquivariantFrameFunction) δ₀ n hT
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  have hδ₀' : δ₀ ≤ 1 / 10 := hT.radius_pos_and_le.2
  refine ⟨δ₀ / 2, by positivity, ?_⟩
  intro R₁ R₂ e y δ R zU c' hδ hM hW hX hD θ hθ
  obtain ⟨h6, h4, h2⟩ := six_le_and_add_four_le_of_isNormalizedModelSolution hM
  have hc := contDiffOn_and_equivariant_of_weightedConfiguration hW
  obtain ⟨MF, hMF0, hMF⟩ := exists_bound_iteratedFDeriv_of_eq_zero_outside_ball hFsm hF10 12
  obtain ⟨K, hKn, hK⟩ := exists_norm_iteratedFDeriv_cutoffError_le 12
  obtain ⟨K0, hK00, hK0⟩ := exists_norm_iteratedFDeriv_cutoffError_le 0
  set C := 2 ^ 12 * (MF + 1) * (K + 1) + 2 * ((MF + 1) * (K0 + 1)) ^ 2 + 1 with hC
  have hCpos : 0 < C := by positivity
  set θ' := min 1 (θ / C) with hθ'
  have hθ'0 : 0 < θ' := lt_min one_pos (div_pos hθ hCpos)
  have hθ'1 : θ' ≤ 1 := min_le_left _ _
  have hθ'C : θ' * C ≤ θ := by
    have := min_le_right 1 (θ / C); rw [← hθ', le_div_iff₀ hCpos] at this; exact this
  have hdec : ∀ j : ℕ, ∃ r : ℝ, ∀ z : ℂ, r ≤ ‖z‖ → iteratedFDerivNorm j (c' - hyperbolicProductSeed) z ≤ θ' := fun j => by
    obtain ⟨r, -, h1, -⟩ := hD j θ' hθ'0; exact ⟨r, h1⟩
  choose rr hrr using hdec
  set r1 := ∑ j ∈ Finset.range 13, |rr j|
  have hr1 : ∀ j ≤ 12, ∀ z : ℂ, r1 ≤ ‖z‖ → iteratedFDerivNorm j (c' - hyperbolicProductSeed) z ≤ θ' := fun j hj z hz =>
    hrr j z ((le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (rr i))
      (Finset.mem_range.mpr (by omega))).trans hz))
  obtain ⟨r0, hr02, -, hI0, hI0b⟩ := hD 0 θ' hθ'0
  refine ⟨max (max r1 r0) R + 1, ?_⟩
  intro ρ hρ
  have hm1 := le_max_left (max r1 r0) R
  have hm2 := le_max_right (max r1 r0) R
  have hm3 := le_max_left r1 r0
  have hm4 := le_max_right r1 r0
  have hρR : R ≤ ρ := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  have hddc := contDiff_tipCutoffDeviation hc.1
  have hEc := contDiff_cutoffError ρ hddc
  refine ⟨cutoffModelSolution ρ y zU, cutoffPerturbation Fr ρ c', ?_⟩
  have hEj : ∀ z, ∀ i ≤ 12, ‖iteratedFDeriv ℝ i (cutoffError ρ (tipCutoffDeviation c')) z‖ ≤ K * θ' := by
    intro z
    by_cases hz : ‖z‖ < ρ + 1 / 4
    · intro i _
      rw [((cutoffError_eventuallyEq_zero hρ0 _ hz).iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero_fun]
      simp only [Pi.zero_apply, norm_zero]; positivity
    · push_neg at hz
      apply hK ρ hρ1 (tipCutoffDeviation c') hddc z θ' hθ'1
      intro i hi
      have hn : 2 < ‖z‖ := by linarith
      rw [((tipCutoffDeviation_eventuallyEq_sub_seed (c' := c') hn).iteratedFDeriv ℝ i).eq_of_nhds]
      exact hr1 i hi z (by linarith)
  have hEpt : ∀ z : ℂ, (MF * ‖cutoffError ρ (tipCutoffDeviation c') z‖) ^ 2 ≤ ((MF + 1) * (K0 + 1)) ^ 2 *
      Set.indicator {z : ℂ | r0 ≤ ‖z‖} (fun z => ‖c' z - hyperbolicProductSeed z‖ ^ 2) z := by
    intro z
    by_cases hz : ‖z‖ < ρ + 1 / 4 ∨ ρ + 3 / 4 < ‖z‖
    · rw [cutoffError_eq_zero hρ0 _ hz, norm_zero, mul_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · push_neg at hz
      have hn : 2 ≤ ‖z‖ := by linarith
      have hdz : tipCutoffDeviation c' z = c' z - hyperbolicProductSeed z := by simp [tipCutoffDeviation, tipCutoff_eq_one_of_two_le_norm hn]
      have hd1 : ‖tipCutoffDeviation c' z‖ ≤ 1 := by
        have := hr1 0 (by norm_num) z (by linarith)
        simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero] at this
        rw [hdz]; exact this.trans hθ'1
      have hE := hK0 ρ hρ1 (tipCutoffDeviation c') hddc z ‖tipCutoffDeviation c' z‖ hd1
        (fun i hi => by rw [Nat.le_zero.mp hi, norm_iteratedFDeriv_zero]) 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at hE
      rw [Set.indicator_of_mem (show z ∈ {z : ℂ | r0 ≤ ‖z‖} by simp only [mem_setOf_eq]; linarith), ← hdz]
      have h1 : MF * ‖cutoffError ρ (tipCutoffDeviation c') z‖ ≤ (MF + 1) * (K0 + 1) * ‖tipCutoffDeviation c' z‖ := by
        calc MF * ‖cutoffError ρ (tipCutoffDeviation c') z‖ ≤ (MF + 1) * (K0 * ‖tipCutoffDeviation c' z‖) :=
              mul_le_mul (by linarith) hE (norm_nonneg _) (by linarith)
          _ ≤ (MF + 1) * (K0 + 1) * ‖tipCutoffDeviation c' z‖ := by nlinarith [norm_nonneg (tipCutoffDeviation c' z)]
      calc (MF * ‖cutoffError ρ (tipCutoffDeviation c') z‖) ^ 2 ≤ ((MF + 1) * (K0 + 1) * ‖tipCutoffDeviation c' z‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = _ := by ring
  refine ⟨hρR, ?_, ?_, ?_, contDiff_cutoffModelSolution hM.type_mem_typical hM.isEquivariantFiniteDefectSolution.contDiff hρ0, isThreefoldEquivariant_cutoffModelSolution hM.type_mem_typical hM.isEquivariantFiniteDefectSolution.isThreefoldEquivariant hρ0,
    fun u hu => cutoffModelSolution_eq_self_of_norm_le hρ0 (by linarith), fun u hu => cutoffModelSolution_eq_seed_of_le_norm hρ0 (by linarith),
    fun x hx => isUnitaryGauge_pullback_cutoffModelSolution hρ0 (hM.isUnitaryGauge_far x hx), ?_⟩
  · refine ⟨(hFsm.comp contDiff_snd).clm_apply (hEc.comp contDiff_fst), ?_, ?_, ?_⟩
    · intro z v h
      rcases h with h | h | h
      · simp [cutoffPerturbation, cutoffError_eq_zero hρ0 (tipCutoffDeviation c') (z := z) (Or.inl (by linarith))]
      · simp [cutoffPerturbation, cutoffError_eq_zero hρ0 (tipCutoffDeviation c') (z := z) (Or.inr (by linarith))]
      · simp [cutoffPerturbation, hF10 v h]
    · intro z g hg v; exact hFeqv g hg v _
    · intro z v; simp only [cutoffPerturbation]; rw [cutoffError_eq_equationSymmetryAction_neg hM hW hX hρR z, hFzK]
  · intro z v j hj
    refine (norm_iteratedFDeriv_prod_apply_le_of_bounds hFsm hEc 12 hMF (z, v) (hEj z) j hj).trans ?_
    have : 2 ^ 12 * MF * (K * θ') ≤ θ' * C := by
      rw [hC]; nlinarith [sq_nonneg ((MF + 1) * (K0 + 1)), mul_nonneg hMF0 hKn]
    linarith
  · refine ⟨fun z => MF * ‖cutoffError ρ (tipCutoffDeviation c') z‖, continuous_const.mul hEc.continuous.norm, ?_, ?_⟩
    · intro z v j hj
      rw [Nat.le_zero.mp hj, norm_iteratedFDeriv_zero]
      simp only [cutoffPerturbation]
      have h0 := hMF v 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      exact ((Fr v).le_opNorm _).trans (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
    · set G := Set.indicator {z : ℂ | r0 ≤ ‖z‖} (fun z => ‖c' z - hyperbolicProductSeed z‖ ^ 2) with hG
      have hGm : MeasurableSet {z : ℂ | r0 ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
      have hG0 : ∀ z, 0 ≤ G z := fun z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      have hG1 : ∀ z : ℂ, ‖z‖ < 1 → G z = 0 := fun z hz =>
        Set.indicator_of_notMem (show z ∉ {z : ℂ | r0 ≤ ‖z‖} by simp only [mem_setOf_eq, not_le]; linarith) _
      have hWG : (fun z => coshWeight z * G z) = Set.indicator {z : ℂ | r0 ≤ ‖z‖}
          (fun z => coshWeight z * iteratedFDerivNorm 0 (c' - hyperbolicProductSeed) z ^ 2) := by
        funext z
        by_cases hz : z ∈ {z : ℂ | r0 ≤ ‖z‖}
        · rw [hG, Set.indicator_of_mem hz, Set.indicator_of_mem hz, iteratedFDerivNorm, norm_iteratedFDeriv_zero]; rfl
        · rw [hG, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
      have hGi : Integrable (fun z => coshWeight z * G z) := by
        rw [hWG, integrable_indicator_iff hGm]; exact hI0
      have hGb : ∫ z, coshWeight z * G z ≤ θ' := by
        rw [hWG, integral_indicator hGm]; exact hI0b
      obtain ⟨hFi, hFb⟩ := CutoffModelSolution.integral_comp_threeHalvesPow_mul_volumeDensity_le hG0 hG1 hGi
      set c2 := ((MF + 1) * (K0 + 1)) ^ 2
      have hgi : Integrable (fun u => c2 * (G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u)) := hFi.const_mul _
      calc ∫ u in {u : ℂ | ρ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ ρ + 1}, (MF * ‖cutoffError ρ (tipCutoffDeviation c') (threeHalvesPow u)‖) ^ 2 * branchedCoverMetric.volumeDensity u
          ≤ ∫ u in {u : ℂ | ρ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ ρ + 1}, c2 * (G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u) := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (volumeDensity_branchedCoverMetric_nonneg u))
              hgi.integrableOn (Eventually.of_forall fun u => ?_)
            calc (MF * ‖cutoffError ρ (tipCutoffDeviation c') (threeHalvesPow u)‖) ^ 2 * branchedCoverMetric.volumeDensity u ≤ c2 * G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u :=
                  mul_le_mul_of_nonneg_right (hEpt (threeHalvesPow u)) (volumeDensity_branchedCoverMetric_nonneg u)
              _ = c2 * (G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u) := by ring
        _ ≤ ∫ u, c2 * (G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u) :=
            setIntegral_le_integral hgi (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _)
              (mul_nonneg (hG0 _) (volumeDensity_branchedCoverMetric_nonneg u)))
        _ = c2 * ∫ u, G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u := integral_const_mul _ _
        _ ≤ c2 * (2 * θ') := mul_le_mul_of_nonneg_left (hFb.trans (by linarith)) (sq_nonneg _)
        _ ≤ θ' * C := by rw [hC]; nlinarith [mul_nonneg hMF0 hKn]
        _ ≤ θ := hθ'C
  · have hZsm := contDiff_cutoffModelSolution hM.type_mem_typical hM.isEquivariantFiniteDefectSolution.contDiff hρ0
    have hUp := (Fact.out : PlaneLiftCompatibility) (cutoffModelSolution ρ y zU) hZsm
    refine ⟨hUp.1.contDiffOn, fun x _ => ?_⟩
    have hbd : ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → ‖(cutoffModelSolution ρ y zU u).snd‖ ≤ 2 := by
      intro u hu
      by_cases hu' : ‖threeHalvesPow u‖ ≤ ρ + 1 / 4
      · rw [cutoffModelSolution_eq_self_of_norm_le hρ0 hu']
        exact hM.isEquivariantFiniteDefectSolution.norm_snd_le_two u (le_norm_of_le_norm_rpow (by linarith [hM.radius_bounds.1]) (by rw [← norm_threeHalvesPow]; exact hu))
      · push_neg at hu'
        have hx : R - 2 ≤ threeHalvesRadius (complexEmbedding u) := by
          show R - 2 ≤ ‖threeHalvesPow (planeComplexCoord (complexEmbedding u))‖; rw [complexCoord_complexEmbedding]; linarith
        obtain ⟨⟨φ, -, hφn, hφe⟩, -⟩ := isUnitaryGauge_pullback_cutoffModelSolution (ρ := ρ) hρ0 (hM.isUnitaryGauge_far (complexEmbedding u) hx)
        have hS : (cutoffModelSolution ρ y zU u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) (firstRepBasePointAtOne + φ) := by
          have := hφe; simp only [pullback, complexCoord_complexEmbedding] at this; exact this
        rw [hS, norm_positiveAction_of_mem_unitary (show branchedFrameChange y u ∈ unitary (SpinGaugeMonoid 2 2) from rotationLift_mem_unitary _ (torusExp_mem_unitary _ _))]
        calc ‖firstRepBasePointAtOne + φ‖ ≤ ‖firstRepBasePointAtOne‖ + ‖φ‖ := norm_add_le _ _
          _ ≤ 2 := by linarith [norm_firstRepBasePointAtOne_le]
    have h := (hUp.2.2.2.2.2.2.2 R₁ R₂ e hM.radius_bounds.1 hM.perturbation_admissible hbd).1 x
    rw [perturbedEquations_cutoffModelSolution_eq_rhsFromZetaFrame hM hW hX hρR hδ hFeqv hFsl x] at h
    have hq : rhsFromZetaFrame (fibreCutoffPolynomial e + cutoffPerturbation Fr ρ c') x (pullback (cutoffModelSolution ρ y zU) x).snd =
        rhsFromZetaFrame (fibreCutoffPolynomial e) x (pullback (cutoffModelSolution ρ y zU) x).snd + rhsFromZetaFrame (cutoffPerturbation Fr ρ c') x (pullback (cutoffModelSolution ρ y zU) x).snd := by
      simp [rhsFromZetaFrame, map_add]
    rw [hq]
    exact (sub_eq_iff_eq_add').mp h

instance instFactModelSolutionCutoffExists
    [Fact ExistsEquivariantFrameFunction] [Fact ExistsOrbitTubularNeighborhood] [Fact RotatingSeedProperties] [Fact ExactTubeSeedProperties] [Fact SeedReferenceProperties] [Fact PlaneLiftCompatibility]
    [Fact FrameChangeActionProperties] [Fact WeightedGaugeGroupAction] [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties] [Fact GaugeActionCoordFormulas] [Fact TypeClassificationProperties]
    [Fact DeformationOperatorCalculus] [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] : Fact ModelSolutionCutoffExists := ⟨modelSolutionCutoffExists⟩

end MonopoleEquations
