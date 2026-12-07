import MonopoleEquations.WeightedAnalysis.FiberWarpLogDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem tauAt_mem_Icc (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 :=
  ((hM.2.2.2.2.2.2 D hD).2.2.2.1 s).1

theorem doubledLengthScale_pos (hM : WeightProperties) (w : ℂ) : 0 < doubledLengthScale w := (hM.2.2.2.2.2.1 w).2.2.2.1

theorem modelWeight_pos (hG : ScaleFunctionsProperties) (hM : WeightProperties) (a : ℝ) (w : ℂ) : 0 < modelWeight a w :=
  mul_pos (Real.sqrt_pos.2 (div_pos (slowWeight_pos hG w) (lengthScale_pos hG w)))
    (Real.rpow_pos_of_pos (doubledLengthScale_pos hM w) a)

theorem eventually_mem_puncturedPlane_and_norm_lt {z : ℂ} (hz : z ∈ originComplement) (h4 : ‖z‖ < 1 / 4) :
    ∀ᶠ w in 𝓝 z, w ∈ originComplement ∧ ‖w‖ < 1 / 4 :=
  (isOpen_puncturedPlane.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, h4⟩

theorem eventually_one_lt_norm {z : ℂ} (h1 : 1 < ‖z‖) : ∀ᶠ w in 𝓝 z, 1 < ‖w‖ :=
  (isOpen_lt continuous_const continuous_norm).mem_nhds h1

theorem lengthScale_eq_norm_of_norm_lt (hG : ScaleFunctionsProperties) {w : ℂ} (hw : w ∈ originComplement) (h4 : ‖w‖ < 1 / 4) : lengthScale w = ‖w‖ :=
  ((hG.2.2.2.1 w hw).2.2 (by linarith)).1

theorem doubledLengthScale_eq_two_mul_norm (hM : WeightProperties) {w : ℂ} (hw : w ∈ originComplement) (h4 : ‖w‖ < 1 / 4) : doubledLengthScale w = 2 * ‖w‖ :=
  (hM.2.2.2.2.2.1 w).2.2.2.2.2.2.1 hw h4.le

theorem lengthScale_eq_one_of_one_lt_norm (hG : ScaleFunctionsProperties) {w : ℂ} (h1 : 1 < ‖w‖) : lengthScale w = 1 :=
  ((hG.2.2.1 w).2.2.2.2.2.2 h1.le).1

theorem doubledLengthScale_eq_one_of_one_lt_norm (hM : WeightProperties) {w : ℂ} (h1 : 1 < ‖w‖) : doubledLengthScale w = 1 :=
  (hM.2.2.2.2.2.1 w).2.2.2.2.2.1 (by linarith)

theorem fiberWarpProduct_eq_coshWeight_of_one_lt_norm (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {w : ℂ} (h1 : 1 < ‖w‖) :
    (warpedMetric τ).fiberWarpProduct w = coshWeight w := by
  have h := ((hZ.2.2.2.2.2.1 τ hτ).2.2.2.2 w).1 h1.le
  show (warpedMetric τ).firstFiberWarp w * (warpedMetric τ).secondFiberWarp w = _
  rw [h.2.1, h.2.2]; rfl

theorem partialLogDeriv_modelWeight_of_norm_lt (hG : ScaleFunctionsProperties) (hM : WeightProperties) (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ originComplement) (h4 : ‖z‖ < 1 / 4) (c : ℝ) (j : Fin 2) :
    partialLogDeriv (modelWeight c) z j = 1 / 2 * logWeightDeriv τ z 0 (coordDirection j) + (c - 1 / 2) * logWeightDeriv τ z 3 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := modelWeight c) (logWeights τ) (logWeightDeriv τ z) (hasFDerivAt_logWeights hG hZ hτ hz) (c * Real.log 2)
    ![1 / 2, 0, 0, c - 1 / 2] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]
  · filter_upwards [eventually_mem_puncturedPlane_and_norm_lt hz h4] with w hw
    refine ⟨modelWeight_pos hG hM c w, ?_⟩
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw.1
    unfold ModelDeformationComplex.modelWeight
    rw [log_sqrt_div_mul_rpow (slowWeight_pos hG w) (lengthScale_pos hG w) (doubledLengthScale_pos hM w), lengthScale_eq_norm_of_norm_lt hG hw.1 hw.2,
      doubledLengthScale_eq_two_mul_norm hM hw.1 hw.2, Real.log_mul two_ne_zero hn.ne']
    simp [logWeights, Fin.sum_univ_four]; ring

theorem partialLogDeriv_modelWeight_of_one_lt_norm (hG : ScaleFunctionsProperties) (hM : WeightProperties) (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ originComplement) (h1 : 1 < ‖z‖) (c : ℝ) (j : Fin 2) :
    partialLogDeriv (modelWeight c) z j = 1 / 2 * logWeightDeriv τ z 0 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := modelWeight c) (logWeights τ) (logWeightDeriv τ z) (hasFDerivAt_logWeights hG hZ hτ hz) 0 ![1 / 2, 0, 0, 0] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]
  · filter_upwards [eventually_one_lt_norm h1] with w hw
    refine ⟨modelWeight_pos hG hM c w, ?_⟩
    unfold ModelDeformationComplex.modelWeight
    rw [log_sqrt_div_mul_rpow (slowWeight_pos hG w) (lengthScale_pos hG w) (doubledLengthScale_pos hM w), lengthScale_eq_one_of_one_lt_norm hG hw, doubledLengthScale_eq_one_of_one_lt_norm hM hw]
    simp [logWeights, Fin.sum_univ_four]

theorem pairingRatio_pos (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (w : ℂ) :
    0 < D.pairingRatio s w := by
  unfold CouplingPath.pairingRatio
  have := fiberWarpProduct_warpedMetric_pos hZ (tauAt_mem_Icc hM hD s) w
  have := slowWeight_pos hG w
  have := coshWeight_pos w
  change 0 < (slowWeight w ^ 2)⁻¹ * (warpedMetric (D.path.tauAt s)).fiberWarpProduct w / coshWeight w
  positivity

theorem weightedPairingRatio_pos (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (w : ℂ) :
    0 < D.weightedPairingRatio s w := mul_pos (pairingRatio_pos hG hZ hM hD s w) (Real.rpow_pos_of_pos (doubledLengthScale_pos hM w) _)

theorem log_pairingRatio (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (w : ℂ) :
    Real.log (D.pairingRatio s w) = -2 * Real.log (slowWeight w) + Real.log ((warpedMetric (D.path.tauAt s)).fiberWarpProduct w) - Real.log (coshWeight w) :=
  log_inv_sq_mul_div (slowWeight_pos hG w) (fiberWarpProduct_warpedMetric_pos hZ (tauAt_mem_Icc hM hD s) w) (coshWeight_pos w)

theorem log_weightedPairingRatio (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (w : ℂ) :
    Real.log (D.weightedPairingRatio s w) = -2 * Real.log (slowWeight w) + Real.log ((warpedMetric (D.path.tauAt s)).fiberWarpProduct w) - Real.log (coshWeight w) +
      2 / 10 * Real.log (doubledLengthScale w) :=
  log_inv_sq_mul_div_mul_rpow (slowWeight_pos hG w) (fiberWarpProduct_warpedMetric_pos hZ (tauAt_mem_Icc hM hD s) w) (coshWeight_pos w) (doubledLengthScale_pos hM w)

theorem partialLogDeriv_pairingRatio (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ}
    (hz : z ∈ originComplement) (j : Fin 2) :
    partialLogDeriv (D.pairingRatio s) z j = -2 * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j) + logWeightDeriv (D.path.tauAt s) z 1 (coordDirection j) -
      logWeightDeriv (D.path.tauAt s) z 2 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := D.pairingRatio s) (logWeights (D.path.tauAt s)) (logWeightDeriv (D.path.tauAt s) z)
    (hasFDerivAt_logWeights hG hZ (tauAt_mem_Icc hM hD s) hz) 0 ![-2, 1, -1, 0] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]; ring
  · filter_upwards with w
    refine ⟨pairingRatio_pos hG hZ hM hD s w, ?_⟩
    rw [log_pairingRatio hG hZ hM hD s w]
    simp [logWeights, Fin.sum_univ_four]; ring

theorem partialLogDeriv_weightedPairingRatio_of_norm_lt (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ}
    (hz : z ∈ originComplement) (h4 : ‖z‖ < 1 / 4) (j : Fin 2) :
    partialLogDeriv (D.weightedPairingRatio s) z j = -2 * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j) + logWeightDeriv (D.path.tauAt s) z 1 (coordDirection j) -
      logWeightDeriv (D.path.tauAt s) z 2 (coordDirection j) + 2 / 10 * logWeightDeriv (D.path.tauAt s) z 3 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := D.weightedPairingRatio s) (logWeights (D.path.tauAt s)) (logWeightDeriv (D.path.tauAt s) z)
    (hasFDerivAt_logWeights hG hZ (tauAt_mem_Icc hM hD s) hz) (2 / 10 * Real.log 2) ![-2, 1, -1, 2 / 10] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]; ring
  · filter_upwards [eventually_mem_puncturedPlane_and_norm_lt hz h4] with w hw
    refine ⟨weightedPairingRatio_pos hG hZ hM hD s w, ?_⟩
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw.1
    rw [log_weightedPairingRatio hG hZ hM hD s w, doubledLengthScale_eq_two_mul_norm hM hw.1 hw.2, Real.log_mul two_ne_zero hn.ne']
    simp [logWeights, Fin.sum_univ_four]; ring

theorem partialLogDeriv_pairingRatio_of_one_lt_norm (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ}
    (hz : z ∈ originComplement) (h1 : 1 < ‖z‖) (j : Fin 2) :
    partialLogDeriv (D.pairingRatio s) z j = -2 * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := D.pairingRatio s) (logWeights (D.path.tauAt s)) (logWeightDeriv (D.path.tauAt s) z)
    (hasFDerivAt_logWeights hG hZ (tauAt_mem_Icc hM hD s) hz) 0 ![-2, 0, 0, 0] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]
  · filter_upwards [eventually_one_lt_norm h1] with w hw
    refine ⟨pairingRatio_pos hG hZ hM hD s w, ?_⟩
    rw [log_pairingRatio hG hZ hM hD s w, fiberWarpProduct_eq_coshWeight_of_one_lt_norm hZ (tauAt_mem_Icc hM hD s) hw]
    simp [logWeights, Fin.sum_univ_four]

theorem partialLogDeriv_weightedPairingRatio_of_one_lt_norm (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) (hM : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ}
    (hz : z ∈ originComplement) (h1 : 1 < ‖z‖) (j : Fin 2) :
    partialLogDeriv (D.weightedPairingRatio s) z j = -2 * logWeightDeriv (D.path.tauAt s) z 0 (coordDirection j) := by
  have h := partialLogDeriv_eq_sum_of_log_eq (f := D.weightedPairingRatio s) (logWeights (D.path.tauAt s)) (logWeightDeriv (D.path.tauAt s) z)
    (hasFDerivAt_logWeights hG hZ (tauAt_mem_Icc hM hD s) hz) 0 ![-2, 0, 0, 0] ?_ j
  · rw [h]; simp [Fin.sum_univ_four]
  · filter_upwards [eventually_one_lt_norm h1] with w hw
    refine ⟨weightedPairingRatio_pos hG hZ hM hD s w, ?_⟩
    rw [log_weightedPairingRatio hG hZ hM hD s w, fiberWarpProduct_eq_coshWeight_of_one_lt_norm hZ (tauAt_mem_Icc hM hD s) hw, doubledLengthScale_eq_one_of_one_lt_norm hM hw]
    simp [logWeights, Fin.sum_univ_four]

end WarpedMetricAsymptotics
end MonopoleEquations
