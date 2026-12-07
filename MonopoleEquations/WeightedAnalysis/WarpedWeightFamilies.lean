import MonopoleEquations.WeightedAnalysis.WarpExponentBounds
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricWeights
open WeightedPuncturedPlane ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane

section
variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledJetCalculus]

theorem isWeightFamily_firstFiberWarp_warpedMetricAt {D : CouplingPath} (hD : D.IsAdmissible) : IsWeightFamily fun s => (D.warpedMetricAt s).firstFiberWarp := by
  have e : ∀ s z, (D.warpedMetricAt s).firstFiberWarp z =
      Real.cosh z.re - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.re - 1)) := by
    intro s z
    show 1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.re - 1) = _
    ring
  have hpos : ∀ s z, 1 ≤ Real.cosh z.re - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.re - 1)) :=
    fun s z => by rw [← e]; exact (firstFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z).1
  have hdom : ∀ s z, Real.cosh z.re ≤
      Real.cosh 1 * (Real.cosh z.re - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.re - 1))) :=
    fun s z => by rw [← e]; exact (firstFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z).2.2
  have h := isWeightFamily_sub_mul (f := fun z : ℂ => Real.cosh z.re) (b := fun s => 1 - D.path.tauAt s)
    (h := fun z : ℂ => PlanarFieldEquations.radialCutoff z * (Real.cosh z.re - 1)) isWeight_cosh_re (contDiff_const.sub (contDiff_tauAt D.path))
    ((contDiff_cutoff : ContDiff ℝ ∞ PlanarFieldEquations.radialCutoff).mul
      ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).sub contDiff_const)) hasCompactSupport_radialCutoff_mul_cosh_re_sub_one hpos hdom
  exact isWeightFamily_congr h fun s z => (e s z).symm

theorem isWeightFamily_secondFiberWarp_warpedMetricAt {D : CouplingPath} (hD : D.IsAdmissible) : IsWeightFamily fun s => (D.warpedMetricAt s).secondFiberWarp := by
  have e : ∀ s z, (D.warpedMetricAt s).secondFiberWarp z =
      Real.cosh z.im - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.im - 1)) := by
    intro s z
    show 1 + (1 - (1 - D.path.tauAt s) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.im - 1) = _
    ring
  have hpos : ∀ s z, 1 ≤ Real.cosh z.im - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.im - 1)) :=
    fun s z => by rw [← e]; exact (secondFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z).1
  have hdom : ∀ s z, Real.cosh z.im ≤
      Real.cosh 1 * (Real.cosh z.im - (1 - D.path.tauAt s) * (PlanarFieldEquations.radialCutoff z * (Real.cosh z.im - 1))) :=
    fun s z => by rw [← e]; exact (secondFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z).2.2
  have h := isWeightFamily_sub_mul (f := fun z : ℂ => Real.cosh z.im) (b := fun s => 1 - D.path.tauAt s)
    (h := fun z : ℂ => PlanarFieldEquations.radialCutoff z * (Real.cosh z.im - 1)) isWeight_cosh_im (contDiff_const.sub (contDiff_tauAt D.path))
    ((contDiff_cutoff : ContDiff ℝ ∞ PlanarFieldEquations.radialCutoff).mul
      ((Real.contDiff_cosh.comp Complex.imCLM.contDiff).sub contDiff_const)) hasCompactSupport_radialCutoff_mul_cosh_im_sub_one hpos hdom
  exact isWeightFamily_congr h fun s z => (e s z).symm

theorem isWeightFamily_fiberWarpProduct {D : CouplingPath} (hD : D.IsAdmissible) : IsWeightFamily fun s => (D.warpedMetricAt s).fiberWarpProduct :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_firstFiberWarp_warpedMetricAt hD) (isWeightFamily_secondFiberWarp_warpedMetricAt hD)) fun _ _ => rfl

theorem isWeightFamily_commonWeight (D : CouplingPath) : IsWeightFamily D.commonWeight :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_mul (isWeightFamily_const (isWeight_inv isWeight_slowWeight))
    (isWeightFamily_lengthScale_rpow (a := fun s => -D.coneExponentAt s) (contDiff_coneExponentAt D).neg)) (isWeightFamily_const (isWeight_inv isWeight_sqrt_coshWeight))) fun s z => by
    simp only [CouplingPath.commonWeight, mul_inv, Real.rpow_neg (lengthScale_pos z).le]
theorem isWeightFamily_commonWeight_mul_lengthScale_rpow (D : CouplingPath) {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) : IsWeightFamily fun s z => D.commonWeight s z * doubledLengthScale z ^ e s :=
  isWeightFamily_mul (isWeightFamily_commonWeight D) (isWeightFamily_doubledLengthScale_rpow he)
theorem isWeightFamily_commonWeight_mul_lengthScale_rpow_inv (D : CouplingPath) {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
    IsWeightFamily fun s z => (D.commonWeight s z * doubledLengthScale z ^ e s)⁻¹ :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_mul (isWeightFamily_mul (isWeightFamily_const isWeight_slowWeight) (isWeightFamily_lengthScale_rpow (contDiff_coneExponentAt D)))
    (isWeightFamily_const isWeight_sqrt_coshWeight)) (isWeightFamily_doubledLengthScale_rpow (a := fun s => -e s) he.neg)) fun s z => by
    simp only [CouplingPath.commonWeight, mul_inv, inv_inv, Real.rpow_neg (doubledLengthScale_pos z).le]

theorem isWeight_slowWeight_sq : IsWeight fun z => slowWeight z ^ 2 := isWeight_congr (isWeight_mul isWeight_slowWeight isWeight_slowWeight) fun z => (sq (slowWeight z)).symm
theorem isWeightFamily_commonDualWeight (D : CouplingPath) : IsWeightFamily D.commonDualWeight :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_mul (isWeightFamily_const isWeight_slowWeight_sq)
    (isWeightFamily_lengthScale_rpow (a := fun s => 2 * D.coneExponentAt s) (contDiff_const.mul (contDiff_coneExponentAt D)))) (isWeightFamily_const isWeight_sqrt_coshWeight))
    fun _ _ => rfl
theorem isWeightFamily_commonDualWeight_mul_lengthScale_rpow (D : CouplingPath) {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) : IsWeightFamily fun s z => D.commonDualWeight s z * doubledLengthScale z ^ e s :=
  isWeightFamily_mul (isWeightFamily_commonDualWeight D) (isWeightFamily_doubledLengthScale_rpow he)

theorem isWeightFamily_baseConnectionWeight (D : CouplingPath) : IsWeightFamily D.baseConnectionWeight := isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow D (e := fun _ => 1 / 10) contDiff_const) fun _ _ => rfl
theorem isWeightFamily_fiberConnectionWeight (D : CouplingPath) : IsWeightFamily D.fiberConnectionWeight :=
  isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow D (e := fun s => D.coneExponentAt s - 1 / 10) ((contDiff_coneExponentAt D).sub contDiff_const)) fun _ _ => rfl
theorem isWeightFamily_spinorWeight (D : CouplingPath) : IsWeightFamily D.spinorWeight :=
  isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow D (e := fun s => D.coneExponentAt s / 2) ((contDiff_coneExponentAt D).div_const 2)) fun _ _ => rfl
theorem isWeightFamily_baseConnectionWeight_inv (D : CouplingPath) : IsWeightFamily fun s z => (D.baseConnectionWeight s z)⁻¹ :=
  isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow_inv D (e := fun _ => 1 / 10) contDiff_const) fun _ _ => rfl
theorem isWeightFamily_fiberConnectionWeight_inv (D : CouplingPath) : IsWeightFamily fun s z => (D.fiberConnectionWeight s z)⁻¹ :=
  isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow_inv D (e := fun s => D.coneExponentAt s - 1 / 10) ((contDiff_coneExponentAt D).sub contDiff_const)) fun _ _ => rfl
theorem isWeightFamily_spinorWeight_inv (D : CouplingPath) : IsWeightFamily fun s z => (D.spinorWeight s z)⁻¹ :=
  isWeightFamily_congr (isWeightFamily_commonWeight_mul_lengthScale_rpow_inv D (e := fun s => D.coneExponentAt s / 2) ((contDiff_coneExponentAt D).div_const 2)) fun _ _ => rfl
theorem isWeightFamily_baseConnectionDualWeight (D : CouplingPath) : IsWeightFamily D.baseConnectionDualWeight :=
  isWeightFamily_congr (isWeightFamily_commonDualWeight_mul_lengthScale_rpow D (e := fun _ => -(1 / 10)) contDiff_const) fun _ _ => rfl
theorem isWeightFamily_fiberConnectionDualWeight (D : CouplingPath) : IsWeightFamily D.fiberConnectionDualWeight :=
  isWeightFamily_congr (isWeightFamily_commonDualWeight_mul_lengthScale_rpow D (e := fun s => 1 / 10 - D.coneExponentAt s) (contDiff_const.sub (contDiff_coneExponentAt D))) fun _ _ => rfl
theorem isWeightFamily_spinorDualWeight (D : CouplingPath) : IsWeightFamily D.spinorDualWeight :=
  isWeightFamily_congr (isWeightFamily_commonDualWeight_mul_lengthScale_rpow D (e := fun s => -(D.coneExponentAt s / 2)) ((contDiff_coneExponentAt D).div_const 2).neg) fun _ _ => rfl

theorem isWeightFamily_pairingRatio {D : CouplingPath} (hD : D.IsAdmissible) : IsWeightFamily D.pairingRatio :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_mul (isWeightFamily_const (isWeight_inv isWeight_slowWeight_sq)) (isWeightFamily_fiberWarpProduct hD)) (isWeightFamily_const (isWeight_inv isWeight_coshWeight)))
    fun s z => by simp only [CouplingPath.pairingRatio, div_eq_mul_inv]
theorem isWeightFamily_weightedPairingRatio {D : CouplingPath} (hD : D.IsAdmissible) : IsWeightFamily D.weightedPairingRatio :=
  isWeightFamily_congr (isWeightFamily_mul (isWeightFamily_pairingRatio hD) (isWeightFamily_const (isWeight_rpow (2 / 10) isWeight_doubledLengthScale))) fun _ _ => rfl
end

section
variable [Fact ScaleFunctionsProperties]
theorem pairingRatio_le_inv_slowWeight_sq_and_nonneg {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.pairingRatio s z ≤ (slowWeight z ^ 2)⁻¹ ∧ 0 ≤ D.pairingRatio s z := by
  have hP : 1 ≤ (D.warpedMetricAt s).firstFiberWarp z ∧ (D.warpedMetricAt s).firstFiberWarp z ≤ Real.cosh z.re ∧ _ := firstFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z
  have hQ : 1 ≤ (D.warpedMetricAt s).secondFiberWarp z ∧ (D.warpedMetricAt s).secondFiberWarp z ≤ Real.cosh z.im ∧ _ := secondFiberWarp_warpedMetric_bounds (tauAt_mem_Icc hD s) z
  have hW : (D.warpedMetricAt s).fiberWarpProduct z ≤ coshWeight z :=
    mul_le_mul hP.2.1 hQ.2.1 (by linarith [hQ.1]) (by linarith [Real.one_le_cosh z.re])
  have hW0 : 0 ≤ (D.warpedMetricAt s).fiberWarpProduct z := mul_nonneg (by linarith [hP.1]) (by linarith [hQ.1])
  have hr : 0 ≤ (slowWeight z ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hq : (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z ≤ 1 := (div_le_one (coshWeight_pos z)).2 hW
  have hq0 : 0 ≤ (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z := div_nonneg hW0 (coshWeight_pos z).le
  unfold CouplingPath.pairingRatio; rw [mul_div_assoc]
  exact ⟨mul_le_of_le_one_right hr hq, mul_nonneg hr hq0⟩
theorem weightedPairingRatio_le_inv_slowWeight_sq {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.weightedPairingRatio s z ≤ (slowWeight z ^ 2)⁻¹ := by
  obtain ⟨h1, h0⟩ := pairingRatio_le_inv_slowWeight_sq_and_nonneg hD s z
  have h3 : doubledLengthScale z ^ (2 / 10 : ℝ) ≤ 1 := Real.rpow_le_one (doubledLengthScale_pos z).le (doubledLengthScale_le_one z) (by norm_num)
  have h4 : 0 ≤ doubledLengthScale z ^ (2 / 10 : ℝ) := Real.rpow_nonneg (doubledLengthScale_pos z).le _
  unfold CouplingPath.weightedPairingRatio
  nlinarith
theorem slowWeight_rpow_neg_two (z : ℂ) : slowWeight z ^ (-2 : ℝ) = (slowWeight z ^ 2)⁻¹ := by
  rw [Real.rpow_neg (slowWeight_pos z).le, Real.rpow_two]
theorem isScaledDerivBounded_weightedPairingRatio_and_pairingRatio {D : CouplingPath} (hD : D.IsAdmissible) [Fact WeightClassProperties] [Fact ScaledJetCalculus] (s : ℝ) :
    IsScaledDerivBounded (-2) (D.weightedPairingRatio s) ∧ IsScaledDerivBounded (-2) (D.pairingRatio s) :=
  ⟨isScaledDerivBounded_of_isWeight_of_le (-2) 1 (isWeight_apply_of_isWeightFamily (isWeightFamily_weightedPairingRatio hD) s) fun z _ => by rw [slowWeight_rpow_neg_two, one_mul]; exact weightedPairingRatio_le_inv_slowWeight_sq hD s z,
   isScaledDerivBounded_of_isWeight_of_le (-2) 1 (isWeight_apply_of_isWeightFamily (isWeightFamily_pairingRatio hD) s) fun z _ => by rw [slowWeight_rpow_neg_two, one_mul]; exact (pairingRatio_le_inv_slowWeight_sq_and_nonneg hD s z).1⟩
end

end WarpedMetricWeights
end MonopoleEquations
