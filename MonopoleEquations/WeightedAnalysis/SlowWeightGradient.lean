import MonopoleEquations.WeightedAnalysis.LengthScaleSlowWeightDerivativeBounds
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

theorem contDiff_fderiv_sqrt_one_add_norm_sq : ContDiff ℝ ∞ (fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2))) :=
  contDiff_sqrt_one_add_norm_sq.fderiv_right (by simp)

theorem fderiv_slowWeight_of_norm_lt_half {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < 1 / 2) :
    fderiv ℝ slowWeight w = fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w - fderivLogNorm w := by
  have e : slowWeight =ᶠ[𝓝 w] (fun w : ℂ => √(1 + ‖w‖ ^ 2)) - (fun w : ℂ => Real.log ‖w‖) :=
    (eventually_ne_zero_and_norm_lt_half hw h).mono fun v hv => by rw [Pi.sub_apply]; exact slowWeight_eq_sqrt_sub_log_of_norm_le hv.2.le
  rw [e.fderiv_eq, fderiv_sub (contDiff_sqrt_one_add_norm_sq.differentiable (by simp)).differentiableAt
    (hasFDerivAt_log_norm hw).differentiableAt, (hasFDerivAt_log_norm hw).fderiv]

theorem fderiv_slowWeight_of_one_lt_norm {w : ℂ} (h : 1 < ‖w‖) :
    fderiv ℝ slowWeight w = fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w := by
  have e : slowWeight =ᶠ[𝓝 w] (fun w : ℂ => √(1 + ‖w‖ ^ 2)) := (eventually_one_lt_norm h).mono fun v hv => slowWeight_eq_sqrt_of_one_le_norm hv.le
  rw [e.fderiv_eq]

theorem contDiffOn_lengthScale_smul_fderiv_slowWeight : ContDiffOn ℝ ∞ (fun z => lengthScale z • fderiv ℝ slowWeight z) originComplement :=
  contDiffOn_lengthScale.smul (contDiffOn_slowWeight.fderiv_of_isOpen isOpen_puncturedPlane (by simp))

theorem exists_scaled_iteratedFDeriv_norm_smul_fderiv_sqrt_le (j : ℕ) : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 2 →
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) z‖ ≤ C := by
  choose Cn hCn using fun i => exists_norm_iteratedFDeriv_le_of_homogeneous (fun w : ℂ => ‖w‖) 1 contDiffOn_norm norm_smul_of_pos i
  choose Cs hCs using fun m : ℕ => exists_norm_iteratedFDeriv_sqrt_one_add_norm_sq_le (m + 1) (by omega)
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |Cn i| * |Cs (j - i)|, fun z hz h => ?_⟩
  have hr := norm_pos_iff.2 hz
  have hzO : z ∈ originComplement := hz
  have L := norm_iteratedFDerivWithin_smul_le contDiffOn_norm contDiff_fderiv_sqrt_one_add_norm_sq.contDiffOn
    isOpen_puncturedPlane.uniqueDiffOn hzO (n := j) (by exact_mod_cast le_top)
  have e1 : ∀ i, iteratedFDerivWithin ℝ i (fun w : ℂ => ‖w‖) originComplement z =
      iteratedFDeriv ℝ i (fun w : ℂ => ‖w‖) z := fun i =>
    iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hzO
  have e2 : ∀ i, iteratedFDerivWithin ℝ i (fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2))) originComplement z =
      iteratedFDeriv ℝ i (fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2))) z := fun i =>
    iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hzO
  have e3 : iteratedFDerivWithin ℝ j
      (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) originComplement z =
      iteratedFDeriv ℝ j (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) z :=
    iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hzO
  rw [e3] at L
  simp only [e1, e2, norm_iteratedFDeriv_fderiv] at L
  refine (mul_le_mul_of_nonneg_left L (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have ha : ‖z‖ ^ j * ‖iteratedFDeriv ℝ i (fun w : ℂ => ‖w‖) z‖ ≤ |Cn i| := by
    calc _ ≤ ‖z‖ ^ j * (|Cn i| * ‖z‖ ^ ((1 : ℤ) - i)) :=
          mul_le_mul_of_nonneg_left ((hCn i z hz).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
      _ = |Cn i| * (‖z‖ ^ j * ‖z‖ ^ ((1 : ℤ) - i)) := by ring
      _ ≤ |Cn i| * 1 := mul_le_mul_of_nonneg_left (pow_mul_zpow_one_sub_le_one hr (by linarith) (by omega)) (abs_nonneg _)
      _ = |Cn i| := mul_one _
  have hb : ‖iteratedFDeriv ℝ (j - i + 1) (fun w : ℂ => √(1 + ‖w‖ ^ 2)) z‖ ≤ |Cs (j - i)| :=
    (hCs (j - i) z).trans (le_abs_self _)
  calc ‖z‖ ^ j * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℂ => ‖w‖) z‖ *
        ‖iteratedFDeriv ℝ (j - i + 1) (fun w : ℂ => √(1 + ‖w‖ ^ 2)) z‖)
        = (j.choose i : ℝ) * (‖z‖ ^ j * ‖iteratedFDeriv ℝ i (fun w : ℂ => ‖w‖) z‖) *
          ‖iteratedFDeriv ℝ (j - i + 1) (fun w : ℂ => √(1 + ‖w‖ ^ 2)) z‖ := by ring
    _ ≤ (j.choose i : ℝ) * |Cn i| * |Cs (j - i)| :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb (norm_nonneg _)
          (by positivity)

theorem isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight : IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) := by
  refine isScaledDerivBounded_zero_of_bound _ contDiffOn_lengthScale_smul_fderiv_slowWeight fun j => ?_
  obtain ⟨Cl, hCl⟩ := exists_scaled_iteratedFDeriv_norm_smul_fderiv_sqrt_le j
  obtain ⟨Cu, hCu⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous fderivNorm 0 contDiffOn_fderivNorm fderivNorm_smul j
  obtain ⟨Cs, hCs⟩ := exists_norm_iteratedFDeriv_sqrt_one_add_norm_sq_le (j + 1) (by omega)
  refine exists_scaled_iteratedFDeriv_le_of_near_of_far _ contDiffOn_lengthScale_smul_fderiv_slowWeight (fun _ => 1) (fun _ _ => zero_le_one) 1 one_pos
    (fun _ _ _ => le_rfl) j ⟨Cl + |Cu|, fun z hz h => ?_⟩ ⟨|Cs|, fun z h => ?_⟩
  · have hr := norm_pos_iff.2 hz
    have e : (fun z => lengthScale z • fderiv ℝ slowWeight z) =ᶠ[𝓝 z]
        (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) - fderivNorm :=
      (eventually_ne_zero_and_norm_lt_half hz h).mono fun w hw => by
        have hwr := norm_pos_iff.2 hw.1
        show lengthScale w • fderiv ℝ slowWeight w = _
        rw [Pi.sub_apply, fderiv_slowWeight_of_norm_lt_half hw.1 hw.2, lengthScale_eq_norm_of_norm_le hw.2.le hw.1, smul_sub]
        congr 1
        simp only [fderivLogNorm, fderivNorm, smul_smul]
        congr 1; field_simp
    have hP : ContDiffAt ℝ j (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) z :=
      ((contDiffOn_norm.smul contDiff_fderiv_sqrt_one_add_norm_sq.contDiffOn).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le
        (by exact_mod_cast le_top)
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_sub_apply hP
      ((contDiffOn_fderivNorm.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le (by exact_mod_cast le_top)),
      lengthScale_eq_norm_of_norm_le h.le hz]
    have h1 := hCl z hz h
    have h2 : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j fderivNorm z‖ ≤ |Cu| := by
      calc _ ≤ ‖z‖ ^ j * (Cu * ‖z‖ ^ ((0 : ℤ) - j)) := mul_le_mul_of_nonneg_left (hCu z hz) (by positivity)
        _ = Cu := by
          rw [zero_sub, zpow_neg, zpow_natCast]; field_simp
        _ ≤ |Cu| := le_abs_self _
    calc ‖z‖ ^ j * ‖_ - _‖ ≤ ‖z‖ ^ j * (‖iteratedFDeriv ℝ j
          (fun w : ℂ => ‖w‖ • fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) w) z‖ +
          ‖iteratedFDeriv ℝ j fderivNorm z‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (Cl + |Cu|) * 1 := by rw [mul_add, mul_one]; linarith
  · have e : (fun z => lengthScale z • fderiv ℝ slowWeight z) =ᶠ[𝓝 z]
        fderiv ℝ (fun w : ℂ => √(1 + ‖w‖ ^ 2)) :=
      (eventually_one_lt_norm h).mono fun w hw => by show lengthScale w • fderiv ℝ slowWeight w = _; rw [fderiv_slowWeight_of_one_lt_norm hw, lengthScale_eq_one_of_one_le_norm hw.le, one_smul]
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_fderiv, lengthScale_eq_one_of_one_le_norm h.le, one_pow,
      one_mul, mul_one]
    exact (hCs z).trans (le_abs_self _)

end PuncturedPlaneRadialProfiles
end MonopoleEquations
