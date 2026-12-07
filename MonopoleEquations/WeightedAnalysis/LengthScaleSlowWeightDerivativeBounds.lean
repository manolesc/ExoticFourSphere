import MonopoleEquations.WeightedAnalysis.HomogeneousDerivativeBounds
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

theorem eventually_ne_zero_and_norm_lt_half {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 1 / 2) : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ ‖w‖ < 1 / 2 :=
  (isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, h⟩
theorem eventually_one_lt_norm {z : ℂ} (h : 1 < ‖z‖) : ∀ᶠ w in 𝓝 z, 1 < ‖w‖ :=
  (isOpen_lt continuous_const continuous_norm).mem_nhds h

def fderivLogNorm (z : ℂ) : ℂ →L[ℝ] ℝ := (‖z‖ ^ 2)⁻¹ • innerSL ℝ z
def fderivNorm (z : ℂ) : ℂ →L[ℝ] ℝ := ‖z‖⁻¹ • innerSL ℝ z

theorem contDiffOn_norm : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖) originComplement := fun w hw =>
  (contDiffAt_norm ℝ hw).contDiffWithinAt
theorem hasFDerivAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w‖) (fderivLogNorm z) z := by
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).const_mul (1 / 2 : ℝ)
  have e : (fun w : ℂ => Real.log ‖w‖) = fun w => 1 / 2 * Real.log (‖w‖ ^ 2) := by
    ext w; rw [Real.log_pow]; push_cast; ring
  rw [e]; refine h1.congr_fderiv ?_; ext v; simp [fderivLogNorm]; ring
theorem fderiv_log_norm_eventuallyEq {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => Real.log ‖w‖) =ᶠ[𝓝 z] fderivLogNorm :=
  Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun _ hw => (hasFDerivAt_log_norm hw).fderiv
theorem contDiffOn_fderivLogNorm : ContDiffOn ℝ ∞ fderivLogNorm originComplement :=
  ((contDiff_norm_sq ℝ).contDiffOn.inv fun w hw => pow_ne_zero 2 (norm_ne_zero_iff.2 hw)).smul
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).contDiff.contDiffOn
theorem contDiffOn_fderivNorm : ContDiffOn ℝ ∞ fderivNorm originComplement :=
  (contDiffOn_norm.inv fun w hw => norm_ne_zero_iff.2 hw).smul
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).contDiff.contDiffOn
theorem norm_smul_of_pos (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) : ‖c • x‖ = c ^ (1 : ℤ) • ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, zpow_one, smul_eq_mul]
theorem fderivLogNorm_smul (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) : fderivLogNorm (c • x) = c ^ (-1 : ℤ) • fderivLogNorm x := by
  simp only [fderivLogNorm, norm_smul, Real.norm_eq_abs, abs_of_pos hc, map_smul, smul_smul, zpow_neg, zpow_one]
  congr 1; field_simp
theorem fderivNorm_smul (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) : fderivNorm (c • x) = c ^ (0 : ℤ) • fderivNorm x := by
  simp only [fderivNorm, norm_smul, Real.norm_eq_abs, abs_of_pos hc, map_smul, smul_smul, zpow_zero, one_smul]
  congr 1; field_simp
theorem re_div_norm_smul (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) :
    (c • x).re / ‖c • x‖ = c ^ (0 : ℤ) • (x.re / ‖x‖) := by
  rw [Complex.smul_re, norm_smul, Real.norm_eq_abs, abs_of_pos hc, zpow_zero, one_smul, smul_eq_mul]
  field_simp
theorem im_div_norm_smul (c : ℝ) (hc : 0 < c) (x : ℂ) (_ : x ≠ 0) :
    (c • x).im / ‖c • x‖ = c ^ (0 : ℤ) • (x.im / ‖x‖) := by
  rw [Complex.smul_im, norm_smul, Real.norm_eq_abs, abs_of_pos hc, zpow_zero, one_smul, smul_eq_mul]
  field_simp
theorem contDiffOn_re_div_norm : ContDiffOn ℝ ∞ (fun z : ℂ => z.re / ‖z‖) originComplement :=
  Complex.reCLM.contDiff.contDiffOn.div contDiffOn_norm fun w hw => norm_ne_zero_iff.2 hw
theorem contDiffOn_im_div_norm : ContDiffOn ℝ ∞ (fun z : ℂ => z.im / ‖z‖) originComplement :=
  Complex.imCLM.contDiff.contDiffOn.div contDiffOn_norm fun w hw => norm_ne_zero_iff.2 hw

theorem pow_mul_zpow_one_sub_le_one {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {i j : ℕ} (hij : i ≤ j + 1) :
    r ^ j * r ^ ((1 : ℤ) - i) ≤ 1 := by
  rw [← zpow_natCast, ← zpow_add₀ h0.ne']
  exact zpow_le_one₀ h0 h1 (by omega)

theorem exists_scaled_iteratedFDeriv_le_of_homogeneous_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F)
    (hg : ContDiffOn ℝ ∞ g originComplement) (hh : ∀ c : ℝ, 0 < c → ∀ x : ℂ, x ≠ 0 → g (c • x) = (c ^ (0 : ℤ)) • g x)
    (j : ℕ) : ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ C * 1 := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous g 0 hg hh j
  refine ⟨|C| * 2 ^ j, fun z hz => ?_⟩
  have hz' : z ≠ 0 := hz
  have hr := norm_pos_iff.2 hz'
  have h1 := hC z hz'
  have h2 : lengthScale z ^ j ≤ (2 * ‖z‖) ^ j := pow_le_pow_left₀ (lengthScale_pos z).le (lengthScale_le_two_mul_norm_of_ne_zero hz') j
  have e : (2 * ‖z‖) ^ j * ‖z‖ ^ ((0 : ℤ) - j) = 2 ^ j := by
    rw [mul_pow, zero_sub, zpow_neg, zpow_natCast]; field_simp
  calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ (2 * ‖z‖) ^ j * (|C| * ‖z‖ ^ ((0 : ℤ) - j)) :=
        mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = |C| * 2 ^ j * 1 := by rw [mul_left_comm, e]; ring

theorem exists_scaled_iteratedFDeriv_lengthScale_le (j : ℕ) : ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j lengthScale z‖ ≤ C * lengthScale z := by
  obtain ⟨Cn, hCn⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous (fun w : ℂ => ‖w‖) 1 contDiffOn_norm norm_smul_of_pos j
  refine exists_scaled_iteratedFDeriv_le_of_near_of_far lengthScale contDiffOn_lengthScale lengthScale (fun z _ => (lengthScale_pos z).le) (1 / 4) (by norm_num)
    (fun z h1 _ => ?_) j ⟨Cn, fun z hz h => ?_⟩ ⟨1, fun z h => ?_⟩
  · have hz : z ≠ 0 := by rintro rfl; rw [norm_zero] at h1; linarith
    have := min_norm_one_le_lengthScale_of_ne_zero hz
    have : 1 / 4 ≤ min ‖z‖ 1 := le_min h1 (by norm_num)
    linarith
  · have e : lengthScale =ᶠ[𝓝 z] fun w => ‖w‖ := (eventually_ne_zero_and_norm_lt_half hz h).mono fun w hw => lengthScale_eq_norm_of_norm_le hw.2.le hw.1
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, lengthScale_eq_norm_of_norm_le h.le hz]
    have hr := norm_pos_iff.2 hz
    calc ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (fun w : ℂ => ‖w‖) z‖ ≤ ‖z‖ ^ j * (Cn * ‖z‖ ^ ((1 : ℤ) - j)) :=
          mul_le_mul_of_nonneg_left (hCn z hz) (by positivity)
      _ = Cn * ‖z‖ := by
          rw [zpow_sub₀ hr.ne', zpow_one, zpow_natCast]; field_simp
  · have e : lengthScale =ᶠ[𝓝 z] fun _ => (1 : ℝ) := (eventually_one_lt_norm h).mono fun w hw => lengthScale_eq_one_of_one_le_norm hw.le
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [lengthScale_eq_one_of_one_le_norm h.le]
    · rw [iteratedFDeriv_const_of_ne hj.ne']; simp [(lengthScale_pos z).le]

theorem isWeight_lengthScale : IsWeight lengthScale :=
  ⟨contDiffOn_lengthScale, fun z _ => lengthScale_pos z, fun k => exists_scaledJetNormSq_le_of_scaled_iteratedFDeriv_le lengthScale lengthScale (fun z _ => (lengthScale_pos z).le) exists_scaled_iteratedFDeriv_lengthScale_le k⟩

theorem exists_scaled_iteratedFDeriv_slowWeight_le (j : ℕ) : ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j slowWeight z‖ ≤ C * slowWeight z := by
  rcases j with _ | m
  · exact ⟨1, fun z _ => by simp [norm_iteratedFDeriv_zero, abs_of_pos (slowWeight_pos z)]⟩
  obtain ⟨Cs, hCs⟩ := exists_norm_iteratedFDeriv_sqrt_one_add_norm_sq_le (m + 1) (by omega)
  obtain ⟨Cd, hCd⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous fderivLogNorm (-1) contDiffOn_fderivLogNorm fderivLogNorm_smul m
  refine exists_scaled_iteratedFDeriv_le_of_near_of_far slowWeight contDiffOn_slowWeight slowWeight (fun z _ => (slowWeight_pos z).le) 1 one_pos
    (fun z _ _ => one_le_slowWeight z) (m + 1) ⟨|Cs| + |Cd|, fun z hz h => ?_⟩ ⟨|Cs|, fun z h => ?_⟩
  · have hr := norm_pos_iff.2 hz
    have e : slowWeight =ᶠ[𝓝 z] (fun w : ℂ => √(1 + ‖w‖ ^ 2)) - (fun w : ℂ => Real.log ‖w‖) :=
      (eventually_ne_zero_and_norm_lt_half hz h).mono fun w hw => by rw [Pi.sub_apply]; exact slowWeight_eq_sqrt_sub_log_of_norm_le hw.2.le
    rw [(e.iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_sub_apply
      (contDiff_sqrt_one_add_norm_sq.contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiffOn_log_norm.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le (by exact_mod_cast le_top)),
      lengthScale_eq_norm_of_norm_le h.le hz]
    set A := iteratedFDeriv ℝ (m + 1) (fun w : ℂ => √(1 + ‖w‖ ^ 2)) z
    set Bq := iteratedFDeriv ℝ (m + 1) (fun w : ℂ => Real.log ‖w‖) z with hBq
    have h1 : ‖Bq‖ ≤ Cd * ‖z‖ ^ ((-1 : ℤ) - m) := by
      rw [hBq, ← norm_iteratedFDeriv_fderiv, ((fderiv_log_norm_eventuallyEq hz).iteratedFDeriv ℝ m).eq_of_nhds]
      exact hCd z hz
    have e2 : ‖z‖ ^ (m + 1) * ‖z‖ ^ ((-1 : ℤ) - m) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hr.ne',
        show ((m + 1 : ℕ) : ℤ) + ((-1 : ℤ) - m) = 0 by push_cast; ring, zpow_zero]
    have h3 : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ hr.le (by linarith)
    have h5 := norm_sub_le A Bq
    have h6 : ‖z‖ ^ (m + 1) * ‖Bq‖ ≤ |Cd| := by
      calc _ ≤ ‖z‖ ^ (m + 1) * (Cd * ‖z‖ ^ ((-1 : ℤ) - m)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Cd := by rw [mul_left_comm, e2, mul_one]
        _ ≤ |Cd| := le_abs_self _
    have h7 : ‖z‖ ^ (m + 1) * ‖A‖ ≤ |Cs| :=
      calc _ ≤ 1 * |Cs| := mul_le_mul h3 ((hCs z).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
        _ = |Cs| := one_mul _
    have h8 := one_le_slowWeight z
    calc ‖z‖ ^ (m + 1) * ‖A - Bq‖ ≤ ‖z‖ ^ (m + 1) * (‖A‖ + ‖Bq‖) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ |Cs| + |Cd| := by rw [mul_add]; linarith
      _ ≤ (|Cs| + |Cd|) * slowWeight z := le_mul_of_one_le_right (by positivity) h8
  · have e : slowWeight =ᶠ[𝓝 z] fun w => √(1 + ‖w‖ ^ 2) := (eventually_one_lt_norm h).mono fun w hw => slowWeight_eq_sqrt_of_one_le_norm hw.le
    rw [(e.iteratedFDeriv ℝ _).eq_of_nhds, lengthScale_eq_one_of_one_le_norm h.le, one_pow, one_mul]
    exact (hCs z).trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_slowWeight z)))

theorem isWeight_slowWeight : IsWeight slowWeight :=
  ⟨contDiffOn_slowWeight, fun z _ => slowWeight_pos z, fun k => exists_scaledJetNormSq_le_of_scaled_iteratedFDeriv_le slowWeight slowWeight (fun z _ => (slowWeight_pos z).le) exists_scaled_iteratedFDeriv_slowWeight_le k⟩

theorem isScaledDerivBounded_zero_of_bound {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f originComplement)
    (h : ∀ j, ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * 1) : IsScaledDerivBounded 0 f :=
  ⟨hf, fun k => by
    obtain ⟨C, hC⟩ := exists_scaledJetNormSq_le_of_scaled_iteratedFDeriv_le f (fun _ => 1) (fun _ _ => zero_le_one) h k
    exact ⟨C, fun z hz => by simpa using hC z hz⟩⟩

theorem isScaledDerivBounded_re_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) := isScaledDerivBounded_zero_of_bound _ contDiffOn_re_div_norm (exists_scaled_iteratedFDeriv_le_of_homogeneous_zero _ contDiffOn_re_div_norm re_div_norm_smul)
theorem isScaledDerivBounded_im_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖) := isScaledDerivBounded_zero_of_bound _ contDiffOn_im_div_norm (exists_scaled_iteratedFDeriv_le_of_homogeneous_zero _ contDiffOn_im_div_norm im_div_norm_smul)

theorem contDiffOn_fderiv_lengthScale : ContDiffOn ℝ ∞ (fun z => fderiv ℝ lengthScale z) originComplement :=
  contDiffOn_lengthScale.fderiv_of_isOpen isOpen_puncturedPlane (by simp)

theorem isScaledDerivBounded_fderiv_lengthScale : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) := by
  refine isScaledDerivBounded_zero_of_bound _ contDiffOn_fderiv_lengthScale fun j => ?_
  obtain ⟨Cn, hCn⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous (fun w : ℂ => ‖w‖) 1 contDiffOn_norm norm_smul_of_pos (j + 1)
  refine exists_scaled_iteratedFDeriv_le_of_near_of_far _ contDiffOn_fderiv_lengthScale (fun _ => 1) (fun _ _ => zero_le_one) 1 one_pos
    (fun _ _ _ => le_rfl) j ⟨Cn, fun z hz h => ?_⟩ ⟨0, fun z h => ?_⟩
  · have hr := norm_pos_iff.2 hz
    have e : lengthScale =ᶠ[𝓝 z] fun w => ‖w‖ := (eventually_ne_zero_and_norm_lt_half hz h).mono fun w hw => lengthScale_eq_norm_of_norm_le hw.2.le hw.1
    rw [norm_iteratedFDeriv_fderiv, (e.iteratedFDeriv ℝ (j + 1)).eq_of_nhds, lengthScale_eq_norm_of_norm_le h.le hz]
    calc ‖z‖ ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun w : ℂ => ‖w‖) z‖
          ≤ ‖z‖ ^ j * (Cn * ‖z‖ ^ ((1 : ℤ) - (j + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_left (hCn z hz) (by positivity)
      _ = Cn * 1 := by
          rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ hr.ne',
            show ((j : ℕ) : ℤ) + ((1 : ℤ) - (j + 1 : ℕ)) = 0 by push_cast; ring, zpow_zero]
  · have e : lengthScale =ᶠ[𝓝 z] fun _ => (1 : ℝ) := (eventually_one_lt_norm h).mono fun w hw => lengthScale_eq_one_of_one_le_norm hw.le
    rw [norm_iteratedFDeriv_fderiv, (e.iteratedFDeriv ℝ (j + 1)).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega)]
    simp

end PuncturedPlaneRadialProfiles
end MonopoleEquations
