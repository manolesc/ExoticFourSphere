import MonopoleEquations.WeightedAnalysis.CommutatorTorusExponential
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

section
variable [Fact ScaleFunctionsProperties] [Fact WeightProperties]
theorem cutoff_eq_one_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : diskCutoff z = 1 := by
  obtain ⟨-, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact (h z).2.2.1 hz
theorem cutoff_eq_zero_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : diskCutoff z = 0 := by
  obtain ⟨-, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact (h z).2.2.2 hz
theorem lengthScale_eq_norm_of_norm_le {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : lengthScale z = ‖z‖ := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact ((h z h0).2.2 hz).1
theorem slowWeight_bounds_of_norm_le {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) :
    1 - Real.log ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 2 - Real.log ‖z‖ := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact ((h z h0).2.2 hz).2
theorem doubledLengthScale_eq_of_norm_le {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 4) : doubledLengthScale z = 2 * ‖z‖ := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : WeightProperties); exact (h z).2.2.2.2.2.2.1 h0 hz
theorem doubledLengthScale_pos (z : ℂ) : 0 < doubledLengthScale z := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : WeightProperties); exact (h z).2.2.2.1
theorem doubledLengthScale_le_one (z : ℂ) : doubledLengthScale z ≤ 1 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : WeightProperties); exact (h z).2.2.2.2.1
theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem isScaledDerivBounded_re_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties); exact h
theorem isScaledDerivBounded_im_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : ScaleFunctionsProperties); exact h

theorem slowWeight_rpow_le_of_norm_le {w z : ℂ} (hw : w ≠ 0) (hwz : ‖w‖ ≤ ‖z‖) (hz : ‖z‖ ≤ 1 / 2) {p : ℝ} (hp : p ≤ 0) :
    slowWeight w ^ p ≤ 2 ^ (-p) * slowWeight z ^ p := by
  have hz0 : z ≠ 0 := fun h => hw (norm_eq_zero.1 (le_antisymm (by rw [h, norm_zero] at hwz; exact hwz) (norm_nonneg _)))
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := (slowWeight_bounds_of_norm_le hw (hwz.trans hz)).1
  have h2 := (slowWeight_bounds_of_norm_le hz0 hz).2
  have hl : Real.log ‖w‖ ≤ Real.log ‖z‖ := Real.log_le_log hw' hwz
  have hl0 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (by linarith)
  have hr1 : 1 ≤ slowWeight z := by obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); exact (hER z).2.2.1
  have key : slowWeight z / 2 ≤ slowWeight w := by linarith
  calc slowWeight w ^ p ≤ (slowWeight z / 2) ^ p := Real.rpow_le_rpow_of_nonpos (by linarith) key hp
    _ = 2 ^ (-p) * slowWeight z ^ p := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num)]; ring
end

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties]
variable {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2}

theorem exists_norm_scaledCovariantDeriv_le (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z)) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖scaledCovariantDeriv y g z‖ ≤ C * slowWeight z ^ p * ‖z‖ ^ (1 / 10 : ℝ) := by
  obtain ⟨C, hC⟩ := (((Fact.out : ScaledDerivBoundedCalculus) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2)).2.2.2.1
    p _ (hH p)).2.1
  refine ⟨2 * |C|, by positivity, fun z hz hz4 => ?_⟩
  have h1 := hC z hz
  rw [cutoff_eq_one_of_norm_le (by linarith), one_mul, doubledLengthScale_eq_of_norm_le hz hz4, norm_smul, Real.norm_eq_abs] at h1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hm : 0 < (2 * ‖z‖) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [abs_inv, abs_of_pos hm, inv_mul_le_iff₀ hm] at h1
  have h2 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hr : 0 ≤ slowWeight z ^ p := Real.rpow_nonneg (by linarith [one_le_slowWeight (z := z)]) _
  have hz10 : 0 ≤ ‖z‖ ^ (1 / 10 : ℝ) := Real.rpow_nonneg hn.le _
  rw [Real.mul_rpow (by norm_num) hn.le] at h1
  calc ‖scaledCovariantDeriv y g z‖ ≤ 2 ^ (1 / 10 : ℝ) * ‖z‖ ^ (1 / 10 : ℝ) * (C * slowWeight z ^ p) := h1
    _ ≤ 2 ^ (1 / 10 : ℝ) * ‖z‖ ^ (1 / 10 : ℝ) * (|C| * slowWeight z ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hr) (by positivity)
    _ ≤ 2 * ‖z‖ ^ (1 / 10 : ℝ) * (|C| * slowWeight z ^ p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hz10) (by positivity)
    _ = 2 * |C| * slowWeight z ^ p * ‖z‖ ^ (1 / 10 : ℝ) := by ring

def rayPoint (θ v : ℝ) : ℂ := ((v ^ 10 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_rayPoint (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖rayPoint θ v‖ = v ^ 10 := by
  rw [rayPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem rayPoint_ne_zero (θ : ℝ) {v : ℝ} (hv : 0 < v) : rayPoint θ v ≠ 0 := by
  intro h; have := norm_rayPoint θ hv.le; rw [h, norm_zero] at this; have : 0 < v ^ 10 := by positivity
  linarith

theorem hasDerivAt_rayPoint (θ v : ℝ) : HasDerivAt (rayPoint θ) (((10 * v ^ 9 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) v := by
  have h := ((hasDerivAt_pow 10 v).ofReal_comp).mul_const (Complex.exp (θ * Complex.I))
  unfold rayPoint
  refine h.congr_deriv ?_
  push_cast; ring

theorem norm_rayPoint_rpow (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖rayPoint θ v‖ ^ (1 / 10 : ℝ) = v := by
  rw [norm_rayPoint θ hv, show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hv (by norm_num)]

theorem rayPoint_arg (z : ℂ) : rayPoint (Complex.arg z) (‖z‖ ^ (1 / 10 : ℝ)) = z := by
  unfold rayPoint
  rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow (norm_nonneg _) (by norm_num)]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem neg_rayPoint (θ v : ℝ) : -rayPoint θ v = rayPoint (θ + Real.pi) v := by
  unfold rayPoint
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring

end

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties]
variable {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2}

theorem differentiableAt_of_isSmoothUnitaryGauge (hg : IsSmoothUnitaryGauge originComplement g) {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℝ g z :=
  (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)

theorem hasDerivAt_comp_rayPoint (hg : IsSmoothUnitaryGauge originComplement g) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => g (rayPoint θ v)) ((10 / v) • fderiv ℝ g (rayPoint θ v) (rayPoint θ v)) v := by
  have h := (differentiableAt_of_isSmoothUnitaryGauge hg (rayPoint_ne_zero θ hv)).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_rayPoint θ v)
  refine h.congr_deriv ?_
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have e : ((10 * v ^ 9 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) = (10 / v) • rayPoint θ v := by
    rw [Complex.real_smul, rayPoint]; push_cast; field_simp
  rw [e, map_smul]

theorem norm_rayPoint_le {θ v : ℝ} (hv : 0 ≤ v) (hv2 : v ≤ 1 / 2) : ‖rayPoint θ v‖ ≤ 1 / 1024 := by
  rw [norm_rayPoint θ hv]
  calc v ^ 10 ≤ (1 / 2) ^ 10 := pow_le_pow_left₀ hv hv2 10
    _ = 1 / 1024 := by norm_num

theorem exists_norm_sub_comp_rayPoint_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    {p : ℝ} (hp : p ≤ 0) : ∃ K, 0 ≤ K ∧ ∀ θ v₁ v₂ : ℝ, 0 < v₁ → v₁ ≤ v₂ → v₂ ≤ 1 / 2 →
    ‖g (rayPoint θ v₂) - g (rayPoint θ v₁)‖ ≤ K * slowWeight (rayPoint θ v₂) ^ p * (v₂ - v₁) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_scaledCovariantDeriv_le hH p
  refine ⟨20 * C * 2 ^ (-p), by positivity, fun θ v₁ v₂ h1 h12 h2 => ?_⟩
  have hder : ∀ v ∈ Icc v₁ v₂, HasDerivWithinAt (fun v => g (rayPoint θ v))
      ((10 / v) • fderiv ℝ g (rayPoint θ v) (rayPoint θ v)) (Icc v₁ v₂) v := fun v hv =>
    (hasDerivAt_comp_rayPoint hg θ (by linarith [hv.1])).hasDerivWithinAt
  have hbd : ∀ v ∈ Ico v₁ v₂, ‖(10 / v) • fderiv ℝ g (rayPoint θ v) (rayPoint θ v)‖ ≤
      20 * C * 2 ^ (-p) * slowWeight (rayPoint θ v₂) ^ p := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hz := rayPoint_ne_zero θ hv0
    have hnz : ‖rayPoint θ v‖ ≤ 1 / 4 := (norm_rayPoint_le hv0.le (by linarith [hv.2])).trans (by norm_num)
    have hmono : ‖rayPoint θ v‖ ≤ ‖rayPoint θ v₂‖ := by
      rw [norm_rayPoint θ hv0.le, norm_rayPoint θ (by linarith)]; exact pow_le_pow_left₀ hv0.le hv.2.le 10
    have hn2 : ‖rayPoint θ v₂‖ ≤ 1 / 2 := (norm_rayPoint_le (by linarith) h2).trans (by norm_num)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 10 / v)]
    have e1 := norm_fderiv_apply_self_le y g hz
    have e2 := hC _ hz hnz
    rw [norm_rayPoint_rpow θ hv0.le] at e2
    have e3 := slowWeight_rpow_le_of_norm_le hz hmono hn2 hp
    have hr : 0 ≤ slowWeight (rayPoint θ v) ^ p := Real.rpow_nonneg (by
      obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); linarith [(hER (rayPoint θ v)).2.2.1]) _
    calc 10 / v * ‖fderiv ℝ g (rayPoint θ v) (rayPoint θ v)‖ ≤ 10 / v * (2 * (C * slowWeight (rayPoint θ v) ^ p * v)) := by
          gcongr; linarith
      _ = 20 * C * slowWeight (rayPoint θ v) ^ p := by field_simp; ring
      _ ≤ 20 * C * (2 ^ (-p) * slowWeight (rayPoint θ v₂) ^ p) := by gcongr
      _ = 20 * C * 2 ^ (-p) * slowWeight (rayPoint θ v₂) ^ p := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd v₂ (right_mem_Icc.2 h12)
  simpa using this

theorem one_div_add_two_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
theorem one_div_add_two_le_half (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
theorem one_div_add_two_le_of_le {n N : ℕ} (h : N ≤ n) : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) := by
  have : (N : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
theorem tendsto_one_div_add_two : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr (fun n => ?_)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring

def rayLimit (g : ℂ → GaugeAmbientAlgebra 2 2) (θ : ℝ) : GaugeAmbientAlgebra 2 2 := limUnder atTop (fun n : ℕ => g (rayPoint θ (1 / ((n : ℝ) + 2))))

theorem tendsto_comp_rayPoint_rayLimit (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (θ : ℝ) : Tendsto (fun n : ℕ => g (rayPoint θ (1 / ((n : ℝ) + 2)))) atTop (𝓝 (rayLimit g θ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_sub_comp_rayPoint_le hg hH (le_refl (0 : ℝ))
  have key : ∀ n m N : ℕ, N ≤ n → N ≤ m → n ≤ m →
      ‖g (rayPoint θ (1 / ((n : ℝ) + 2))) - g (rayPoint θ (1 / ((m : ℝ) + 2)))‖ ≤ K * (1 / ((N : ℝ) + 2)) := by
    intro n m N hn hm hnm
    have h := hK θ _ _ (one_div_add_two_pos m) (one_div_add_two_le_of_le hnm) (one_div_add_two_le_half n)
    rw [Real.rpow_zero, mul_one] at h
    calc _ ≤ K * (1 / ((n : ℝ) + 2) - 1 / ((m : ℝ) + 2)) := h
      _ ≤ K * (1 / ((N : ℝ) + 2)) := by
          gcongr
          linarith [one_div_add_two_pos m, one_div_add_two_le_of_le hn]
  have hc : CauchySeq (fun n : ℕ => g (rayPoint θ (1 / ((n : ℝ) + 2)))) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => K * (1 / ((N : ℝ) + 2))) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      rcases le_total n m with h | h
      · exact key n m N hn hm h
      · rw [norm_sub_rev]; exact key m n N hm hn h
    · simpa using tendsto_one_div_add_two.const_mul K
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem exists_norm_rayLimit_sub_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    {p : ℝ} (hp : p ≤ 0) : ∃ K, 0 ≤ K ∧ ∀ θ v : ℝ, 0 < v → v ≤ 1 / 2 →
    ‖rayLimit g θ - g (rayPoint θ v)‖ ≤ K * slowWeight (rayPoint θ v) ^ p * v := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_sub_comp_rayPoint_le hg hH hp
  refine ⟨K, hK0, fun θ v hv hv2 => ?_⟩
  have ht := ((tendsto_comp_rayPoint_rayLimit hg hH θ).sub_const (g (rayPoint θ v))).norm
  refine le_of_tendsto ht ?_
  filter_upwards [tendsto_one_div_add_two.eventually (Iio_mem_nhds hv)] with n hn
  have h := hK θ _ v (one_div_add_two_pos n) (le_of_lt hn) hv2
  have hr : 0 ≤ slowWeight (rayPoint θ v) ^ p := Real.rpow_nonneg (by
      obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); linarith [(hER (rayPoint θ v)).2.2.1]) _
  rw [norm_sub_rev]
  calc _ ≤ K * slowWeight (rayPoint θ v) ^ p * (v - 1 / ((n : ℝ) + 2)) := h
    _ ≤ K * slowWeight (rayPoint θ v) ^ p * v := by
        have := one_div_add_two_pos n
        have : 0 ≤ K * slowWeight (rayPoint θ v) ^ p := mul_nonneg hK0 hr
        nlinarith

theorem exists_norm_rayLimit_arg_sub_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    {p : ℝ} (hp : p ≤ 0) : ∃ K, 0 ≤ K ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 1024 →
    ‖rayLimit g (Complex.arg z) - g z‖ ≤ K * slowWeight z ^ p * ‖z‖ ^ (1 / 10 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_rayLimit_sub_le hg hH hp
  refine ⟨K, hK0, fun z hz hz2 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hv : 0 < ‖z‖ ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn _
  have hv2 : ‖z‖ ^ (1 / 10 : ℝ) ≤ 1 / 2 := by
    calc ‖z‖ ^ (1 / 10 : ℝ) ≤ (1 / 1024 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hn.le hz2 (by norm_num)
      _ = ((1 / 2 : ℝ) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := by norm_num
      _ = 1 / 2 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have := hK (Complex.arg z) _ hv hv2
  rwa [rayPoint_arg z] at this
end

end GaugeRayLimit
end MonopoleEquations
