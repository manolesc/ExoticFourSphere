import MonopoleEquations.WeightedAnalysis.FieldComponentsInverseWeight
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem scaledJetNormSq_mono {k k' : ℕ} (h : k ≤ k') (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq k' f z := by
  unfold scaledJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
theorem sq_scaled_iteratedFDerivNorm_le_scaledJetNormSq {j k : ℕ} (h : j ≤ k) (f : ℂ → A) (z : ℂ) : (lengthScale z ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  exact Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
theorem scaledJetNormSq_weight_smul_le (hJ : ScaledJetCalculus) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (m : ℂ → ℝ) (f : ℂ → A) (Cm : ℝ), ContDiffOn ℝ ∞ m originComplement →
    ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, (∀ i ≤ k, scaledJetNormSq i m z ≤ Cm * m z ^ 2) →
    scaledJetNormSq k (fun w => m w • f w) z ≤ C * (Cm * m z ^ 2) * scaledJetNormSq k f z := by
  obtain ⟨C, hC⟩ := (hJ ℝ A A k).2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨max C 0 * (k + 1), by positivity, fun m f Cm hm hf z hz hb => ?_⟩
  have h1 := hC m f hm hf z hz
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  have hs : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i m z * scaledJetNormSq (k - i) f z ≤ (k + 1) * ((Cm * m z ^ 2) * scaledJetNormSq k f z) := by
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), (Cm * m z ^ 2) * scaledJetNormSq k f z := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := by simp at hi; omega
          exact mul_le_mul (hb i hik) (scaledJetNormSq_mono (by omega) f z) (scaledJetNormSq_nonneg _ _ _)
            (le_trans (scaledJetNormSq_nonneg _ _ _) (hb i hik))
      _ = _ := by simp
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i m z * scaledJetNormSq (k - i) f z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc _ ≤ C * _ := h1
    _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    _ ≤ max C 0 * ((k + 1) * ((Cm * m z ^ 2) * scaledJetNormSq k f z)) := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
    _ = _ := by ring
end

theorem isWeightFamily_scaledJetNormSq_le_uniform {m : ℝ → ℂ → ℝ} (hm : IsWeightFamily m) (k : ℕ) :
    ∃ C, ∀ t, |t| ≤ 1 → ∀ z ∈ originComplement, ∀ i ≤ k, scaledJetNormSq i (m t) z ≤ C * m t z ^ 2 := by
  obtain ⟨C, hC⟩ := hm.scaledJetNormSq_iteratedDeriv_le 0 k 1
  refine ⟨C, fun t ht z hz i hi => le_trans (scaledJetNormSq_mono hi _ _) ?_⟩
  have := hC t ht z hz
  simpa [iteratedDeriv_zero] using this

theorem weightFormula_bounds_near_origin {r L la R W κ e : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hL2 : L ≤ 2 * r) (hLr : r ≤ L)
    (hla : r ≤ la) (hla4 : la ≤ 4 * r) (hW : 1 ≤ W) (hW9 : W ≤ 9) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (he : 0 ≤ e)
    (he1 : e ≤ 1) :
    (R * L ^ κ * √W)⁻¹ * la ^ e ≤ 4 * r ^ (e - κ) ∧ ((R * L ^ κ * √W)⁻¹ * la ^ e)⁻¹ ≤ 6 * R * r ^ (κ - e) := by
  have hL : 0 < L := lt_of_lt_of_le hr hLr
  have hla0 : 0 < la := lt_of_lt_of_le hr hla
  have hrk : 0 < r ^ κ := Real.rpow_pos_of_pos hr κ
  have hre : 0 < r ^ e := Real.rpow_pos_of_pos hr e
  have hLk : r ^ κ ≤ L ^ κ := Real.rpow_le_rpow hr.le hLr hκ
  have hsW : 1 ≤ √W := Real.one_le_sqrt.2 hW
  have hsW3 : √W ≤ 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hW9
  have hlae : la ^ e ≤ 4 * r ^ e := by
    calc la ^ e ≤ (4 * r) ^ e := Real.rpow_le_rpow hla0.le hla4 he
      _ = 4 ^ e * r ^ e := Real.mul_rpow (by norm_num) hr.le
      _ ≤ 4 * r ^ e := by
        gcongr
        calc (4 : ℝ) ^ e ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 4 := Real.rpow_one 4
  have hLk2 : L ^ κ ≤ 2 * r ^ κ := by
    calc L ^ κ ≤ (2 * r) ^ κ := Real.rpow_le_rpow hL.le hL2 hκ
      _ = 2 ^ κ * r ^ κ := Real.mul_rpow (by norm_num) hr.le
      _ ≤ 2 * r ^ κ := by
        gcongr
        calc (2 : ℝ) ^ κ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
          _ = 2 := Real.rpow_one 2
  have hlae' : r ^ e ≤ la ^ e := Real.rpow_le_rpow hr.le hla he
  constructor
  · have h1 : (R * L ^ κ * √W)⁻¹ ≤ (r ^ κ)⁻¹ := by
      apply inv_anti₀ hrk
      nlinarith [mul_le_mul hLk hsW zero_le_one (le_of_lt (lt_of_lt_of_le hrk hLk)),
        mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (lt_of_lt_of_le hrk hLk) (by linarith : (0:ℝ) < √W)))]
    calc (R * L ^ κ * √W)⁻¹ * la ^ e ≤ (r ^ κ)⁻¹ * (4 * r ^ e) :=
          mul_le_mul h1 hlae (Real.rpow_nonneg hla0.le e) (inv_nonneg.2 hrk.le)
      _ = 4 * r ^ (e - κ) := by rw [Real.rpow_sub hr]; field_simp
  · rw [mul_inv, inv_inv]
    calc R * L ^ κ * √W * (la ^ e)⁻¹ ≤ R * (2 * r ^ κ) * 3 * (r ^ e)⁻¹ := by
          gcongr
      _ = 6 * R * r ^ (κ - e) := by rw [Real.rpow_sub hr]; field_simp; ring

theorem weightFormula_bounds_away_from_origin {L R W κ : ℝ} (hR : 1 ≤ R) (hL : 1 / 2 ≤ L) (hL1 : L ≤ 1) (hW : 1 ≤ W) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) : W * ((R * L ^ κ * √W)⁻¹) ^ 2 ≤ 4 ∧ ((R * L ^ κ * √W)⁻¹)⁻¹ ^ 2 ≤ R ^ 2 * W := by
  have hL0 : 0 < L := by linarith
  have hLk : L ≤ L ^ κ := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ κ := Real.rpow_le_rpow_of_exponent_ge hL0 hL1 hκ1
  have hLk1 : L ^ κ ≤ 1 := Real.rpow_le_one hL0.le hL1 hκ
  have hsq : (R * L ^ κ * √W) ^ 2 = (R * L ^ κ) ^ 2 * W := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hp : 1 / 2 ≤ R * L ^ κ := by nlinarith
  constructor
  · rw [inv_pow, hsq, mul_inv, ← mul_assoc, mul_comm W, mul_assoc, mul_inv_cancel₀ (by linarith), mul_one,
      inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  · rw [inv_inv, hsq]
    have : (R * L ^ κ) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow]; nlinarith [pow_le_one₀ (n := 2) (by positivity : (0:ℝ) ≤ L ^ κ) hLk1, sq_nonneg R]
    nlinarith

theorem slowWeight_le_two_add_norm (hG : ScaleFunctionsProperties) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : slowWeight z ≤ 2 + ‖z‖ := by
  obtain ⟨-, hchi, -⟩ := hG
  obtain ⟨h0, h1, -⟩ := hchi z
  have hr : 0 < ‖z‖ := by linarith
  have hs : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlog : -Real.log ‖z‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
    rw [Real.log_inv] at this
    have : ‖z‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr (by norm_num)]; linarith
    linarith
  unfold slowWeight
  rcases le_total 0 (Real.log ‖z‖) with hl | hl
  · nlinarith [mul_nonneg h0 hl]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hl)]

theorem exists_two_add_rpow_le_mul_exp {q d : ℝ} (_hq : 0 ≤ q) (hd : 0 < d) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → (2 + x) ^ q ≤ C * Real.exp (d * x) := by
  set N := ⌈q⌉₊
  refine ⟨(d ^ N)⁻¹ * Real.exp (2 * d) * N.factorial, fun x hx => ?_⟩
  have h1 : (2 + x) ^ q ≤ (2 + x) ^ N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil q)
  have h2 := Real.pow_div_factorial_le_exp (d * (2 + x)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  calc (2 + x) ^ q ≤ (2 + x) ^ N := h1
    _ = (d ^ N)⁻¹ * (d ^ N * (2 + x) ^ N) := by field_simp
    _ ≤ (d ^ N)⁻¹ * (Real.exp (d * (2 + x)) * N.factorial) := by gcongr
    _ = _ := by rw [show d * (2 + x) = 2 * d + d * x by ring, Real.exp_add]; ring

theorem exists_slowWeight_rpow_le_mul_exp (hG : ScaleFunctionsProperties) {q d : ℝ} (hd : 0 < d ∨ (d = 0 ∧ q ≤ 0)) :
    ∃ C, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → slowWeight z ^ q ≤ C * Real.exp (d * ‖z‖) := by
  have hR : ∀ z, 1 ≤ slowWeight z := fun z => (hG.2.2.1 z).2.2.1
  rcases hd with hd | ⟨rfl, hq⟩
  · obtain ⟨C, hC⟩ := exists_two_add_rpow_le_mul_exp (le_max_right q 0) hd
    refine ⟨C, fun z hz => ?_⟩
    calc slowWeight z ^ q ≤ slowWeight z ^ max q 0 := Real.rpow_le_rpow_of_exponent_le (hR z) (le_max_left _ _)
      _ ≤ (2 + ‖z‖) ^ max q 0 := Real.rpow_le_rpow (by linarith [hR z]) (slowWeight_le_two_add_norm hG hz) (le_max_right _ _)
      _ ≤ _ := hC _ (norm_nonneg _)
  · refine ⟨1, fun z _ => ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hR z) hq
end WeightedFieldDecomposition
end MonopoleEquations
