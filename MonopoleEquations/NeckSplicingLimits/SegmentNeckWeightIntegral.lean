import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightIntegral

lemma integral_mul_rpow_add_mul_eq (a k α : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hα : α ≠ 0) :
    ∫ σ in (0:ℝ)..1, k * (a + σ * k) ^ (α - 1) = ((a + k) ^ α - a ^ α) / α := by
  have hpos : ∀ σ ∈ uIcc (0:ℝ) 1, 0 < a + σ * k := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    have := mul_nonneg hσ.1 hk
    linarith
  have key : ((a + 1 * k) ^ α / α - (a + 0 * k) ^ α / α) = ((a + k) ^ α - a ^ α) / α := by
    simp [sub_div]
  rw [← key]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ => (a + σ * k) ^ α / α)
  · intro σ hσ
    have h0 : HasDerivAt (fun σ : ℝ => a + σ * k) (1 * k) σ :=
      ((hasDerivAt_id σ).mul_const k).const_add a
    have h1 := (h0.rpow_const (p := α) (Or.inl (hpos σ hσ).ne')).div_const α
    exact h1.congr_deriv (by rw [one_mul, mul_right_comm, mul_div_cancel_right₀ _ hα])
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const
    · exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    · intro σ hσ; exact Or.inl (hpos σ hσ).ne'

lemma intervalIntegrable_mul_rpow_add_mul (a k α : ℝ) (ha : 0 < a) (hk : 0 ≤ k) :
    IntervalIntegrable (fun σ => k * (a + σ * k) ^ (α - 1)) volume 0 1 := by
  have hpos : ∀ σ ∈ uIcc (0:ℝ) 1, 0 < a + σ * k := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    have := mul_nonneg hσ.1 hk
    linarith
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.mul
  apply ContinuousOn.rpow_const
  · exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  · intro σ hσ; exact Or.inl (hpos σ hσ).ne'

lemma mul_neckWeight_div_le (θ c a b ℓ r σ : ℝ) (hθ : 0 < θ) (hc : 0 < c) (ha : 0 < a) (hσ : 0 ≤ σ) (hℓ : 0 ≤ ℓ)
    (har : a ≤ r) (hrb : r ≤ b) (hcr : c * σ * ℓ ≤ r) :
    ℓ * (neckWeight θ a b r / r) ≤ (2 / c * a ^ θ) * (c * ℓ / 2 * (a / 2 + σ * (c * ℓ / 2)) ^ (-θ - 1)) +
      (2 / c * b ^ (-min θ 1)) * (c * ℓ / 2 * (a / 2 + σ * (c * ℓ / 2)) ^ (min θ 1 - 1)) := by
  set q := a / 2 + σ * (c * ℓ / 2) with hqdef
  set θ' := min θ 1 with hθ'
  have hr : 0 < r := lt_of_lt_of_le ha har
  have hb : 0 < b := lt_of_lt_of_le hr hrb
  have hq : 0 < q := by
    have := mul_nonneg hσ (mul_nonneg hc.le hℓ); nlinarith
  have hqr : q ≤ r := by
    have : σ * (c * ℓ / 2) = (c * σ * ℓ) / 2 := by ring
    rw [hqdef, this]; linarith
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  have hθ'1 : θ' ≤ 1 := min_le_right _ _
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have h1 : (a / r) ^ θ / r = a ^ θ * r ^ (-θ - 1) := by
    rw [Real.div_rpow ha.le hr.le, Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_one]
    field_simp
  have h2 : (r / b) ^ θ' / r = b ^ (-θ') * r ^ (θ' - 1) := by
    rw [Real.div_rpow hr.le hb.le, Real.rpow_sub hr, Real.rpow_neg hb.le, Real.rpow_one]
    field_simp
  have e1 : r ^ (-θ - 1) ≤ q ^ (-θ - 1) := Real.rpow_le_rpow_of_nonpos hq hqr (by linarith)
  have e2 : r ^ (θ' - 1) ≤ q ^ (θ' - 1) := Real.rpow_le_rpow_of_nonpos hq hqr (by linarith)
  have e3 : (r / b) ^ θ ≤ (r / b) ^ θ' :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hr hb) ((div_le_one hb).2 hrb) hθ'θ
  have hA : 0 ≤ a ^ θ := Real.rpow_nonneg ha.le _
  have hB : 0 ≤ b ^ (-θ') := Real.rpow_nonneg hb.le _
  have t1 : ℓ * ((a / r) ^ θ / r) ≤ (2 / c * a ^ θ) * (c * ℓ / 2 * q ^ (-θ - 1)) := by
    rw [h1]
    have : (2 / c * a ^ θ) * (c * ℓ / 2 * q ^ (-θ - 1)) = ℓ * (a ^ θ * q ^ (-θ - 1)) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hA) hℓ
  have t2 : ℓ * ((r / b) ^ θ / r) ≤ (2 / c * b ^ (-θ')) * (c * ℓ / 2 * q ^ (θ' - 1)) := by
    have : (2 / c * b ^ (-θ')) * (c * ℓ / 2 * q ^ (θ' - 1)) = ℓ * (b ^ (-θ') * q ^ (θ' - 1)) := by
      field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hℓ
    calc (r / b) ^ θ / r ≤ (r / b) ^ θ' / r := div_le_div_of_nonneg_right e3 hr.le
      _ = b ^ (-θ') * r ^ (θ' - 1) := h2
      _ ≤ b ^ (-θ') * q ^ (θ' - 1) := mul_le_mul_of_nonneg_left e2 hB
  unfold neckWeight
  rw [add_div, mul_add]
  exact add_le_add t1 t2

end NeckWeightIntegral

open NeckWeightIntegral in
theorem segmentNeckWeightIntegralBound : SegmentNeckWeightIntegralBound := by
  intro θ c hθ hc
  refine ⟨2 / c * 2 ^ θ / θ + 2 / c / min θ 1, by positivity, ?_⟩
  intro z x y a b ha hb h
  set ℓ := ‖y - x‖ with hℓdef
  set θ' := min θ 1 with hθ'def
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  have hℓ : 0 ≤ ℓ := norm_nonneg _
  set k := c * ℓ / 2 with hkdef
  have hk : 0 ≤ k := by positivity
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  have h1 := h 1 (right_mem_Icc.2 zero_le_one)
  have hcl : c * ℓ ≤ b := by
    have e : c * (‖x - z‖ + 1 * ℓ) = c * ‖x - z‖ + c * ℓ := by ring
    have : 0 ≤ c * ‖x - z‖ := by positivity
    linarith [h1.2.2, h1.2.1]
  have hZb : a / 2 + k ≤ b := by
    have : a ≤ b := h0.1.trans h0.2.1
    rw [hkdef]; linarith
  set g : ℝ → ℝ := fun σ => (2 / c * a ^ θ) * (k * (a / 2 + σ * k) ^ (-θ - 1)) +
    (2 / c * b ^ (-θ')) * (k * (a / 2 + σ * k) ^ (θ' - 1)) with hgdef
  by_cases hf : IntervalIntegrable
      (fun σ : ℝ => ℓ * (neckWeight θ a b ‖x + σ • (y - x) - z‖ / ‖x + σ • (y - x) - z‖)) volume 0 1
  swap
  · rw [intervalIntegral.integral_undef hf]; positivity
  have hi1 := intervalIntegrable_mul_rpow_add_mul (a / 2) k (-θ) (by positivity) hk
  have hi2 := intervalIntegrable_mul_rpow_add_mul (a / 2) k θ' (by positivity) hk
  have hg : IntervalIntegrable g volume 0 1 := (hi1.const_mul _).add (hi2.const_mul _)
  have hpt : ∀ σ ∈ Icc (0:ℝ) 1,
      ℓ * (neckWeight θ a b ‖x + σ • (y - x) - z‖ / ‖x + σ • (y - x) - z‖) ≤ g σ := by
    intro σ hσ
    obtain ⟨har, hrb, hcr⟩ := h σ hσ
    have hcr' : c * σ * ℓ ≤ ‖x + σ • (y - x) - z‖ := by
      have e : c * (‖x - z‖ + σ * ℓ) = c * ‖x - z‖ + c * σ * ℓ := by ring
      have : 0 ≤ c * ‖x - z‖ := by positivity
      linarith
    exact mul_neckWeight_div_le θ c a b ℓ _ σ hθ hc ha hσ.1 hℓ har hrb hcr'
  have hI : ∫ σ in (0:ℝ)..1, g σ = (2 / c * a ^ θ) * (((a / 2 + k) ^ (-θ) - (a / 2) ^ (-θ)) / (-θ)) +
      (2 / c * b ^ (-θ')) * (((a / 2 + k) ^ θ' - (a / 2) ^ θ') / θ') := by
    rw [hgdef, intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul (2 / c * a ^ θ),
      intervalIntegral.integral_const_mul (2 / c * b ^ (-θ')),
      integral_mul_rpow_add_mul_eq _ _ _ (by positivity) hk (neg_ne_zero.2 hθ.ne'), integral_mul_rpow_add_mul_eq _ _ _ (by positivity) hk hθ'0.ne']
  have hY : a ^ θ * (a / 2) ^ (-θ) = 2 ^ θ := by
    have : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
    have : 0 < (2:ℝ) ^ θ := Real.rpow_pos_of_pos two_pos θ
    rw [Real.rpow_neg (by positivity), Real.div_rpow ha.le (by norm_num)]
    field_simp
  have hbb : b ^ (-θ') * b ^ θ' = 1 := by
    rw [Real.rpow_neg hb.le]; exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hb θ').ne'
  have hX : 0 ≤ (a / 2 + k) ^ (-θ) := Real.rpow_nonneg (by positivity) _
  have hW : 0 ≤ (a / 2) ^ θ' := Real.rpow_nonneg (by positivity) _
  have hZ : (a / 2 + k) ^ θ' ≤ b ^ θ' := Real.rpow_le_rpow (by positivity) hZb hθ'0.le
  have hA : 0 ≤ a ^ θ := Real.rpow_nonneg ha.le _
  have hB : 0 ≤ b ^ (-θ') := Real.rpow_nonneg hb.le _
  have T1 : (2 / c * a ^ θ) * (((a / 2 + k) ^ (-θ) - (a / 2) ^ (-θ)) / (-θ)) ≤ 2 / c * 2 ^ θ / θ := by
    have e : (2 / c * a ^ θ) * (((a / 2 + k) ^ (-θ) - (a / 2) ^ (-θ)) / (-θ)) =
        2 / c * (a ^ θ * (a / 2) ^ (-θ)) / θ - 2 / c * a ^ θ * (a / 2 + k) ^ (-θ) / θ := by
      rw [div_neg]; ring
    rw [e, hY]
    have : 0 ≤ 2 / c * a ^ θ * (a / 2 + k) ^ (-θ) / θ := by positivity
    linarith
  have T2 : (2 / c * b ^ (-θ')) * (((a / 2 + k) ^ θ' - (a / 2) ^ θ') / θ') ≤ 2 / c / θ' := by
    have e : (2 / c * b ^ (-θ')) * (((a / 2 + k) ^ θ' - (a / 2) ^ θ') / θ') =
        2 / c * (b ^ (-θ') * (a / 2 + k) ^ θ') / θ' - 2 / c * b ^ (-θ') * (a / 2) ^ θ' / θ' := by
      ring
    rw [e]
    have : 0 ≤ 2 / c * b ^ (-θ') * (a / 2) ^ θ' / θ' := by positivity
    have : 2 / c * (b ^ (-θ') * (a / 2 + k) ^ θ') / θ' ≤ 2 / c * (b ^ (-θ') * b ^ θ') / θ' := by
      gcongr
    rw [hbb, mul_one] at this
    linarith
  calc _ ≤ ∫ σ in (0:ℝ)..1, g σ := intervalIntegral.integral_mono_on zero_le_one hf hg hpt
    _ ≤ _ := by rw [hI]; linarith

instance instFactSegmentNeckWeightIntegralBound : Fact SegmentNeckWeightIntegralBound := ⟨segmentNeckWeightIntegralBound⟩

end MonopoleEquations
