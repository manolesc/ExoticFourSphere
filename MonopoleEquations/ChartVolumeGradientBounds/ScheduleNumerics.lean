import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
open scoped Real
open Set Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace ScheduleNumerics

def NumericalConditions (C C₀ η θ R₁ L : ℝ) : Prop :=
  θ⁻¹ + 20 ≤ R₁ ∧ θ⁻¹ + 15 ≤ R₁ - 5 * C ∧ 0 ≤ R₁ - 5 * C ∧ 2 * |C₀| + 1 ≤ η * Real.exp (R₁ / 2) ∧
  2 ≤ θ * Real.exp (R₁ / 2) ∧ 1 ≤ L ∧ Real.exp (-(errorZoneDepth L / 10)) ≤ (L ^ 5)⁻¹ ∧
  L⁻¹ ≤ L ^ (-1 / 3 : ℝ) * L ^ (-1 / 15 : ℝ) ∧ (2 + 2 * |C₀|) * L ^ (-1 / 15 : ℝ) ≤ η ∧
  L ^ (-1 / 3 : ℝ) ≤ 1 ∧ 0 < L ^ (-1 / 3 : ℝ) ∧ 0 < L ^ (-1 / 15 : ℝ) ∧
  L ^ (-7 / 5 : ℝ) = L⁻¹ * L ^ (-1 / 3 : ℝ) * L ^ (-1 / 15 : ℝ) ∧
  Real.exp (R₁ / 2) ≤ L ^ 3 ∧ |C₀| * Real.exp (R₁ / 2) ≤ L ^ 2 ∧ L⁻¹ ≤ θ ∧ 2 / L ≤ θ

lemma staggeredStep_six_one : staggeredStep 6 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem weight_bounds_of_numericalConditions (a : DeformationData) (hS : ScheduleProperties a)
    (hN : NumericalConditions a.constant a.baseConstant a.eta a.theta a.radiusOffset a.depth) (s : ℝ) :
    0 < a.weight s ∧ a.weight s ≤ a.constantData.gluing.depth⁻¹ ∧ 0 ≤ a.cutoffWeight s ∧
    Real.exp (-(errorZoneDepth a.constantData.gluing.depth / 10)) + a.cutoffWeight s + a.baseConstant * (a.periodScale s * a.angularPeriod s) ≤ a.eta * a.weight s ∧
    (-2 ≤ a.baseTime s → a.weight s * (a.baseConstant * a.constantData.gluing.depth ^ 2) ≤ 1) := by
  have hLd : a.constantData.gluing.depth = a.depth := rfl
  rw [hLd]
  unfold DeformationData.weight DeformationData.cutoffWeight
  obtain ⟨-, -, -, -, -, -, -, -, -, hS⟩ := hS
  obtain ⟨-, -, -, h26, -, h56, hst, h46, h26', hl3, hl100, hep0, hep, -⟩ := hS s
  have ht0 : s ≤ 5 / 6 → ¬ (-2 ≤ a.baseTime s) := by
    intro h h2; unfold DeformationData.baseTime at h2; rw [hst h] at h2; norm_num at h2
  obtain ⟨-, -, -, hRη, -, hL1, hE, hupq, hq, hp1, hp0, hq0, h75, hexL3, hC0L2, -, -⟩ := hN
  set L := a.depth with hL
  set p := L ^ (-1 / 3 : ℝ)
  set q := L ^ (-1 / 15 : ℝ)
  set u := L⁻¹ with hu
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := inv_pos.mpr hL0
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hLu : L * u = 1 := mul_inv_cancel₀ hL0.ne'
  have hpow : ∀ k : ℕ, (L ^ k)⁻¹ = u ^ k := fun k => (inv_pow L k).symm
  rw [hpow] at hE hl3
  have hep' : a.angularPeriod s ≤ 2 * u := by rw [div_eq_mul_inv] at hep; exact hep
  have hl0 : 0 < a.periodScale s := lt_of_lt_of_le (pow_pos hu0 3) hl3
  have hC0 : a.baseConstant * (a.periodScale s * a.angularPeriod s) ≤ |a.baseConstant| * (a.periodScale s * a.angularPeriod s) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hl0.le hep0.le)
  have hA0 : 0 ≤ |a.baseConstant| := abs_nonneg _
  have hexp0 : 0 < Real.exp (a.radiusOffset / 2) := Real.exp_pos _
  have hu52 : u ^ 5 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hu54 : u ^ 5 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hu2 : u ^ 2 ≤ u * (p * q) := by rw [sq]; exact mul_le_mul_of_nonneg_left hupq hu0.le
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  by_cases h5 : s ≤ 5 / 6
  · rw [if_pos h5]
    by_cases h4 : s ≤ 4 / 6
    · rw [if_pos h4, min_eq_left (h46 h4), h75]
      have hle : a.periodScale s * a.angularPeriod s ≤ 2 * u ^ 2 := by
        by_cases h2 : s ≤ 2 / 6
        · have h2e := (h26 h2).2
          rw [div_eq_mul_inv, hpow] at h2e
          calc a.periodScale s * a.angularPeriod s ≤ 1 * (2 * u ^ 4) := mul_le_mul (by linarith) h2e hep0.le (by norm_num)
            _ ≤ 2 * u ^ 2 := by nlinarith [pow_le_pow_of_le_one hu0.le hu1 (show 2 ≤ 4 by norm_num)]
        · have h2l := h26' (by linarith)
          calc a.periodScale s * a.angularPeriod s ≤ u * (2 * u) := mul_le_mul h2l hep' hep0.le hu0.le
            _ = 2 * u ^ 2 := by ring
      refine ⟨mul_pos hu0 hp0, mul_le_of_le_one_right hu0.le hp1,
        (mul_pos (mul_pos hu0 hp0) hq0).le, ?_, fun h => absurd h (ht0 h5)⟩
      calc Real.exp (-(errorZoneDepth L / 10)) + u * p * q + a.baseConstant * (a.periodScale s * a.angularPeriod s)
          ≤ u * (p * q) + u * p * q + |a.baseConstant| * (2 * (u * (p * q))) := by
            gcongr ?_ + _ + ?_
            · linarith
            · exact hC0.trans (mul_le_mul_of_nonneg_left (by linarith) hA0)
        _ = (u * p) * ((2 + 2 * |a.baseConstant|) * q) := by ring
        _ ≤ (u * p) * a.eta := mul_le_mul_of_nonneg_left hq (mul_pos hu0 hp0).le
        _ = a.eta * (u * p) := by ring
    · have h2l := h26' (by linarith)
      rw [if_neg h4, min_eq_right h2l]
      refine ⟨mul_pos hl0 hp0, (mul_le_of_le_one_right hl0.le hp1).trans h2l, le_rfl, ?_,
        fun h => absurd h (ht0 h5)⟩
      have hE' : Real.exp (-(errorZoneDepth L / 10)) ≤ a.periodScale s * u := by
        calc Real.exp (-(errorZoneDepth L / 10)) ≤ u ^ 3 * u ^ 2 := by rw [← pow_add]; exact hE
          _ ≤ a.periodScale s * u := mul_le_mul hl3 (by nlinarith) (by positivity) hl0.le
      calc Real.exp (-(errorZoneDepth L / 10)) + 0 + a.baseConstant * (a.periodScale s * a.angularPeriod s)
          ≤ a.periodScale s * u + |a.baseConstant| * (a.periodScale s * (2 * u)) := by
            rw [add_zero]
            exact add_le_add hE' (hC0.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hep' hl0.le) hA0))
        _ = a.periodScale s * u * (1 + 2 * |a.baseConstant|) := by ring
        _ ≤ a.periodScale s * (p * q) * (2 + 2 * |a.baseConstant|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hupq hl0.le) (by linarith) (by positivity)
              (mul_nonneg hl0.le hpq0.le)
        _ = (a.periodScale s * p) * ((2 + 2 * |a.baseConstant|) * q) := by ring
        _ ≤ (a.periodScale s * p) * a.eta := mul_le_mul_of_nonneg_left hq (mul_pos hl0 hp0).le
        _ = a.eta * (a.periodScale s * p) := by ring
  · have h4 : ¬ s ≤ 4 / 6 := by intro h; exact h5 (by linarith)
    rw [if_neg h5, if_neg h4]
    have hl := (h56 (by linarith)).2
    rw [hpow] at hl
    have hW : Real.exp (a.radiusOffset / 2) / L ^ 4 = Real.exp (a.radiusOffset / 2) * u ^ 4 := by
      rw [div_eq_mul_inv, hpow]
    rw [hW, hl]
    have hu40 : 0 ≤ u ^ 4 := pow_nonneg hu0.le 4
    refine ⟨mul_pos hexp0 (pow_pos hu0 4), ?_, le_rfl, ?_, fun _ => ?_⟩
    · calc Real.exp (a.radiusOffset / 2) * u ^ 4 ≤ L ^ 3 * u ^ 4 := mul_le_mul_of_nonneg_right hexL3 hu40
        _ = (L * u) ^ 3 * u := by ring
        _ = u := by rw [hLu]; ring
    · rw [hl] at hC0
      calc Real.exp (-(errorZoneDepth L / 10)) + 0 + a.baseConstant * (u ^ 3 * a.angularPeriod s)
          ≤ u ^ 4 + |a.baseConstant| * (u ^ 3 * (2 * u)) := by
            rw [add_zero]
            exact add_le_add (hE.trans hu54) (hC0.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hep' (pow_nonneg hu0.le 3)) hA0))
        _ = (2 * |a.baseConstant| + 1) * u ^ 4 := by ring
        _ ≤ (a.eta * Real.exp (a.radiusOffset / 2)) * u ^ 4 := mul_le_mul_of_nonneg_right hRη hu40
        _ = a.eta * (Real.exp (a.radiusOffset / 2) * u ^ 4) := by ring
    · calc Real.exp (a.radiusOffset / 2) * u ^ 4 * (a.baseConstant * L ^ 2) = (a.baseConstant * Real.exp (a.radiusOffset / 2)) * u ^ 2 * (L * u) ^ 2 := by
            ring
        _ = (a.baseConstant * Real.exp (a.radiusOffset / 2)) * u ^ 2 := by rw [hLu]; ring
        _ ≤ (|a.baseConstant| * Real.exp (a.radiusOffset / 2)) * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hexp0.le)
              (pow_nonneg hu0.le 2)
        _ ≤ L ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hC0L2 (pow_nonneg hu0.le 2)
        _ = (L * u) ^ 2 := by ring
        _ = 1 := by rw [hLu]; ring

theorem constantInequalities_of_numericalConditions (a : DeformationData) (C₁ : ℝ) (hS : ScheduleProperties a) (ok : a.IsAdmissible C₁) (hRm : CutoffFunctionProperties)
    (hN : NumericalConditions a.constant a.baseConstant a.eta a.theta a.radiusOffset a.depth) : ConstantInequalities a := by
  have hs := hS.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hC, -, hR, -, hθ, -⟩ := ok.constant_bounds
  have hN' := hN
  obtain ⟨h20, h15, -, -, hθe, hL1, -, -, -, -, -, -, -, -, -, huθ, h2θ⟩ := hN
  have hL0 : 0 < a.depth := by linarith
  have hu0 : 0 < a.depth⁻¹ := inv_pos.mpr hL0
  have hu1 : a.depth⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  obtain ⟨-, -, -, -, hT⟩ := hRm.timeProfile_properties a hC hR
  obtain ⟨-, -, -, -, -, h56, hst, -, -, -, -, hep0, hep, -⟩ := hs 1
  have hl1 : a.periodScale 1 = a.depth⁻¹ ^ 3 := by rw [(h56 (by norm_num)).2, inv_pow]
  have hW1 : a.weight 1 = Real.exp (a.radiusOffset / 2) * a.depth⁻¹ ^ 4 := by
    unfold DeformationData.weight; rw [if_neg (by norm_num), div_eq_mul_inv, inv_pow]
  have hep1 : a.angularPeriod 1 ≤ 2 * a.depth⁻¹ := by rw [div_eq_mul_inv] at hep; exact hep
  have hu3 : a.depth⁻¹ ^ 3 ≤ a.depth⁻¹ := pow_le_of_le_one hu0.le hu1 (by norm_num)
  refine ⟨fun s _ => weight_bounds_of_numericalConditions a hS hN' s, ?_, ⟨h20, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold DeformationData.baseTime; rw [(hs 0).2.2.2.2.2.2.1 (by norm_num)]; norm_num
  · unfold DeformationData.defaultRadius
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ a.constant) (by linarith : 0 ≤ a.capRadius + 3)
    linarith
  · rw [hl1]; linarith
  · linarith
  · rw [hl1, hW1]
    calc a.depth⁻¹ ^ 3 * a.angularPeriod 1 ≤ a.depth⁻¹ ^ 3 * (2 * a.depth⁻¹) :=
          mul_le_mul_of_nonneg_left hep1 (pow_nonneg hu0.le 3)
      _ = 2 * a.depth⁻¹ ^ 4 := by ring
      _ ≤ (a.theta * Real.exp (a.radiusOffset / 2)) * a.depth⁻¹ ^ 4 := mul_le_mul_of_nonneg_right hθe (pow_nonneg hu0.le 4)
      _ = a.theta * (Real.exp (a.radiusOffset / 2) * a.depth⁻¹ ^ 4) := by ring
  · unfold DeformationData.cutoffWeight; rw [if_neg (by norm_num)]
  · exact (hT _).2.2.2.1 (by linarith)
  · exact (hT _).2.2.2.1 (by have := inv_pos.mpr hθ; linarith)
  · unfold DeformationData.baseTime; rw [staggeredStep_six_one]; norm_num

theorem eventually_numericalConditions (C C₀ η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ R₁ in atTop, ∀ᶠ L in atTop, NumericalConditions C C₀ η θ R₁ L := by
  have hA0 : 0 ≤ |C₀| := abs_nonneg _
  filter_upwards [eventually_ge_atTop (max (max (θ⁻¹ + 20) (θ⁻¹ + 15 + 5 * C))
    (max (2 * (2 * |C₀| + 1) / η) (4 / θ)))] with R₁ hM
  simp only [max_le_iff] at hM
  obtain ⟨⟨h20, h15⟩, hRη, hRθ⟩ := hM
  have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hex := Real.add_one_le_exp (R₁ / 2)
  have hex0 : 0 < Real.exp (R₁ / 2) := Real.exp_pos _
  rw [div_le_iff₀ hη] at hRη
  rw [div_le_iff₀ hθ] at hRθ
  have hE1 : 2 * |C₀| + 1 ≤ η * Real.exp (R₁ / 2) := by
    have := mul_le_mul_of_nonneg_left hex hη.le
    nlinarith
  have hE2 : 2 ≤ θ * Real.exp (R₁ / 2) := by
    have := mul_le_mul_of_nonneg_left hex hθ.le
    nlinarith
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually
    (gt_mem_nhds (div_pos hη (by positivity : (0 : ℝ) < 2 + 2 * |C₀|)))
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).bound
    (by norm_num : (0 : ℝ) < 1 / 50)
  filter_upwards [eventually_ge_atTop (max 1 (max (Real.exp (R₁ / 2))
    (max (|C₀| * Real.exp (R₁ / 2)) (max θ⁻¹ (2 / θ))))), hq, hlog] with L hL hqL hlL
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLe, hLC, hLθ, hL2θ⟩ := hL
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < L ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hq0 : 0 < L ^ (-1 / 15 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hLL3 : L ≤ L ^ 3 := by nlinarith [one_le_pow₀ (M₀ := ℝ) hL1 (n := 2)]
  have hLL2 : L ≤ L ^ 2 := by nlinarith
  refine ⟨h20, by linarith, by linarith, hE1, hE2, hL1, ?_, ?_, ?_,
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num), hp0, hq0, ?_, by linarith, by linarith,
    inv_le_of_inv_le₀ hθ hLθ, ?_⟩
  · have hlg : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hb : 0 < L ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg hlg, Real.norm_of_nonneg hb.le] at hlL
    have h5 : Real.exp (5 * Real.log L) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL0]
    rw [← h5, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    unfold errorZoneDepth
    linarith
  · rw [← Real.rpow_add hL0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · rw [show (-1 / 15 : ℝ) = -(1 / 15) by norm_num]
    rw [lt_div_iff₀ (by positivity)] at hqL
    linarith
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  · rw [div_le_iff₀ hL0]
    rw [div_le_iff₀ hθ] at hL2θ
    linarith

end ScheduleNumerics

theorem constantInequalitiesHold_of_schedule [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] : ConstantInequalitiesHold := by
  have hnum := HoldsForAdmissibleData.of_eventually_large (N := fun _ _ _ _ C _ _ C₀ η θ R₁ L => 0 < η → 0 < θ → ScheduleNumerics.NumericalConditions C C₀ η θ R₁ L)
    (by
      intro c κ CB Ks C C₁ R C₀ η θ
      by_cases h : 0 < η ∧ 0 < θ
      · filter_upwards [ScheduleNumerics.eventually_numericalConditions C C₀ η θ h.1 h.2] with R₁ hR
        filter_upwards [hR] with L hL
        exact fun _ _ => hL
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h)
  refine ((Fact.out : SchedulePropertiesHold).and_const hnum).mono fun a C' C₁ _ ok h => ?_
  obtain ⟨hS, _, _, hN⟩ := h
  obtain ⟨-, -, -, -, -, hη, hθ, -⟩ := ok.constant_bounds
  exact ScheduleNumerics.constantInequalities_of_numericalConditions a C₁ hS ok Fact.out (hN hη hθ)

instance instFactConstantInequalitiesHold [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] : Fact ConstantInequalitiesHold := ⟨constantInequalitiesHold_of_schedule⟩

end MonopoleEquations.BubbleGluing
