import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SliceActionTensorNorm

theorem piLp_norm_le_of_forall_norm_le {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (x : PiLp 2 fun _ : Fin 4 => W)
    (y : PiLp 2 fun _ : Fin 4 => W') (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) :
    ‖x‖ ≤ c * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

def actionTensor (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : CotangentTensor RepresentationSpace := WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.infinitesimalAction (a i) v

@[simp] theorem actionTensor_apply (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (i : Fin 4) : actionTensor a v i = bifundamentalDoubletFirstRep.infinitesimalAction (a i) v := rfl

theorem norm_actionTensor_le (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : ‖actionTensor a v‖ ≤ (‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖v‖) * ‖a‖ :=
  piLp_norm_le_of_forall_norm_le _ _ _ (by positivity) fun i => by
    calc ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction‖ * ‖a i‖ * ‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring

theorem le_norm_actionTensor {m : ℝ} (hm : 0 < m) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (h : ∀ i, m * ‖a i‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖) :
    m * ‖a‖ ≤ ‖actionTensor a v‖ := by
  have := piLp_norm_le_of_forall_norm_le a (actionTensor a v) (1 / m) (by positivity) fun i => by
    rw [actionTensor_apply, div_mul_eq_mul_div, one_mul, le_div_iff₀ hm, mul_comm]; exact h i
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm] at this
  linarith

theorem inner_actionTensor_eq_zero_of_mem_normalSlice (a : CotangentTensor RankTwoGaugeAlgebra) (B : CotangentTensor RepresentationSpace) (hB : ∀ i, B i ∈ normalSlice) : ⟪B, actionTensor a firstRepBasePointAtOne⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [actionTensor_apply, real_inner_comm]
  exact hB i (a i)

theorem norm_le_norm_add_actionTensor_of_mem_normalSlice (a : CotangentTensor RankTwoGaugeAlgebra) (B : CotangentTensor RepresentationSpace) (hB : ∀ i, B i ∈ normalSlice) :
    ‖B‖ ≤ ‖B + actionTensor a firstRepBasePointAtOne‖ ∧ ‖actionTensor a firstRepBasePointAtOne‖ ≤ ‖B + actionTensor a firstRepBasePointAtOne‖ := by
  have h : ‖B + actionTensor a firstRepBasePointAtOne‖ ^ 2 = ‖B‖ ^ 2 + ‖actionTensor a firstRepBasePointAtOne‖ ^ 2 := by
    have := norm_add_sq_real B (actionTensor a firstRepBasePointAtOne)
    rw [inner_actionTensor_eq_zero_of_mem_normalSlice a B hB] at this; linarith
  constructor <;>
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    nlinarith [sq_nonneg ‖B‖, sq_nonneg ‖actionTensor a firstRepBasePointAtOne‖]

theorem eq_add_actionTensor_add_actionTensor (a : CotangentTensor RankTwoGaugeAlgebra) (φ : RepresentationSpace) (B B' : CotangentTensor RepresentationSpace)
    (h : ∀ i, B' i = B i + bifundamentalDoubletFirstRep.infinitesimalAction (a i) (firstRepBasePointAtOne + φ)) : B' = (B + actionTensor a firstRepBasePointAtOne) + actionTensor a φ := by
  ext1 i
  simp [h i, add_assoc]

theorem principalSymbol_eq_add_sum_symbol (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (B B' : CotangentTensor RepresentationSpace)
    (h : ∀ i, B' i = B i + bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) :
    principalSymbol bifundamentalDoubletFirstRep.symbol B' = principalSymbol bifundamentalDoubletFirstRep.symbol B + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) v) := by
  simp [principalSymbol, h, Finset.sum_add_distrib]

end SliceActionTensorNorm
open SliceActionTensorNorm

theorem unitaryGaugeNormComparison_of_existsSeedCoordinates [Fact ExistsSeedCoordinates] : UnitaryGaugeNormComparison := by
  obtain ⟨η, A, m, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hm := hS.constant_pos
  set C : ℝ := ‖bifundamentalDoubletFirstRep.infinitesimalAction (r := 2) (s := 2) (V := RepresentationSpace)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set S : ℝ := ‖principalSymbol (W := RepresentationSpace) bifundamentalDoubletFirstRep.symbol‖ with hSd
  refine ⟨min m (m / (2 * C)), lt_min hm (by positivity),
    2 + 2 / m + (1 + C * ‖firstRepBasePointAtOne‖ + m) + S / m, by positivity, ?_⟩
  intro a φ B B' hφ hφn hB hB'
  have hφ1 : ‖φ‖ ≤ m := hφn.trans (min_le_left _ _)
  have hφ2 : C * ‖φ‖ ≤ m / 2 := by
    have : ‖φ‖ ≤ m / (2 * C) := hφn.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hY : ‖actionTensor a φ‖ ≤ m / 2 * ‖a‖ := by
    refine (norm_actionTensor_le a φ).trans ?_
    gcongr
    refine le_trans ?_ hφ2
    gcongr
    linarith
  have hRu : ‖actionTensor a firstRepBasePointAtOne‖ ≤ C * ‖firstRepBasePointAtOne‖ * ‖a‖ := by
    refine (norm_actionTensor_le a firstRepBasePointAtOne).trans ?_
    gcongr
    linarith
  have hRl : m * ‖a‖ ≤ ‖actionTensor a firstRepBasePointAtOne‖ :=
    le_norm_actionTensor hm a firstRepBasePointAtOne fun i => (hS.norm_le_symbol_sum_of_near_seed a firstRepBasePointAtOne (by simpa using hm.le)).2 i
  obtain ⟨p1, p2⟩ := norm_le_norm_add_actionTensor_of_mem_normalSlice a B hB
  have hsp := eq_add_actionTensor_add_actionTensor a φ B B' hB'
  have hlow : ‖B + actionTensor a firstRepBasePointAtOne‖ - ‖actionTensor a φ‖ ≤ ‖B'‖ := by
    rw [hsp]
    have h2 := norm_sub_norm_le (B + actionTensor a firstRepBasePointAtOne) (-actionTensor a φ)
    simpa [sub_neg_eq_add, norm_neg] using h2
  have hup : ‖B'‖ ≤ ‖B‖ + ‖actionTensor a firstRepBasePointAtOne‖ + ‖actionTensor a φ‖ := by
    rw [hsp]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have ha0 := norm_nonneg a
  have hB0 := norm_nonneg B
  have hB'0 := norm_nonneg B'
  have hS0 : 0 ≤ S := norm_nonneg _
  have hsd0 := norm_nonneg (firstRepBasePointAtOne : RepresentationSpace)
  have hratio_nonneg : 0 ≤ S / m := by positivity
  have hCs : 0 ≤ C * ‖firstRepBasePointAtOne‖ := by positivity
  have h2m : 0 ≤ 2 / m := by positivity
  have l1 : ‖B‖ ≤ 2 * ‖B'‖ := by linarith
  have l2 : m * ‖a‖ ≤ 2 * ‖B'‖ := by linarith
  have l3 : ‖a‖ ≤ 2 / m * ‖B'‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hratio_nonneg hB'0, mul_nonneg hCs hB'0, mul_nonneg hm.le hB'0]
  · have : ‖B'‖ ≤ ‖B‖ + (C * ‖firstRepBasePointAtOne‖ + m) * ‖a‖ := by nlinarith
    nlinarith [mul_nonneg hratio_nonneg ha0, mul_nonneg hratio_nonneg hB0, mul_nonneg h2m ha0, mul_nonneg h2m hB0,
      mul_nonneg hCs hB0, mul_nonneg hm.le hB0]
  · intro h0
    have hv : ‖(firstRepBasePointAtOne + φ) - firstRepBasePointAtOne‖ ≤ m := by simpa using hφ1
    have hn := (hS.norm_le_symbol_sum_of_near_seed a (firstRepBasePointAtOne + φ) hv).1
    have hs := principalSymbol_eq_add_sum_symbol a (firstRepBasePointAtOne + φ) B B' hB'
    rw [h0] at hs
    have he : ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) (firstRepBasePointAtOne + φ)) = -principalSymbol bifundamentalDoubletFirstRep.symbol B := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs.symm
    rw [he, norm_neg] at hn
    have hb : ‖principalSymbol bifundamentalDoubletFirstRep.symbol B‖ ≤ S * ‖B‖ := ContinuousLinearMap.le_opNorm _ _
    have l4 : ‖a‖ ≤ S / m * ‖B‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
    nlinarith [mul_nonneg h2m hB0, mul_nonneg hCs hB0, mul_nonneg hm.le hB0]

instance instFactUnitaryGaugeNormComparison [Fact ExistsSeedCoordinates] : Fact UnitaryGaugeNormComparison := ⟨unitaryGaugeNormComparison_of_existsSeedCoordinates⟩

end MonopoleEquations
