import MonopoleEquations.ControlledCharts.TraceSecondDerivBasePotentialPos
import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exists_traceSecondDeriv_bounds_of_endDepth_mem_Icc (s1 : ℝ) (hs1 : 4 ≤ s1)
    (hsm : ∀ a, 1 ≤ a → ∀ D j (w : ℂ), w ≠ 0 → w ≠ 1 → IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w)
    (huP : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear pantsLogDensity w ∧ 0 < traceSecondDeriv pantsLogDensity w) (D : TubeFace) (j : Fin 3) :
    ∃ cb Cb : ℝ, 0 < cb ∧ 0 ≤ Cb ∧ ∀ w : ℂ, w ≠ 0 → w ≠ 1 → s1 ≤ endDepth D j w → endDepth D j w ≤ s1 + 1 →
      cb ≤ traceSecondDeriv pantsLogDensity w ∧ |traceSecondDeriv (fun w => smoothRamp s1 (endDepth D j w)) w| ≤ Cb := by
  set S : Set ℂ := Icc (-(s1 + 1)) (-(s1 / 2)) ×ℂ Icc (-π) π
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hSre : ∀ l ∈ S, l.re < -1 := fun l hl => by
    have := (Complex.mem_reProdIm.1 hl).1.2; linarith
  have hK : IsCompact (logEndBasePoint D j '' S) := hS.image_of_continuousOn fun l hl =>
    (logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq D j l (hSre l hl)).2.2.1.continuousAt.continuousWithinAt
  have hK01 : ∀ w ∈ logEndBasePoint D j '' S, w ≠ 0 ∧ w ≠ 1 := by
    rintro _ ⟨l, hl, rfl⟩; exact ⟨(logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq D j l (hSre l hl)).1, (logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq D j l (hSre l hl)).2.1⟩
  obtain ⟨cb, hcb, hcbK⟩ := exists_pos_le_of_isCompact_of_pos hK (f := traceSecondDeriv pantsLogDensity)
    (fun w hw => (continuousAt_traceSecondDeriv ((huP w (hK01 w hw).1 (hK01 w hw).2).1.self_of_nhds)).continuousWithinAt)
    (fun w hw => (huP w (hK01 w hw).1 (hK01 w hw).2).2)
  obtain ⟨Cb, hCb, hCbK⟩ := exists_abs_le_of_isCompact hK (f := traceSecondDeriv (fun w => smoothRamp s1 (endDepth D j w)))
    (fun w hw => (continuousAt_traceSecondDeriv ((hsm s1 (by linarith) D j w (hK01 w hw).1
      (hK01 w hw).2).self_of_nhds)).continuousWithinAt)
  refine ⟨cb, Cb, hcb, hCb, fun w hw0 hw1 hlo hhi => ?_⟩
  obtain ⟨hhl, hre, him⟩ := logEndBasePoint_logEndBasePointInv_and_re_im D j w hw0 hw1 (by linarith)
  have hmem : w ∈ logEndBasePoint D j '' S := by
    refine ⟨logEndBasePointInv D j w, ?_, hhl⟩
    rw [Complex.mem_reProdIm]
    have hm := neighborFaceMultiplicity_eq_one_or_two D j
    refine ⟨⟨?_, ?_⟩, abs_le.1 him⟩
    · rw [hre]; rcases hm with h | h <;> rw [h] <;> linarith
    · rw [hre]; rcases hm with h | h <;> rw [h] <;> linarith
  exact ⟨hcbK w hmem, hCbK w hmem⟩

theorem exists_pantsEndLogDensity_eq_smooth_bounded {D : TubeFace} {j : Fin 3} {Rc : ComplexTwoSpace → ℝ} (hR : IsSmoothNear Rc 0) (h0 : Rc 0 = 0)
    (hev : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → pantsEndLogDensity D j (cornerCoordinates D j z).2 = Rc (0, z.2)) :
    ∃ (ρ : ℂ → ℝ) (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ < r → IsSmoothNear ρ s ∧ |ρ s| ≤ C * ‖s‖ ∧
      ‖fderiv ℝ ρ s‖ ≤ C ∧ |traceSecondDeriv ρ s| ≤ C ∧ (s ≠ 0 → pantsEndLogDensity D j (cornerCoordinates D j (1, s)).2 = ρ s) := by
  obtain ⟨r0, C, hr0, hC, hb⟩ := exists_bounds_slice_of_isSmoothNear_of_eq_zero hR h0
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨fun s => Rc (0, s), min r0 ε, C, lt_min hr0 hε, hC, fun s hs => ?_⟩
  have hs0 : ‖s‖ < r0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsε : ‖s‖ < ε := lt_of_lt_of_le hs (min_le_right _ _)
  obtain ⟨h1, h2, h3, h4⟩ := hb s hs0
  refine ⟨h1, h2, h3, h4, fun hsne => ?_⟩
  have hz : dist ((((ε / 2 : ℝ) : ℂ), s) : ComplexTwoSpace) 0 < ε := by
    rw [dist_zero_right, Prod.norm_def]
    refine max_lt ?_ hsε
    simp [abs_of_pos hε]; linarith
  have := hε' hz (Complex.ofReal_ne_zero.2 (by positivity)) hsne
  rw [cornerCoordinates_snd] at this; exact this

theorem eventually_exp_neg_half_lt_and_mul_sq_lt_two (r K A : ℝ) (hr : 0 < r) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∀ᶠ s3 in atTop, Real.exp (-(s3 - 1) / 2) < r ∧ ∀ b, s3 ≤ b → K * Real.exp (-b / 2) * (A + b) ^ 2 < 2 := by
  have t0 : Tendsto (fun s3 : ℝ => -(s3 - 1) / 2) atTop atBot := by
    refine Filter.tendsto_atBot.2 fun y => ?_
    filter_upwards [eventually_ge_atTop (1 - 2 * y)] with s hs; linarith
  have t1 : Tendsto (fun s3 : ℝ => Real.exp (-(s3 - 1) / 2)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp t0
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hev := ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * K + 1)))
  obtain ⟨B, hB⟩ := eventually_atTop.1 hev
  filter_upwards [t1.eventually (Iio_mem_nhds hr), eventually_ge_atTop (max B A)] with s3 h1 h2
  refine ⟨h1, fun b hb => ?_⟩
  have hbB : B ≤ b := le_trans (le_max_left _ _) (le_trans h2 hb)
  have hbA : A ≤ b := le_trans (le_max_right _ _) (le_trans h2 hb)
  have hX : (b / 2) ^ 2 * Real.exp (-(b / 2)) < 1 / (16 * K + 1) := by simpa using hB b hbB
  have hb0 : 0 ≤ b := le_trans hA hbA
  have hsq : (A + b) ^ 2 ≤ 16 * (b / 2) ^ 2 := by nlinarith
  have he : Real.exp (-b / 2) = Real.exp (-(b / 2)) := by ring_nf
  rw [he]
  have hE : 0 < Real.exp (-(b / 2)) := Real.exp_pos _
  calc K * Real.exp (-(b / 2)) * (A + b) ^ 2 ≤ K * Real.exp (-(b / 2)) * (16 * (b / 2) ^ 2) := by
        gcongr
    _ = 16 * K * ((b / 2) ^ 2 * Real.exp (-(b / 2))) := by ring
    _ ≤ 16 * K * (1 / (16 * K + 1)) := by gcongr
    _ < 2 := by rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith

theorem exists_of_nested_eventually {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∀ᶠ s1 in atTop, ∀ᶠ A in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ᶠ S2 in atTop, ∀ᶠ r1 in 𝓝[>] (0 : ℝ), ∀ᶠ s3 in atTop, P s1 A r S2 r1 s3) :
    ∃ s1 A r S2 r1 s3, P s1 A r S2 r1 s3 := by
  obtain ⟨s1, h⟩ := h.exists
  obtain ⟨A, h⟩ := h.exists
  obtain ⟨r, h⟩ := h.exists
  obtain ⟨S2, h⟩ := h.exists
  obtain ⟨r1, h⟩ := h.exists
  obtain ⟨s3, h⟩ := h.exists
  exact ⟨s1, A, r, S2, r1, s3, h⟩

end MonopoleEquations.LogEndCoordinateBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.LogEndCoordinateBounds MonopoleEquations.SurfaceDegenerationHypotheses

theorem basePotentialStrictlySubharmonic [Fact FaceSymmetryProperties] [Fact DepthFunctionProperties] [Fact PotentialsSmooth] [Fact CornerErrorTermExpansion] : BasePotentialStrictlySubharmonic := by
  have hSI : FaceSymmetryProperties := Fact.out
  have hDB : DepthFunctionProperties := Fact.out
  have hPS : PotentialsSmooth := Fact.out
  have hCR : CornerErrorTermExpansion := Fact.out
  have huP : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear pantsLogDensity w ∧ 0 < traceSecondDeriv pantsLogDensity w := fun w h0 h1 =>
    ⟨(hSI.planePotential_invariant_strictSubharmonic w h0 h1).1, by rw [← sumSecondPartials_eq_traceSecondDeriv]; exact (hSI.planePotential_invariant_strictSubharmonic w h0 h1).2.2.2.2⟩
  unfold BasePotentialStrictlySubharmonic
  unfold DepthFunctionProperties at hDB
  unfold PotentialsSmooth at hPS
  rw [eventually_constantChoiceFilter_iff] at hDB hPS ⊢
  filter_upwards [hDB, hPS, hCR] with k hk1 hk2 hk3
  obtain ⟨s1', A', r', S2', r1', s3', hD'⟩ := exists_of_nested_eventually hk1
  have hsm : ∀ a, 1 ≤ a → ∀ D j (w : ℂ), w ≠ 0 → w ≠ 1 → IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w :=
    fun a ha D j w h0 h1 => ((hD'.2.2.2.2.2.2.2.2.2 D).1 a ha w h0 h1).2 j
  have hone : ∀ D (w : ℂ) j j', j ≠ j' → depthThreshold k ≤ endDepth D j w → endDepth D j' w ≤ 2 :=
    fun D w j j' h => (hD'.2.2.2.2.2.2.2.2.2 D).2.2.2.2.1 w j j' h
  have hρ : ∀ D j, ∃ (ρ : ℂ → ℝ) (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ < r → IsSmoothNear ρ s ∧
      |ρ s| ≤ C * ‖s‖ ∧ ‖fderiv ℝ ρ s‖ ≤ C ∧ |traceSecondDeriv ρ s| ≤ C ∧ (s ≠ 0 → pantsEndLogDensity D j (cornerCoordinates D j (1, s)).2 = ρ s) := by
    intro D j
    obtain ⟨Rc, κ, hR, h0, hev⟩ := hk3 D j
    exact exists_pantsEndLogDensity_eq_smooth_bounded hR h0 (hev.mono fun z hz h1 h2 => (hz h1 h2).2.1)
  choose ρF rF CF hrF hCF hρF using hρ
  filter_upwards [hk1, hk2, eventually_ge_atTop 4] with s1 h1 h2 hs1
  have hB := fun D j => exists_traceSecondDeriv_bounds_of_endDepth_mem_Icc s1 hs1 hsm huP D j
  choose cF Cupper hcbF hCbF hBF using hB
  filter_upwards [h1, h2, eventually_ge_atTop 0, eventually_all.2 fun D => eventually_all.2 fun j =>
    eventually_gt_atTop (2 * Cupper D j / cF D j)] with A h1 h2 hA0 hAB
  filter_upwards [h1, h2] with r h1 h2
  filter_upwards [h1, h2] with S2 h1 h2
  filter_upwards [h1, h2] with r1 h1 h2
  filter_upwards [h1, h2, eventually_all.2 fun D => eventually_all.2 fun j =>
    eventually_exp_neg_half_lt_and_mul_sq_lt_two (rF D j) (CF D j * (1 + 10 * smoothStepBoundConst)) A (hrF D j)
      (mul_nonneg (hCF D j) (by linarith [abs_derivs_smoothStep_le_smoothStepBoundConst.1])) hA0] with s3 hDB1 hPS1 hs3c
  obtain ⟨_, hs0, hA1, _, _, hS2, _, _, hs3, -⟩ := hDB1
  try dsimp only at hs0 hA1 hS2 hs3
  intro D w hw0 hw1
  rw [sumSecondPartials_eq_traceSecondDeriv]
  refine traceSecondDeriv_basePotential_pos ⟨k, s1, A, r, S2, r1, s3⟩ hs1 ?_ hA1 (by try dsimp only; linarith) hsm hone ?_ huP ?_ ?_ D w hw0 hw1
  · try dsimp only
    rcases le_or_gt 0 (depthThreshold k) with h | h <;> linarith
  · intro D w hw0 hw1
    have h := hPS1.2.2.1 0 D w le_rfl hw0 hw1 (fun j => by simp)
    exact isSmoothNear_comp (g := fun z : ℝ × ℂ => ConstantChoice.basePotential ⟨k, s1, A, r, S2, r1, s3⟩ z.1 D z.2)
      (f := fun w' : ℂ => ((0 : ℝ), w')) h (isSmoothNear_of_contDiff (by fun_prop) w)
  · intro D j w hw0 hw1 hlo hhi
    obtain ⟨h1, h2⟩ := hBF D j w hw0 hw1 hlo hhi
    have h3 := (div_lt_iff₀ (hcbF D j)).1 (hAB D j)
    try dsimp only
    nlinarith [abs_nonneg (traceSecondDeriv (fun w => smoothRamp s1 (endDepth D j w)) w)]
  · intro D j
    exact ⟨ρF D j, rF D j, CF D j, hrF D j, hCF D j, hρF D j, (hs3c D j).1, (hs3c D j).2⟩

instance instFactBasePotentialStrictlySubharmonic [Fact FaceSymmetryProperties] [Fact DepthFunctionProperties]
    [Fact PotentialsSmooth] [Fact CornerErrorTermExpansion] : Fact BasePotentialStrictlySubharmonic := ⟨basePotentialStrictlySubharmonic⟩

end MonopoleEquations.BubbleGluing
