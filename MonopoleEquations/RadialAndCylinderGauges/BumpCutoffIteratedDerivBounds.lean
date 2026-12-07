import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.RadialAndCylinderGauges.PlanarIteratedDerivIntegralBounds
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal NNReal Topology
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem exists_norm_iteratedFDeriv_bump_le (φ : ContDiffBump (0 : ℂ)) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y : ℂ, ‖iteratedFDeriv ℝ i φ y‖ ≤ C := by
  set G : ℂ → ℝ := fun y => ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i φ y‖
  have hG : Continuous G := continuous_finsetSum _ fun i _ =>
    (φ.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).norm
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) φ.rOut) (fun y hy => ?_)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [norm_eq_zero]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hy (φ.tsupport_eq ▸ tsupport_iteratedFDeriv_subset i h)
  obtain ⟨C, hC⟩ := hG.bounded_above_of_compact_support hGs
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun i hi y => ?_⟩
  refine le_trans ?_ ((Real.le_norm_self _).trans (hC y))
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i φ y‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

theorem bump_smul_eq_zero_of_not_mem_closedBall (φ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (F : ℂ → A) (y : ℂ)
    (hy : y ∉ closedBall z₀ φ.rOut) : φ (y - z₀) • F y = 0 := by
  have : φ (y - z₀) = 0 := by
    rw [← Function.notMem_support, φ.support_eq, mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact not_lt.2 hy.le
  rw [this, zero_smul]

theorem tsupport_bump_smul_subset (φ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (F : ℂ → A) :
    tsupport (fun y => φ (y - z₀) • F y) ⊆ closedBall z₀ φ.rOut :=
  closure_minimal (fun y hy => by_contra fun h => hy (bump_smul_eq_zero_of_not_mem_closedBall φ z₀ F y h)) isClosed_closedBall

theorem hasCompactSupport_bump_smul (φ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (F : ℂ → A) :
    HasCompactSupport (fun y => φ (y - z₀) • F y) :=
  HasCompactSupport.intro (isCompact_closedBall z₀ φ.rOut) (fun y hy => bump_smul_eq_zero_of_not_mem_closedBall φ z₀ F y hy)

theorem contDiff_bump_smul (φ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (ρ : ℝ) (hR : φ.rOut < ρ) (F : ℂ → A)
    (hF : ContDiffOn ℝ ∞ F (ball z₀ ρ)) : ContDiff ℝ ∞ (fun y => φ (y - z₀) • F y) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ ball z₀ ρ
  · exact ((φ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt).smul
      (hF.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hx' : x ∉ closedBall z₀ φ.rOut := fun h => hx (closedBall_subset_ball hR h)
    have : (fun y => φ (y - z₀) • F y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      exact bump_smul_eq_zero_of_not_mem_closedBall φ z₀ F y hy
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem norm_iteratedFDeriv_bump_smul_le (φ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (ρ : ℝ) (F : ℂ → A)
    (hF : ContDiffOn ℝ ∞ F (ball z₀ ρ)) (n : ℕ) (C : ℝ)
    (hC : ∀ i ≤ n, ∀ y : ℂ, ‖iteratedFDeriv ℝ i φ y‖ ≤ C) (y : ℂ) (hy : y ∈ ball z₀ ρ) :
    ‖iteratedFDeriv ℝ n (fun y => φ (y - z₀) • F y) y‖ ≤
      C * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (n - i) F y‖ := by
  have hχ : ContDiff ℝ ∞ (fun y : ℂ => φ (y - z₀)) := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [← iteratedFDerivWithin_of_isOpen n isOpen_ball hy]
  refine (norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hF isOpen_ball.uniqueDiffOn hy
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy, iteratedFDerivWithin_of_isOpen _ isOpen_ball hy,
    iteratedFDeriv_comp_sub (f := fun y : ℂ => φ y)]
  have h1 := hC i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (y - z₀)
  have h2 := norm_nonneg (iteratedFDeriv ℝ (n - i) F y)
  have h3 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ (y - z₀)‖ * ‖iteratedFDeriv ℝ (n - i) F y‖
      = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (n - i) F y‖ * ‖iteratedFDeriv ℝ i φ (y - z₀)‖ := by ring
    _ ≤ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (n - i) F y‖ * C := by gcongr
    _ = _ := by ring

end

open MonopoleEquations.PlanarFieldEquations in
theorem sq_iteratedFDerivNorm_le_sum_integral_ball : ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (z₀ : ℂ) (f : ℂ → E) (j : ℕ), ContDiffOn ℝ ∞ f (ball z₀ (1 / 4)) →
    (∀ i ≤ j + 2, IntegrableOn (iteratedFDerivNorm i f · ^ 2) (ball z₀ (1 / 4))) →
    iteratedFDerivNorm j f z₀ ^ 2 ≤ C * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2 := by
  set φ : ContDiffBump (0 : ℂ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_iteratedFDeriv_bump_le φ 2
  refine ⟨‖(finTwoArrowEquivComplex : (Fin 2 → ℝ) →L[ℝ] ℂ)‖ ^ 4 * (volume (ball (0 : ℂ) (1 / 4))).toReal * (6 * Cφ ^ 2),
    by positivity, ?_⟩
  intro E _ _ _ z₀ f j hf hint
  set B := ball z₀ (1 / 4)
  set F := iteratedFDeriv ℝ j f
  have hFc : ContDiffOn ℝ ∞ F B := fun x hx =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).iteratedFDeriv_right (m := ∞) (i := j)
      (by rw [← WithTop.coe_natCast, ← WithTop.coe_add]; exact WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  set h : ℂ → _ := fun y => φ (y - z₀) • F y
  have hh : ContDiff ℝ ∞ h := contDiff_bump_smul φ z₀ (1 / 4) (by show (1 / 8 : ℝ) < 1 / 4; norm_num) F hFc
  have hhs : HasCompactSupport h := hasCompactSupport_bump_smul φ z₀ F
  have hz : h z₀ = F z₀ := by
    show φ (z₀ - z₀) • F z₀ = F z₀
    rw [sub_self, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_smul]
  have key := enorm_le_lintegral_iteratedFDeriv_two_complex h hh hhs z₀
  rw [hz] at key
  have hc2 : Continuous (iteratedFDeriv ℝ 2 h) := hh.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
  have hsupp : ∫⁻ y, ‖iteratedFDeriv ℝ 2 h y‖ₑ = ∫⁻ y in B, ‖iteratedFDeriv ℝ 2 h y‖ₑ := by
    rw [← lintegral_indicator measurableSet_ball]
    congr 1; funext y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport
        (fun h' => hy (closedBall_subset_ball (show φ.rOut < 1 / 4 by show (1 / 8 : ℝ) < 1 / 4; norm_num)
          (tsupport_bump_smul_subset φ z₀ F (tsupport_iteratedFDeriv_subset 2 h')))), enorm_zero]
  rw [hsupp] at key
  set G : ℂ → ℝ := fun y => ∑ i ∈ Finset.range 3, iteratedFDerivNorm (j + i) f y ^ 2
  have hG0 : ∀ y, 0 ≤ 6 * Cφ ^ 2 * G y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpt : ∀ y ∈ B, ‖iteratedFDeriv ℝ 2 h y‖ ^ 2 ≤ 6 * Cφ ^ 2 * G y := by
    intro y hy
    have H := norm_iteratedFDeriv_bump_smul_le φ z₀ (1 / 4) F hFc 2 Cφ hCφ y hy
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, F] at H
    rw [norm_iteratedFDeriv_iteratedFDeriv f y, norm_iteratedFDeriv_iteratedFDeriv f y, norm_iteratedFDeriv_iteratedFDeriv f y] at H
    norm_num at H
    simp only [G, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedFDerivNorm]
    have a0 := norm_nonneg (iteratedFDeriv ℝ 2 h y)
    rw [show 2 - 0 + j = j + 2 by omega, show 2 - 1 + j = j + 1 by omega,
      show 2 - 2 + j = j + 0 by omega] at H
    have H' : ‖iteratedFDeriv ℝ 2 h y‖ ≤ Cφ * (‖iteratedFDeriv ℝ (j + 2) f y‖ +
        2 * ‖iteratedFDeriv ℝ (j + 1) f y‖ + ‖iteratedFDeriv ℝ (j + 0) f y‖) := H
    have b0 := norm_nonneg (iteratedFDeriv ℝ (j + 0) f y)
    have b1 := norm_nonneg (iteratedFDeriv ℝ (j + 1) f y)
    have b2 := norm_nonneg (iteratedFDeriv ℝ (j + 2) f y)
    set a := ‖iteratedFDeriv ℝ (j + 0) f y‖
    set b := ‖iteratedFDeriv ℝ (j + 1) f y‖
    set c := ‖iteratedFDeriv ℝ (j + 2) f y‖
    have hs : (c + 2 * b + a) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (b - 2 * a), sq_nonneg (c - a), sq_nonneg (2 * c - b)]
    calc ‖iteratedFDeriv ℝ 2 h y‖ ^ 2 ≤ (Cφ * (c + 2 * b + a)) ^ 2 := pow_le_pow_left₀ a0 H' 2
      _ = Cφ ^ 2 * (c + 2 * b + a) ^ 2 := by ring
      _ ≤ Cφ ^ 2 * (6 * (a ^ 2 + b ^ 2 + c ^ 2)) := by gcongr
      _ = _ := by ring
  have hGi : IntegrableOn G B := integrable_finsetSum _ (fun i hi => hint (j + i)
    (by have := Finset.mem_range.1 hi; omega))
  have hmono : ∫⁻ y in B, ‖iteratedFDeriv ℝ 2 h y‖ₑ ^ 2 ≤
      ∫⁻ y in B, ENNReal.ofReal (6 * Cφ ^ 2 * G y) := by
    refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hpt y hy)
  have hlint : ∫⁻ y in B, ENNReal.ofReal (6 * Cφ ^ 2 * G y) =
      ENNReal.ofReal (∫ y in B, 6 * Cφ ^ 2 * G y) :=
    (ofReal_integral_eq_lintegral_ofReal (hGi.const_mul _) (Filter.Eventually.of_forall hG0)).symm
  set S := ∑ i ∈ Finset.range 3, ∫ z in B, iteratedFDerivNorm (j + i) f z ^ 2
  have hint2 : ∫ y in B, 6 * Cφ ^ 2 * G y = 6 * Cφ ^ 2 * S := by
    rw [integral_const_mul, integral_finsetSum]
    intro i hi; exact hint (j + i) (by have := Finset.mem_range.1 hi; omega)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  set v := (volume (ball (0 : ℂ) (1 / 4))).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hvol : volume B = ENNReal.ofReal v := by
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne, Measure.addHaar_ball_center]
  have hC2 := sq_setLIntegral_le_measure_mul volume B (fun y => ‖iteratedFDeriv ℝ 2 h y‖ₑ)
    hc2.enorm.measurable.aemeasurable
  set t := ‖(finTwoArrowEquivComplex : (Fin 2 → ℝ) →L[ℝ] ℂ)‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  clear_value t v S
  have hfin : ENNReal.ofReal (‖F z₀‖ ^ 2) ≤ ENNReal.ofReal (t ^ 2 * (v * (6 * Cφ ^ 2 * S))) := by
    calc ENNReal.ofReal (‖F z₀‖ ^ 2) = ‖F z₀‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ (ENNReal.ofReal t * ∫⁻ y in B, ‖iteratedFDeriv ℝ 2 h y‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le key 2
      _ = ENNReal.ofReal t ^ 2 * (∫⁻ y in B, ‖iteratedFDeriv ℝ 2 h y‖ₑ) ^ 2 := mul_pow _ _ _
      _ ≤ ENNReal.ofReal t ^ 2 * (volume B * ENNReal.ofReal (6 * Cφ ^ 2 * S)) := by
          gcongr
          refine hC2.trans ?_
          gcongr
          rw [← hint2, ← hlint]; exact hmono
      _ = _ := by
          rw [hvol, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ t ^ 2), ENNReal.ofReal_mul hv, ENNReal.ofReal_pow ht0]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  rw [ht] at this
  calc iteratedFDerivNorm j f z₀ ^ 2 = ‖F z₀‖ ^ 2 := rfl
    _ ≤ _ := this
    _ = _ := by ring

end MonopoleEquations.PlanarIteratedPartialDerivSum
