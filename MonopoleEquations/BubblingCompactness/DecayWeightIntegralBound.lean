import MonopoleEquations.BubblingCompactness.PointwiseBallDecayBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem rpow_one_sub_three {r : ℝ} (hr : 0 < r) : r ^ ((1 : ℝ) - 3) = 1 / r ^ 2 := by
  rw [Real.rpow_sub hr, Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

theorem rpow_one_sub_four {r : ℝ} (hr : 0 < r) : r ^ ((1 : ℝ) - 4) = 1 / r ^ 3 := by
  rw [Real.rpow_sub hr, Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

theorem le_and_le_of_decay_bounds {dn ln j0 j1 X S r κ M H ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 ≤ κ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hX : 0 ≤ X) (hS : 0 ≤ S) (hj0n : 0 ≤ j0) (hj1n : 0 ≤ j1)
    (hj0 : j0 ≤ M / r ^ 4) (hj1 : j1 ≤ H / r ^ 6) (hκM : κ * √M ≤ ε) (hκr : κ * r ≤ ε)
    (hd : dn ≤ κ * (1 + √j0)) (hl : ln ≤ κ * (1 + √j0 + √j0 * X + √j1 + √S)) :
    dn ≤ ε * X / r + κ * (1 + √M + √H) * r ^ ((1 : ℝ) - 3) ∧
    ln ≤ ε * X / r ^ 2 + ε * √S / r + κ * (1 + √M + √H) * r ^ ((1 : ℝ) - 4) := by
  rw [rpow_one_sub_three hr, rpow_one_sub_four hr]
  have s0 : √j0 ≤ √M / r ^ 2 := sqrt_le_sqrt_div_sq_of_le_div_pow_four hM hr hj0
  have s1 : √j1 ≤ √H / r ^ 3 := sqrt_le_sqrt_div_pow_three_of_le_div_pow_six hH hr hj1
  have hε : 0 ≤ ε := le_trans (by positivity) hκr
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have r3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
  have r23 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  have hsM := Real.sqrt_nonneg M
  have hsH := Real.sqrt_nonneg H
  have hsS := Real.sqrt_nonneg S
  have i2 : 1 ≤ 1 / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have i3 : 1 ≤ 1 / r ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
  have i23 : 1 / r ^ 2 ≤ 1 / r ^ 3 := one_div_le_one_div_of_le (by positivity) r23
  have hdiv : √M / r ^ 2 = √M * (1 / r ^ 2) := by ring
  have hdiv_le : √M / r ^ 2 ≤ √M * (1 / r ^ 3) := by rw [hdiv]; exact mul_le_mul_of_nonneg_left i23 hsM
  have hH3 : √H / r ^ 3 = √H * (1 / r ^ 3) := by ring
  have hX1 : 0 ≤ ε * X / r := by positivity
  constructor
  · have : κ * (1 + √j0) ≤ κ * (1 + √M + √H) * (1 / r ^ 2) := by
      have : 1 + √j0 ≤ (1 + √M + √H) * (1 / r ^ 2) := by
        have : (1 + √M + √H) * (1 / r ^ 2) = 1 / r ^ 2 + √M / r ^ 2 + √H * (1 / r ^ 2) := by ring
        rw [this]; nlinarith [mul_nonneg hsH (show (0:ℝ) ≤ 1 / r ^ 2 by positivity)]
      calc κ * (1 + √j0) ≤ κ * ((1 + √M + √H) * (1 / r ^ 2)) := mul_le_mul_of_nonneg_left this hκ
        _ = _ := by ring
    linarith
  · have t1 : κ * √j0 * X ≤ ε * X / r ^ 2 := by
      have : κ * √j0 ≤ ε / r ^ 2 := by
        calc κ * √j0 ≤ κ * (√M / r ^ 2) := mul_le_mul_of_nonneg_left s0 hκ
          _ = κ * √M / r ^ 2 := by ring
          _ ≤ ε / r ^ 2 := by gcongr
      calc κ * √j0 * X ≤ ε / r ^ 2 * X := mul_le_mul_of_nonneg_right this hX
        _ = _ := by ring
    have t2 : κ * √S ≤ ε * √S / r := by
      rw [le_div_iff₀ hr]
      calc κ * √S * r = κ * r * √S := by ring
        _ ≤ ε * √S := mul_le_mul_of_nonneg_right hκr hsS
    have t3 : κ * (1 + √j0 + √j1) ≤ κ * (1 + √M + √H) * (1 / r ^ 3) := by
      have : 1 + √j0 + √j1 ≤ (1 + √M + √H) * (1 / r ^ 3) := by
        have : (1 + √M + √H) * (1 / r ^ 3) = 1 / r ^ 3 + √M * (1 / r ^ 3) + √H / r ^ 3 := by ring
        rw [this]; linarith
      calc κ * (1 + √j0 + √j1) ≤ κ * ((1 + √M + √H) * (1 / r ^ 3)) :=
            mul_le_mul_of_nonneg_left this hκ
        _ = _ := by ring
    have : κ * (1 + √j0 + √j0 * X + √j1 + √S) =
        κ * (1 + √j0 + √j1) + κ * √j0 * X + κ * √S := by ring
    linarith

theorem integral_weight_le_of_subset_ball {j0 : RealFourSpace → ℝ} {S : Set RealFourSpace} {z : RealFourSpace} {b' κ ε : ℝ} (hb' : 0 < b') (hκ : 0 ≤ κ)
    (hS : MeasurableSet S) (hSb : S ⊆ ball z (4 * b')) (hint : IntegrableOn j0 S)
    (hE : (∫ y in S, j0 y) ≤ ε) :
    IntegrableOn (fun y => κ * (1 + b' * j0 y + 1 / b' ^ 3)) S ∧
    (∫ y in S, κ * (1 + b' * j0 y + 1 / b' ^ 3)) ≤
      κ * ((4 * b') ^ 4 * volumeUnitBall + b' * ε + (4 * b') ^ 4 * volumeUnitBall / b' ^ 3) := by
  have hfin : volume S < ⊤ := (measure_mono hSb).trans_lt measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin.ne
  have i1 : IntegrableOn (fun y => b' * j0 y) S := hint.const_mul b'
  have ic : ∀ c : ℝ, IntegrableOn (fun _ : RealFourSpace => c) S := fun c => integrable_const c
  have i2 : IntegrableOn (fun y => 1 + b' * j0 y) S := (ic 1).add i1
  have i3 : IntegrableOn (fun y => 1 + b' * j0 y + 1 / b' ^ 3) S := i2.add (ic _)
  refine ⟨i3.const_mul κ, ?_⟩
  have hv : volume.real S ≤ (4 * b') ^ 4 * volumeUnitBall := by
    rw [← volume_real_ball z (by positivity)]
    exact measureReal_mono hSb measure_ball_lt_top.ne
  have hv0 : 0 ≤ volume.real S := measureReal_nonneg
  rw [integral_const_mul]
  rw [integral_add (f := fun y => 1 + b' * j0 y) (g := fun _ => 1 / b' ^ 3) i2 (ic _),
    integral_add (f := fun _ => (1 : ℝ)) (g := fun y => b' * j0 y) (ic 1) i1, integral_const_mul,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hκ
  have h1 : volume.real S * 1 ≤ (4 * b') ^ 4 * volumeUnitBall := by linarith
  have h2 : b' * (∫ y in S, j0 y) ≤ b' * ε := mul_le_mul_of_nonneg_left hE hb'.le
  have h3 : volume.real S * (1 / b' ^ 3) ≤ (4 * b') ^ 4 * volumeUnitBall / b' ^ 3 := by
    rw [mul_one_div]; gcongr
  linarith

end AnnulusIntegralEstimates
end MonopoleEquations
