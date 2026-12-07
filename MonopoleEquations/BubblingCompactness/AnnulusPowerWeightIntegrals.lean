import MonopoleEquations.BubblingCompactness.FieldStrengthContinuity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

theorem mul_integral_annulus_rpow_neg_nine_halves_le {z : RealFourSpace} {a' b' : ℝ} (ha : 0 < a') (hab : a' ≤ b') :
    (a' / 4) ^ (1 / 2 : ℝ) * ∫ y in annulus z a' b', ‖y - z‖ ^ (-9 / 2 : ℝ) ≤ 4 * volumeUnitBall := by
  rw [integral_annulus_norm_sub_rpow z ha hab (by norm_num)]
  have hb : 0 < b' := ha.trans_le hab
  have e : (-9 / 2 : ℝ) + 4 = -1 / 2 := by norm_num
  rw [e]
  have h1 : (a' / 4) ^ (1 / 2 : ℝ) * a' ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [Real.div_rpow ha.le (by norm_num), four_rpow_half, div_mul_eq_mul_div, ← Real.rpow_add ha]
    norm_num
  have h2 : 0 ≤ b' ^ (-1 / 2 : ℝ) := by positivity
  have hV := volumeUnitBall_pos
  have h3 : 0 ≤ (a' / 4) ^ (1 / 2 : ℝ) := by positivity
  have : (a' / 4) ^ (1 / 2 : ℝ) * (4 * volumeUnitBall * ((b' ^ (-1 / 2 : ℝ) - a' ^ (-1 / 2 : ℝ)) / (-1 / 2))) =
      8 * volumeUnitBall * ((a' / 4) ^ (1 / 2 : ℝ) * a' ^ (-1 / 2 : ℝ)) -
        8 * volumeUnitBall * ((a' / 4) ^ (1 / 2 : ℝ) * b' ^ (-1 / 2 : ℝ)) := by ring
  rw [this, h1]
  nlinarith [mul_nonneg h3 h2]

theorem mul_integral_annulus_rpow_neg_one_half_le {z : RealFourSpace} {a' b' : ℝ} (ha : 0 < a') (hab : a' ≤ b') :
    (4 * b') ^ (-7 / 2 : ℝ) * ∫ y in annulus z a' b', ‖y - z‖ ^ (-1 / 2 : ℝ) ≤ 2 * volumeUnitBall := by
  rw [integral_annulus_norm_sub_rpow z ha hab (by norm_num)]
  have hb : 0 < b' := ha.trans_le hab
  have e : (-1 / 2 : ℝ) + 4 = 7 / 2 := by norm_num
  rw [e]
  have h1 : (4 * b') ^ (-7 / 2 : ℝ) * b' ^ (7 / 2 : ℝ) ≤ 1 := by
    rw [Real.mul_rpow (by norm_num) hb.le, mul_assoc, ← Real.rpow_add hb]
    norm_num
  have h2 : 0 ≤ a' ^ (7 / 2 : ℝ) := by positivity
  have h3 : 0 ≤ (4 * b') ^ (-7 / 2 : ℝ) := by positivity
  have hV := volumeUnitBall_pos
  have : (4 * b') ^ (-7 / 2 : ℝ) * (4 * volumeUnitBall * ((b' ^ (7 / 2 : ℝ) - a' ^ (7 / 2 : ℝ)) / (7 / 2))) =
      8 / 7 * volumeUnitBall * ((4 * b') ^ (-7 / 2 : ℝ) * b' ^ (7 / 2 : ℝ)) -
        8 / 7 * volumeUnitBall * ((4 * b') ^ (-7 / 2 : ℝ) * a' ^ (7 / 2 : ℝ)) := by ring
  rw [this]
  nlinarith [mul_nonneg h3 h2]

theorem integral_annulus_norm_sub_rpow_neg_two_le {z : RealFourSpace} {a' b' : ℝ} (ha : 0 < a') (hab : a' ≤ b') :
    ∫ y in annulus z a' b', ‖y - z‖ ^ (-2 : ℝ) ≤ 2 * volumeUnitBall * b' ^ 2 := by
  rw [integral_annulus_norm_sub_rpow z ha hab (by norm_num)]
  have e : (-2 : ℝ) + 4 = 2 := by norm_num
  rw [e, Real.rpow_two, Real.rpow_two]
  have hV := volumeUnitBall_pos
  nlinarith [sq_nonneg a']

theorem setIntegral_annulus_le_of_rpow_bound {f : RealFourSpace → ℝ} {z : RealFourSpace} {a' b' D m₁ m₂ B : ℝ} (ha : 0 < a') (hab : a' ≤ b')
    (hf : IntegrableOn f (annulus z a' b'))
    (hpt : ∀ y ∈ annulus z a' b', f y ≤ 3 * D ^ 2 * (m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * ‖y - z‖ ^ (-9 / 2 : ℝ) +
      m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * ‖y - z‖ ^ (-1 / 2 : ℝ) + B ^ 2 * ‖y - z‖ ^ (-2 : ℝ))) :
    (∫ y in annulus z a' b', f y) ≤ 3 * D ^ 2 * volumeUnitBall * (4 * m₁ ^ 2 + 2 * m₂ ^ 2 + 2 * B ^ 2 * b' ^ 2) := by
  have i1 := integrableOn_annulus_norm_sub_rpow z (d := b') (p := (-9 / 2 : ℝ)) ha
  have i2 := integrableOn_annulus_norm_sub_rpow z (d := b') (p := (-1 / 2 : ℝ)) ha
  have i3 := integrableOn_annulus_norm_sub_rpow z (d := b') (p := (-2 : ℝ)) ha
  have hg : IntegrableOn (fun y => 3 * D ^ 2 * (m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * ‖y - z‖ ^ (-9 / 2 : ℝ) +
      m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * ‖y - z‖ ^ (-1 / 2 : ℝ) + B ^ 2 * ‖y - z‖ ^ (-2 : ℝ)))
      (annulus z a' b') :=
    (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)).const_mul _
  refine (setIntegral_mono_on hf hg (measurableSet_annulus z a' b') hpt).trans ?_
  rw [integral_const_mul]
  rw [integral_add (f := fun y => m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * ‖y - z‖ ^ (-9 / 2 : ℝ) +
      m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * ‖y - z‖ ^ (-1 / 2 : ℝ))
      (g := fun y => B ^ 2 * ‖y - z‖ ^ (-2 : ℝ)) ((i1.const_mul _).add (i2.const_mul _))
      (i3.const_mul _)]
  rw [integral_add (f := fun y => m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * ‖y - z‖ ^ (-9 / 2 : ℝ))
      (g := fun y => m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * ‖y - z‖ ^ (-1 / 2 : ℝ)) (i1.const_mul _)
      (i2.const_mul _)]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have b1 := mul_integral_annulus_rpow_neg_nine_halves_le (z := z) ha hab
  have b2 := mul_integral_annulus_rpow_neg_one_half_le (z := z) ha hab
  have b3 := integral_annulus_norm_sub_rpow_neg_two_le (z := z) ha hab
  have hD : 0 ≤ 3 * D ^ 2 := by positivity
  have : m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * (∫ y in annulus z a' b', ‖y - z‖ ^ (-9 / 2 : ℝ)) +
      m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * (∫ y in annulus z a' b', ‖y - z‖ ^ (-1 / 2 : ℝ)) +
      B ^ 2 * (∫ y in annulus z a' b', ‖y - z‖ ^ (-2 : ℝ)) ≤
      volumeUnitBall * (4 * m₁ ^ 2 + 2 * m₂ ^ 2 + 2 * B ^ 2 * b' ^ 2) := by
    have c1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg m₁)
    have c2 := mul_le_mul_of_nonneg_left b2 (sq_nonneg m₂)
    have c3 := mul_le_mul_of_nonneg_left b3 (sq_nonneg B)
    nlinarith
  calc 3 * D ^ 2 * (m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) * (∫ y in annulus z a' b', ‖y - z‖ ^ (-9 / 2 : ℝ)) +
      m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * (∫ y in annulus z a' b', ‖y - z‖ ^ (-1 / 2 : ℝ)) +
      B ^ 2 * (∫ y in annulus z a' b', ‖y - z‖ ^ (-2 : ℝ)))
      ≤ 3 * D ^ 2 * (volumeUnitBall * (4 * m₁ ^ 2 + 2 * m₂ ^ 2 + 2 * B ^ 2 * b' ^ 2)) :=
        mul_le_mul_of_nonneg_left this hD
    _ = _ := by ring

end AnnulusIntegralEstimates
end MonopoleEquations
