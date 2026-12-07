import MonopoleEquations.BubblingCompactness.AnnulusEnergyIntegralBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem le_mul_add_add_mul_of_le {X E₁ E₂ b' CE CR CP CD κ ε B : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hb' : 0 < b')
    (hb'1 : b' ≤ 1) (hCE : 0 ≤ CE) (hCR : 0 ≤ CR) (hCP : 0 ≤ CP) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hX : X ≤ CE * (32 ^ 4 * CR * (κ ^ 6 * b' ^ 6 + E₁) + 16 * CR * (64 * κ ^ 6 * b' ^ 6 + E₂) +
        κ ^ 2 * b' ^ 4) +
      CP * (κ ^ 2 * (2 * b') ^ 2 +
        κ * (κ * ((4 * b') ^ 4 * volumeUnitBall + b' * ε + (4 * b') ^ 4 * volumeUnitBall / b' ^ 3))) +
      3 * CD ^ 2 * volumeUnitBall * (4 * (256 * CR * (κ ^ 6 * b' ^ 6 + E₁)) +
        2 * (256 * CR * (κ ^ 6 * b' ^ 6 + E₂)) + 2 * B ^ 2 * b' ^ 2)) :
    X ≤ (CE * 32 ^ 4 * CR * (1 + 2 * κ ^ 6) + CE * κ ^ 2 + CP * κ ^ 2 * (4 + 512 * volumeUnitBall + ε) +
        3 * CD ^ 2 * volumeUnitBall * (1024 * CR * (1 + 2 * κ ^ 6) + 2 * B ^ 2)) * (E₁ + E₂) +
      (CE * 32 ^ 4 * CR * (1 + 2 * κ ^ 6) + CE * κ ^ 2 + CP * κ ^ 2 * (4 + 512 * volumeUnitBall + ε) +
        3 * CD ^ 2 * volumeUnitBall * (1024 * CR * (1 + 2 * κ ^ 6) + 2 * B ^ 2)) * b' := by
  have hV := volumeUnitBall_pos
  have p6 : b' ^ 6 ≤ b' := by
    calc b' ^ 6 ≤ b' ^ 1 := pow_le_pow_of_le_one hb'.le hb'1 (by norm_num)
      _ = b' := pow_one b'
  have p4 : b' ^ 4 ≤ b' := by
    calc b' ^ 4 ≤ b' ^ 1 := pow_le_pow_of_le_one hb'.le hb'1 (by norm_num)
      _ = b' := pow_one b'
  have p2 : b' ^ 2 ≤ b' := by
    calc b' ^ 2 ≤ b' ^ 1 := pow_le_pow_of_le_one hb'.le hb'1 (by norm_num)
      _ = b' := pow_one b'
  have k6 : 0 ≤ κ ^ 6 := by positivity
  have k2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hb3 : (4 * b') ^ 4 * volumeUnitBall / b' ^ 3 = 256 * volumeUnitBall * b' := by field_simp; ring
  have f1 : CR * κ ^ 6 * b' ^ 6 ≤ CR * κ ^ 6 * b' := mul_le_mul_of_nonneg_left p6 (by positivity)
  have f2 : κ ^ 2 * b' ^ 4 ≤ κ ^ 2 * b' := mul_le_mul_of_nonneg_left p4 k2
  have hF : 32 ^ 4 * CR * (κ ^ 6 * b' ^ 6 + E₁) + 16 * CR * (64 * κ ^ 6 * b' ^ 6 + E₂) +
      κ ^ 2 * b' ^ 4 ≤ 32 ^ 4 * CR * (1 + 2 * κ ^ 6) * (E₁ + E₂) + (32 ^ 4 * CR * (1 + 2 * κ ^ 6) + κ ^ 2) * b' := by
    have g1 : 0 ≤ CR * κ ^ 6 * (E₁ + E₂) := by positivity
    have g2 : 0 ≤ CR * E₂ := by positivity
    have g3 : 0 ≤ CR * b' := by positivity
    have hCRκ : 0 ≤ CR * κ ^ 6 * b' := by positivity
    linarith
  have hP : κ ^ 2 * (2 * b') ^ 2 + κ * (κ * ((4 * b') ^ 4 * volumeUnitBall + b' * ε + (4 * b') ^ 4 * volumeUnitBall / b' ^ 3))
      ≤ κ ^ 2 * (4 + 512 * volumeUnitBall + ε) * b' := by
    rw [hb3]
    have q1 : κ ^ 2 * b' ^ 2 ≤ κ ^ 2 * b' := mul_le_mul_of_nonneg_left p2 k2
    have q2 : κ ^ 2 * volumeUnitBall * b' ^ 4 ≤ κ ^ 2 * volumeUnitBall * b' := mul_le_mul_of_nonneg_left p4 (by positivity)
    linarith
  have hXb : 4 * (256 * CR * (κ ^ 6 * b' ^ 6 + E₁)) + 2 * (256 * CR * (κ ^ 6 * b' ^ 6 + E₂)) +
      2 * B ^ 2 * b' ^ 2 ≤ 1024 * CR * (1 + 2 * κ ^ 6) * (E₁ + E₂) +
        (1024 * CR * (1 + 2 * κ ^ 6) + 2 * B ^ 2) * b' := by
    have g1 : 0 ≤ CR * κ ^ 6 * (E₁ + E₂) := by positivity
    have g2 : 0 ≤ CR * E₂ := by positivity
    have g3 : 0 ≤ CR * b' := by positivity
    have hCRκ : 0 ≤ CR * κ ^ 6 * b' := by positivity
    have q3 : B ^ 2 * b' ^ 2 ≤ B ^ 2 * b' := mul_le_mul_of_nonneg_left p2 (sq_nonneg B)
    linarith
  have m1 := mul_le_mul_of_nonneg_left hF hCE
  have m2 := mul_le_mul_of_nonneg_left hP hCP
  have m3 := mul_le_mul_of_nonneg_left hXb (show 0 ≤ 3 * CD ^ 2 * volumeUnitBall by positivity)
  have e12 : 0 ≤ E₁ + E₂ := by linarith
  have r1 : 0 ≤ CE * κ ^ 2 * (E₁ + E₂) := by positivity
  have r2 : 0 ≤ CP * κ ^ 2 * (4 + 512 * volumeUnitBall + ε) * (E₁ + E₂) := by positivity
  have r3 : 0 ≤ 3 * CD ^ 2 * volumeUnitBall * (2 * B ^ 2) * (E₁ + E₂) := by positivity
  have r4 : 0 ≤ CE * 32 ^ 4 * CR * (1 + 2 * κ ^ 6) * b' := by positivity
  have r5 : 0 ≤ 3 * CD ^ 2 * volumeUnitBall * (1024 * CR * (1 + 2 * κ ^ 6)) * b' := by positivity
  linarith

end AnnulusIntegralEstimates
end MonopoleEquations
