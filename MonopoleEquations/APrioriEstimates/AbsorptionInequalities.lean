import MonopoleEquations.APrioriEstimates.WeightedResidualIntegrals
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

theorem le_mul_add_of_absorption_chain {D0 D1 Rr Ag S0 I2 K2 Q KA KL E F ε v Kε C Cm : ℝ} (hD01 : D0 ≤ D1)
    (hD1 : D1 ≤ K2 * (v + ε + Rr)) (hR : Rr ≤ 2 * ε + Kε * ε ^ 2 * C + Q * Ag)
    (hA : Ag ≤ KA * E * S0 + KA * F * ε ^ 2) (hS : S0 ≤ KL * I2) (hI : I2 ≤ D0) (hI0 : 0 ≤ I2)
    (hK2 : 0 ≤ K2) (hQ : 0 ≤ Q) (hKA : 0 ≤ KA) (hKL : 0 ≤ KL) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : 0 ≤ v) (hKε : 0 ≤ Kε) (hC : C ≤ Cm) (hCm : 0 ≤ Cm)
    (hsmall : K2 * (Q * KA * KL * E) ≤ 1 / 2) :
    D0 ≤ 2 * K2 * (4 + Kε * Cm + Q * KA * F) * (v + ε) := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hD0 : 0 ≤ D0 := hI0.trans hI
  have h1 : Q * Ag ≤ Q * KA * KL * E * D0 + Q * KA * F * ε := by
    have a1 : Q * Ag ≤ Q * (KA * E * S0 + KA * F * ε ^ 2) := mul_le_mul_of_nonneg_left hA hQ
    have a2 : KA * E * S0 ≤ KA * E * (KL * D0) :=
      mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hI hKL)) (by positivity)
    have a3 : KA * F * ε ^ 2 ≤ KA * F * ε := mul_le_mul_of_nonneg_left hε2 (by positivity)
    have a4 : Q * (KA * E * S0 + KA * F * ε ^ 2) ≤ Q * (KA * E * (KL * D0) + KA * F * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ
    linarith [show Q * (KA * E * (KL * D0) + KA * F * ε) = Q * KA * KL * E * D0 + Q * KA * F * ε by ring]
  have h2 : Kε * ε ^ 2 * C ≤ Kε * Cm * ε := by
    have b1 : ε ^ 2 * C ≤ ε ^ 2 * Cm := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    have b2 : ε ^ 2 * Cm ≤ ε * Cm := mul_le_mul_of_nonneg_right hε2 hCm
    have b3 : Kε * (ε ^ 2 * C) ≤ Kε * (ε * Cm) := mul_le_mul_of_nonneg_left (b1.trans b2) hKε
    linarith [show Kε * (ε ^ 2 * C) = Kε * ε ^ 2 * C by ring, show Kε * (ε * Cm) = Kε * Cm * ε by ring]
  set M := 3 + Kε * Cm + Q * KA * F with hM
  have h3 : v + ε + Rr ≤ (v + M * ε) + Q * KA * KL * E * D0 := by rw [hM]; nlinarith
  have h4 : D0 ≤ K2 * (v + M * ε) + K2 * (Q * KA * KL * E) * D0 := by
    have := mul_le_mul_of_nonneg_left h3 hK2
    nlinarith
  have h5 : K2 * (Q * KA * KL * E) * D0 ≤ D0 / 2 := by nlinarith
  have h6 : D0 ≤ 2 * K2 * (v + M * ε) := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h7 : v + M * ε ≤ (M + 1) * (v + ε) := by nlinarith
  have h8 : 2 * K2 * (v + M * ε) ≤ 2 * K2 * ((M + 1) * (v + ε)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : 2 * K2 * ((M + 1) * (v + ε)) = 2 * K2 * (4 + Kε * Cm + Q * KA * F) * (v + ε) := by
    rw [hM]; ring
  linarith

theorem le_mul_add_of_bound_chain {T Ag S0 I2 D0 KA KL E F ε v Kd : ℝ} (hT : T ≤ Ag)
    (hA : Ag ≤ KA * E * S0 + KA * F * ε ^ 2) (hE : E ≤ 1) (hE0 : 0 ≤ E) (hS0 : 0 ≤ S0)
    (hS : S0 ≤ KL * I2) (hI : I2 ≤ D0) (hD : D0 ≤ Kd * (v + ε)) (hKA : 0 ≤ KA) (hKL : 0 ≤ KL)
    (hF : 0 ≤ F) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : 0 ≤ v) :
    T ≤ (KA * KL * Kd + KA * F) * (v + ε) := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have a1 : E * S0 ≤ S0 := mul_le_of_le_one_left hS0 hE
  have a2 : S0 ≤ KL * (Kd * (v + ε)) := hS.trans (mul_le_mul_of_nonneg_left (hI.trans hD) hKL)
  have a3 : KA * E * S0 ≤ KA * (KL * (Kd * (v + ε))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (a1.trans a2) hKA
  have a4 : KA * F * ε ^ 2 ≤ KA * F * (v + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end LocalIntegralEstimate
end MonopoleEquations
