import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPairingAdjoint
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fieldDiagonal_fst (α β γ : ℝ) (u : FieldSpace) (i : Fin 4) :
    (fieldDiagonal α β γ u).fst i = (![α, β, α, β] i) • u.fst i := by
  fin_cases i <;> rfl

theorem fieldDiagonal_snd (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).snd = γ • u.snd := rfl

theorem fieldCouplingScale_fst (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) (i : Fin 4) : (fieldCouplingScale a u).fst i = InfinitesimalGaugeAlgebra.couplingScale a (u.fst i) := rfl

theorem fieldCouplingScale_snd (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) : (fieldCouplingScale a u).snd = u.snd := rfl

theorem fieldNormalization_fst (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) (i : Fin 4) :
    (D.fieldNormalization s z u).fst i = (![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.baseConnectionWeight s z, D.fiberConnectionWeight s z] i) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i) := by
  simp only [fieldNormalization, ContinuousLinearMap.coe_comp, Function.comp_apply, fieldDiagonal_fst, fieldCouplingScale_fst]

theorem fieldNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) : (D.fieldNormalization s z u).snd = D.spinorWeight s z • u.snd := rfl

theorem fieldPairingScale_fst (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) (i : Fin 4) :
    (D.fieldPairingScale s z u).fst i = (![D.weightedPairingRatio s z, D.pairingRatio s z, D.weightedPairingRatio s z, D.pairingRatio s z] i) • u.fst i := fieldDiagonal_fst _ _ _ _ _

theorem fieldPairingScale_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) : (D.fieldPairingScale s z u).snd = D.pairingRatio s z • u.snd := rfl

theorem gaugeNormalization_apply (D : CouplingPath) (s : ℝ) (z : ℂ) (g : GaugeAlgebra) : D.gaugeNormalization s z g = D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling g := rfl

theorem couplingWeightedInner_smul_smul (t : GaugeFactor 2 2 → ℝ) (a b : ℝ) (x y : GaugeAlgebra) :
    couplingWeightedInner t (a • x) (b • y) = a * b * couplingWeightedInner t x y := by
  simp only [couplingWeightedInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem couplingWeightedInner_couplingScale_couplingScale {t S : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * S f = 2 * t f) (ht : ∀ f, 0 < t f)
    (a b : GaugeAlgebra) : couplingWeightedInner t (InfinitesimalGaugeAlgebra.couplingScale S a) (InfinitesimalGaugeAlgebra.couplingScale S b) = 2 * ⟪a, b⟫ := by
  simp only [couplingWeightedInner, InfinitesimalGaugeAlgebra.couplingScale_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [div_eq_iff (ht _).ne']
  linear_combination (a α * b α) * hS α.factor

theorem inner_couplingScale_invSqrtTwiceCoupling {t S Si : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * S f = 2 * t f) (hSi : ∀ f, S f * Si f = 1)
    (ht : ∀ f, 0 < t f) (g γ : GaugeAlgebra) : ⟪g, InfinitesimalGaugeAlgebra.couplingScale Si γ⟫ = (1 / 2) * couplingWeightedInner t g (InfinitesimalGaugeAlgebra.couplingScale S γ) := by
  simp only [couplingWeightedInner, InfinitesimalGaugeAlgebra.couplingScale_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h3 := ht α.factor
  have hsi : Si α.factor = S α.factor / (2 * t α.factor) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-Si α.factor) * hS α.factor + S α.factor * hSi α.factor
  rw [hsi]
  field_simp

theorem eq_zero_of_couplingScale_eq_zero {S Si : GaugeFactor 2 2 → ℝ} (hSi : ∀ f, S f * Si f = 1) {b : GaugeAlgebra} (h : InfinitesimalGaugeAlgebra.couplingScale S b = 0) : b = 0 := by
  have : InfinitesimalGaugeAlgebra.couplingScale Si (InfinitesimalGaugeAlgebra.couplingScale S b) = b := by
    rw [InfinitesimalGaugeAlgebra.couplingScale_couplingScale, show Si * S = 1 from funext fun f => by simp [mul_comm, hSi f], InfinitesimalGaugeAlgebra.couplingScale_one]
  rw [← this, h, map_zero]

theorem inner_smul_div_sq_eq_couplingWeightedInner {t S : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * S f = 2 * t f) (ht : ∀ f, 0 < t f)
    (a b : GaugeAlgebra) (n w V l : ℝ) (hl : l ≠ 0) (h : n = w ^ 2 * V * l ^ 2 ∨ b = 0) :
    ⟪a, n • b⟫ / l ^ 2 = (1 / 2) * couplingWeightedInner t (w • InfinitesimalGaugeAlgebra.couplingScale S a) (w • InfinitesimalGaugeAlgebra.couplingScale S b) * V := by
  rw [couplingWeightedInner_smul_smul, couplingWeightedInner_couplingScale_couplingScale hS ht, inner_smul_right]
  rcases h with h | h
  · rw [h]; field_simp
  · subst h; simp

theorem inner_smul_div_sq_eq_inner_smul_smul_mul (a b : MatterSpace) (n w V l : ℝ) (hl : l ≠ 0) (h : n = w ^ 2 * V * l ^ 2 ∨ b = 0) :
    ⟪a, n • b⟫ / l ^ 2 = ⟪w • a, w • b⟫ * V := by
  rw [inner_smul_right, inner_smul_left, inner_smul_right]
  rcases h with h | h
  · rw [h]; simp only [conj_trivial]; field_simp
  · subst h; simp

section
variable (D : CouplingPath) (s : ℝ) (z : ℂ) (hE : Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1)) (hl : 0 < lengthScale z)
  (hl1 : 0 < doubledLengthScale z) (hρ : 0 < slowWeight z) (hW1 : 0 < coshWeight z)
include hE hl hl1 hρ hW1

theorem baseConnectionDualWeight_mul_weightedPairingRatio : D.baseConnectionDualWeight s z * D.weightedPairingRatio s z = connectionWeight z * (D.warpedMetricAt s).volumeDensity z * lengthScale z ^ 2 := by
  have ha : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have he : 0 < lengthScale z ^ (D.coneExponentAt s - 1) := Real.rpow_pos_of_pos hl _
  have hq : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hq2 : coshWeight z = √(coshWeight z) ^ 2 := (Real.sq_sqrt hW1.le).symm
  have hA : doubledLengthScale z ^ (-(1 / 10) : ℝ) = (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hl1.le _
  have hB : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hB' : doubledLengthScale z ^ (1 / 5 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hK : lengthScale z ^ D.coneExponentAt s = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z := by
    rw [← Real.rpow_add_one hl.ne']; ring_nf
  have hC : lengthScale z ^ (2 * D.coneExponentAt s) = (lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z) ^ 2 := by
    rw [← hK, sq, ← Real.rpow_add hl]; ring_nf
  have hV : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
    rw [two_mul, Real.exp_add]
  simp only [CouplingPath.baseConnectionDualWeight, CouplingPath.commonDualWeight, CouplingPath.weightedPairingRatio, CouplingPath.pairingRatio, connectionWeight, WarpedMetric.volumeDensity]
  rw [hA, hB, hC, hV, hE]
  set a := doubledLengthScale z ^ (1 / 10 : ℝ)
  set e := lengthScale z ^ (D.coneExponentAt s - 1)
  set q := √(coshWeight z)
  rw [hq2]
  field_simp

theorem weightedPairingRatio_eq : D.weightedPairingRatio s z = D.baseConnectionWeight s z ^ 2 * (D.warpedMetricAt s).volumeDensity z * lengthScale z ^ 2 := by
  have ha : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have he : 0 < lengthScale z ^ (D.coneExponentAt s - 1) := Real.rpow_pos_of_pos hl _
  have hq : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hq2 : coshWeight z = √(coshWeight z) ^ 2 := (Real.sq_sqrt hW1.le).symm
  have hA : doubledLengthScale z ^ (-(1 / 10) : ℝ) = (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hl1.le _
  have hB : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hB' : doubledLengthScale z ^ (1 / 5 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hK : lengthScale z ^ D.coneExponentAt s = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z := by
    rw [← Real.rpow_add_one hl.ne']; ring_nf
  have hC : lengthScale z ^ (2 * D.coneExponentAt s) = (lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z) ^ 2 := by
    rw [← hK, sq, ← Real.rpow_add hl]; ring_nf
  have hV : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
    rw [two_mul, Real.exp_add]
  simp only [CouplingPath.baseConnectionWeight, CouplingPath.commonWeight, CouplingPath.weightedPairingRatio, CouplingPath.pairingRatio, WarpedMetric.volumeDensity]
  rw [hB, hK, hV, hE]
  set a := doubledLengthScale z ^ (1 / 10 : ℝ)
  set e := lengthScale z ^ (D.coneExponentAt s - 1)
  set q := √(coshWeight z)
  rw [hq2]
  field_simp

theorem pairingRatio_eq_of_doubledLengthScale_eq_one (h1 : doubledLengthScale z = 1) : D.pairingRatio s z = D.fiberConnectionWeight s z ^ 2 * (D.warpedMetricAt s).volumeDensity z * lengthScale z ^ 2 ∧
    D.pairingRatio s z = D.spinorWeight s z ^ 2 * (D.warpedMetricAt s).volumeDensity z * lengthScale z ^ 2 := by
  have ha : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have he : 0 < lengthScale z ^ (D.coneExponentAt s - 1) := Real.rpow_pos_of_pos hl _
  have hq : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hq2 : coshWeight z = √(coshWeight z) ^ 2 := (Real.sq_sqrt hW1.le).symm
  have hA : doubledLengthScale z ^ (-(1 / 10) : ℝ) = (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hl1.le _
  have hB : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hB' : doubledLengthScale z ^ (1 / 5 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hK : lengthScale z ^ D.coneExponentAt s = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z := by
    rw [← Real.rpow_add_one hl.ne']; ring_nf
  have hC : lengthScale z ^ (2 * D.coneExponentAt s) = (lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z) ^ 2 := by
    rw [← hK, sq, ← Real.rpow_add hl]; ring_nf
  have hV : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
    rw [two_mul, Real.exp_add]
  simp only [CouplingPath.fiberConnectionWeight, CouplingPath.spinorWeight, CouplingPath.commonWeight, CouplingPath.pairingRatio, WarpedMetric.volumeDensity]
  rw [h1, Real.one_rpow, Real.one_rpow, hK, hV, hE]
  set e := lengthScale z ^ (D.coneExponentAt s - 1)
  set q := √(coshWeight z)
  rw [hq2]
  constructor <;> field_simp

theorem lengthScale_mul_fiberWarpProduct_mul_exp_eq : lengthScale z * (D.warpedMetricAt s).fiberWarpProduct z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z * connectionWeight z =
    (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z * (slowWeight z)⁻¹ * doubledLengthScale z ^ (1 / 5 : ℝ) := by
  have ha : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have he : 0 < lengthScale z ^ (D.coneExponentAt s - 1) := Real.rpow_pos_of_pos hl _
  have hq : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hq2 : coshWeight z = √(coshWeight z) ^ 2 := (Real.sq_sqrt hW1.le).symm
  have hA : doubledLengthScale z ^ (-(1 / 10) : ℝ) = (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hl1.le _
  have hB : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hB' : doubledLengthScale z ^ (1 / 5 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have hK : lengthScale z ^ D.coneExponentAt s = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z := by
    rw [← Real.rpow_add_one hl.ne']; ring_nf
  have hC : lengthScale z ^ (2 * D.coneExponentAt s) = (lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z) ^ 2 := by
    rw [← hK, sq, ← Real.rpow_add hl]; ring_nf
  have hV : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
    rw [two_mul, Real.exp_add]
  simp only [CouplingPath.baseConnectionWeight, CouplingPath.commonWeight, connectionWeight]
  rw [hB', hK, hE]
  set a := doubledLengthScale z ^ (1 / 10 : ℝ)
  set e := lengthScale z ^ (D.coneExponentAt s - 1)
  set q := √(coshWeight z)
  rw [hq2]
  field_simp

end
end WeightedPairingAdjoint
end MonopoleEquations
