import MonopoleEquations.BubblingCompactness.UnitIntervalCurrying
open scoped ContDiff Topology Quaternion Nat
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportIntegralEquation

variable {r s : ℕ}

abbrev UnitIntervalPathSpace (r s : ℕ) : Type := C(unitInterval, GaugeAmbientAlgebra r s)

def extendToReal (g : UnitIntervalPathSpace r s) (τ : ℝ) : GaugeAmbientAlgebra r s := g (projIcc 0 1 zero_le_one τ)

theorem continuous_extendToReal (g : UnitIntervalPathSpace r s) : Continuous (extendToReal g) := g.continuous.comp continuous_projIcc

theorem extendToReal_of_mem_Icc (g : UnitIntervalPathSpace r s) {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : extendToReal g τ = g ⟨τ, h⟩ := by
  simp [extendToReal, projIcc_of_mem _ h]

theorem norm_extendToReal_le (g : UnitIntervalPathSpace r s) (τ : ℝ) : ‖extendToReal g τ‖ ≤ ‖g‖ := g.norm_coe_le_norm _

def primitiveLinear : UnitIntervalPathSpace r s →ₗ[ℝ] UnitIntervalPathSpace r s where
  toFun g := ⟨fun σ => ∫ τ in (0 : ℝ)..σ.1, extendToReal g τ,
    (intervalIntegral.continuous_primitive (fun a b => (continuous_extendToReal g).intervalIntegrable a b) 0).comp
      continuous_subtype_val⟩
  map_add' g h := by
    ext1 σ
    show ∫ τ in (0 : ℝ)..σ.1, (extendToReal g τ + extendToReal h τ) = (∫ τ in (0 : ℝ)..σ.1, extendToReal g τ) + ∫ τ in (0 : ℝ)..σ.1, extendToReal h τ
    exact intervalIntegral.integral_add ((continuous_extendToReal g).intervalIntegrable _ _)
      ((continuous_extendToReal h).intervalIntegrable _ _)
  map_smul' c g := by
    ext1 σ
    show ∫ τ in (0 : ℝ)..σ.1, c • extendToReal g τ = c • ∫ τ in (0 : ℝ)..σ.1, extendToReal g τ
    exact intervalIntegral.integral_smul c _

theorem primitiveLinear_apply (g : UnitIntervalPathSpace r s) (σ : unitInterval) : primitiveLinear g σ = ∫ τ in (0 : ℝ)..σ.1, extendToReal g τ := rfl

def primitive : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s := primitiveLinear.mkContinuous 1 fun g => by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  rw [primitiveLinear_apply]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ.1)
    (fun τ _ => norm_extendToReal_le g τ)
  have h2 : |σ.1 - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg σ.2.1]; exact σ.2.2
  calc _ ≤ ‖g‖ * |σ.1 - 0| := h1
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = 1 * ‖g‖ := by ring

theorem primitive_apply (g : UnitIntervalPathSpace r s) (σ : unitInterval) : primitive g σ = ∫ τ in (0 : ℝ)..σ.1, extendToReal g τ := by
  simp [primitive, primitiveLinear_apply]

def mulPrimitiveOperator : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s :=
  (ContinuousLinearMap.compL ℝ (UnitIntervalPathSpace r s) (UnitIntervalPathSpace r s) (UnitIntervalPathSpace r s) primitive) ∘L
    (ContinuousLinearMap.mul ℝ (UnitIntervalPathSpace r s)).flip

theorem mulPrimitiveOperator_apply (β g : UnitIntervalPathSpace r s) (σ : unitInterval) :
    mulPrimitiveOperator β g σ = ∫ τ in (0 : ℝ)..σ.1, extendToReal g τ * extendToReal β τ := by
  simp [mulPrimitiveOperator, primitive_apply]; rfl

theorem norm_mulPrimitiveOperator_pow_apply_le (β : UnitIntervalPathSpace r s) (n : ℕ) (g : UnitIntervalPathSpace r s) (σ : unitInterval) :
    ‖(((mulPrimitiveOperator β) ^ n) g) σ‖ ≤ (‖β‖ * σ.1) ^ n / n ! * ‖g‖ := by
  induction n generalizing σ with
  | zero => simpa using g.norm_coe_le_norm σ
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, mulPrimitiveOperator_apply]
    have hσ : (0 : ℝ) ≤ σ.1 := σ.2.1
    have hb : ∀ τ ∈ Ioc (0 : ℝ) σ.1, ‖extendToReal (((mulPrimitiveOperator β) ^ n) g) τ * extendToReal β τ‖ ≤
        (‖β‖ ^ (n + 1) * ‖g‖ / n !) * τ ^ n := by
      intro τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans σ.2.2⟩
      rw [extendToReal_of_mem_Icc _ hτ']
      calc _ ≤ ‖(((mulPrimitiveOperator β) ^ n) g) ⟨τ, hτ'⟩‖ * ‖extendToReal β τ‖ := norm_mul_le _ _
        _ ≤ ((‖β‖ * τ) ^ n / n ! * ‖g‖) * ‖β‖ :=
          mul_le_mul (ih ⟨τ, hτ'⟩) (norm_extendToReal_le β τ) (norm_nonneg _)
            (mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg _) hτ.1.le) _)
              (by positivity)) (norm_nonneg _))
        _ = _ := by rw [mul_pow]; field_simp; ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hσ
      (MeasureTheory.ae_of_all _ hb)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_const_mul, integral_pow] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

theorem norm_mulPrimitiveOperator_pow_le (β : UnitIntervalPathSpace r s) (n : ℕ) : ‖(mulPrimitiveOperator β) ^ n‖ ≤ ‖β‖ ^ n / n ! := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  refine (norm_mulPrimitiveOperator_pow_apply_le β n g σ).trans ?_
  have : ‖β‖ * σ.1 ≤ ‖β‖ := by nlinarith [σ.2.2, norm_nonneg β]
  have h0 : 0 ≤ ‖β‖ * σ.1 := mul_nonneg (norm_nonneg _) σ.2.1
  gcongr

theorem isUnit_one_sub_of_norm_pow_lt_one {R : Type} [NormedRing R] [HasSummableGeomSeries R] (K : R) (n : ℕ)
    (hn' : ‖K ^ n‖ < 1) : IsUnit (1 - K) := by
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, (u : R) = 1 - K ^ n := ⟨Units.oneSub (K ^ n) hn', rfl⟩
  have h1 : (1 - K) * (∑ i ∈ Finset.range n, K ^ i) = u := by rw [hu, mul_neg_geom_sum]
  have h2 : (∑ i ∈ Finset.range n, K ^ i) * (1 - K) = u := by rw [hu, geom_sum_mul_neg]
  generalize (∑ i ∈ Finset.range n, K ^ i) = S at h1 h2
  have hr : (1 - K) * (S * ↑u⁻¹) = 1 := by rw [← mul_assoc, h1, Units.mul_inv]
  have hl : (↑u⁻¹ * S) * (1 - K) = 1 := by rw [mul_assoc, h2, Units.inv_mul]
  have he : S * ↑u⁻¹ = ↑u⁻¹ * S := by
    calc S * ↑u⁻¹ = ((↑u⁻¹ * S) * (1 - K)) * (S * ↑u⁻¹) := by rw [hl, one_mul]
      _ = (↑u⁻¹ * S) * ((1 - K) * (S * ↑u⁻¹)) := by rw [mul_assoc]
      _ = ↑u⁻¹ * S := by rw [hr, mul_one]
  exact ⟨⟨1 - K, S * ↑u⁻¹, hr, by rw [he, hl]⟩, rfl⟩

theorem isUnit_one_sub_mulPrimitiveOperator (β : UnitIntervalPathSpace r s) : IsUnit (1 - mulPrimitiveOperator β) := by
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ‖β‖).eventually
    (gt_mem_nhds zero_lt_one)).exists
  exact isUnit_one_sub_of_norm_pow_lt_one _ n ((norm_mulPrimitiveOperator_pow_le β n).trans_lt hn)

def integralEquationSolution (β : UnitIntervalPathSpace r s) : UnitIntervalPathSpace r s := Ring.inverse (1 - mulPrimitiveOperator β) 1

theorem integralEquationSolution_eq (β : UnitIntervalPathSpace r s) : integralEquationSolution β = 1 + mulPrimitiveOperator β (integralEquationSolution β) := by
  have h := congrArg (fun T : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s => T 1)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_mulPrimitiveOperator β))
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at h
  rw [sub_eq_iff_eq_add] at h; exact h

theorem eq_integralEquationSolution {β ψ : UnitIntervalPathSpace r s} (h : ψ = 1 + mulPrimitiveOperator β ψ) : ψ = integralEquationSolution β := by
  have h1 : (1 - mulPrimitiveOperator β) ψ = 1 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; nth_rw 1 [h]; abel
  have h2 := congrArg (fun T : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s => T ψ)
    (Ring.inverse_mul_cancel _ (isUnit_one_sub_mulPrimitiveOperator β))
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, h1] at h2
  rw [integralEquationSolution, h2]

end ParallelTransportIntegralEquation
end MonopoleEquations
