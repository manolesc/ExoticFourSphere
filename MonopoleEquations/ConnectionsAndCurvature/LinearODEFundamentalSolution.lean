import Mathlib
import MonopoleEquations.BubblingCompactness.UnitIntervalCurrying
open scoped ContDiff Topology Nat
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LinearODEFundamentalSolution

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

abbrev UnitIntervalContinuousMap (R : Type) [NormedRing R] : Type := C(unitInterval, R)

def extendByConst (g : UnitIntervalContinuousMap R) (τ : ℝ) : R := g (projIcc 0 1 zero_le_one τ)

theorem continuous_extendByConst (g : UnitIntervalContinuousMap R) : Continuous (extendByConst g) := g.continuous.comp continuous_projIcc

theorem extendByConst_of_mem_Icc (g : UnitIntervalContinuousMap R) {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : extendByConst g τ = g ⟨τ, h⟩ := by
  simp [extendByConst, projIcc_of_mem _ h]

theorem norm_extendByConst_le (g : UnitIntervalContinuousMap R) (τ : ℝ) : ‖extendByConst g τ‖ ≤ ‖g‖ := g.norm_coe_le_norm _

def primitiveLinearMap : UnitIntervalContinuousMap R →ₗ[ℝ] UnitIntervalContinuousMap R where
  toFun g := ⟨fun σ => ∫ τ in (0 : ℝ)..σ.1, extendByConst g τ,
    (intervalIntegral.continuous_primitive (fun a b => (continuous_extendByConst g).intervalIntegrable a b) 0).comp
      continuous_subtype_val⟩
  map_add' g h := by
    ext1 σ
    show ∫ τ in (0 : ℝ)..σ.1, (extendByConst g τ + extendByConst h τ) = (∫ τ in (0 : ℝ)..σ.1, extendByConst g τ) + ∫ τ in (0 : ℝ)..σ.1, extendByConst h τ
    exact intervalIntegral.integral_add ((continuous_extendByConst g).intervalIntegrable _ _)
      ((continuous_extendByConst h).intervalIntegrable _ _)
  map_smul' c g := by
    ext1 σ
    show ∫ τ in (0 : ℝ)..σ.1, c • extendByConst g τ = c • ∫ τ in (0 : ℝ)..σ.1, extendByConst g τ
    exact intervalIntegral.integral_smul c _

theorem primitiveLinearMap_apply (g : UnitIntervalContinuousMap R) (σ : unitInterval) : primitiveLinearMap g σ = ∫ τ in (0 : ℝ)..σ.1, extendByConst g τ := rfl

def primitive : UnitIntervalContinuousMap R →L[ℝ] UnitIntervalContinuousMap R := primitiveLinearMap.mkContinuous 1 fun g => by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  rw [primitiveLinearMap_apply]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ.1)
    (fun τ _ => norm_extendByConst_le g τ)
  have h2 : |σ.1 - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg σ.2.1]; exact σ.2.2
  calc _ ≤ ‖g‖ * |σ.1 - 0| := h1
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = 1 * ‖g‖ := by ring

theorem primitive_apply (g : UnitIntervalContinuousMap R) (σ : unitInterval) : primitive g σ = ∫ τ in (0 : ℝ)..σ.1, extendByConst g τ := by
  simp [primitive, primitiveLinearMap_apply]

def primitiveMulCLM : UnitIntervalContinuousMap R →L[ℝ] UnitIntervalContinuousMap R →L[ℝ] UnitIntervalContinuousMap R :=
  (ContinuousLinearMap.compL ℝ (UnitIntervalContinuousMap R) (UnitIntervalContinuousMap R) (UnitIntervalContinuousMap R) primitive) ∘L (ContinuousLinearMap.mul ℝ (UnitIntervalContinuousMap R))

theorem primitiveMulCLM_apply (β g : UnitIntervalContinuousMap R) (σ : unitInterval) :
    primitiveMulCLM β g σ = ∫ τ in (0 : ℝ)..σ.1, extendByConst β τ * extendByConst g τ := by
  simp [primitiveMulCLM, primitive_apply]; rfl

theorem norm_primitiveMulCLM_pow_apply_le (β : UnitIntervalContinuousMap R) (n : ℕ) (g : UnitIntervalContinuousMap R) (σ : unitInterval) :
    ‖(((primitiveMulCLM β) ^ n) g) σ‖ ≤ (‖β‖ * σ.1) ^ n / n ! * ‖g‖ := by
  induction n generalizing σ with
  | zero => simpa using g.norm_coe_le_norm σ
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, primitiveMulCLM_apply]
    have hσ : (0 : ℝ) ≤ σ.1 := σ.2.1
    have hb : ∀ τ ∈ Ioc (0 : ℝ) σ.1, ‖extendByConst β τ * extendByConst (((primitiveMulCLM β) ^ n) g) τ‖ ≤
        (‖β‖ ^ (n + 1) * ‖g‖ / n !) * τ ^ n := by
      intro τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans σ.2.2⟩
      rw [extendByConst_of_mem_Icc (((primitiveMulCLM β) ^ n) g) hτ']
      calc _ ≤ ‖extendByConst β τ‖ * ‖(((primitiveMulCLM β) ^ n) g) ⟨τ, hτ'⟩‖ := norm_mul_le _ _
        _ ≤ ‖β‖ * ((‖β‖ * τ) ^ n / n ! * ‖g‖) :=
          mul_le_mul (norm_extendByConst_le β τ) (ih ⟨τ, hτ'⟩) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [mul_pow]; field_simp; ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hσ
      (MeasureTheory.ae_of_all _ hb)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_const_mul, integral_pow] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

theorem norm_primitiveMulCLM_pow_le (β : UnitIntervalContinuousMap R) (n : ℕ) : ‖(primitiveMulCLM β) ^ n‖ ≤ ‖β‖ ^ n / n ! := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  refine (norm_primitiveMulCLM_pow_apply_le β n g σ).trans ?_
  have : ‖β‖ * σ.1 ≤ ‖β‖ := by nlinarith [σ.2.2, norm_nonneg β]
  have h0 : 0 ≤ ‖β‖ * σ.1 := mul_nonneg (norm_nonneg _) σ.2.1
  gcongr

theorem isUnit_one_sub_of_norm_pow_lt_one {S : Type} [NormedRing S] [HasSummableGeomSeries S] (K : S) (n : ℕ)
    (hn' : ‖K ^ n‖ < 1) : IsUnit (1 - K) := by
  obtain ⟨u, hu⟩ : ∃ u : Sˣ, (u : S) = 1 - K ^ n := ⟨Units.oneSub (K ^ n) hn', rfl⟩
  have h1 : (1 - K) * (∑ i ∈ Finset.range n, K ^ i) = u := by rw [hu, mul_neg_geom_sum]
  have h2 : (∑ i ∈ Finset.range n, K ^ i) * (1 - K) = u := by rw [hu, geom_sum_mul_neg]
  generalize (∑ i ∈ Finset.range n, K ^ i) = T at h1 h2
  have hr : (1 - K) * (T * ↑u⁻¹) = 1 := by rw [← mul_assoc, h1, Units.mul_inv]
  have hl : (↑u⁻¹ * T) * (1 - K) = 1 := by rw [mul_assoc, h2, Units.inv_mul]
  have he : T * ↑u⁻¹ = ↑u⁻¹ * T := by
    calc T * ↑u⁻¹ = ((↑u⁻¹ * T) * (1 - K)) * (T * ↑u⁻¹) := by rw [hl, one_mul]
      _ = (↑u⁻¹ * T) * ((1 - K) * (T * ↑u⁻¹)) := by rw [mul_assoc]
      _ = ↑u⁻¹ * T := by rw [hr, mul_one]
  exact ⟨⟨1 - K, T * ↑u⁻¹, hr, by rw [he, hl]⟩, rfl⟩

theorem isUnit_one_sub_primitiveMulCLM (β : UnitIntervalContinuousMap R) : IsUnit (1 - primitiveMulCLM β) := by
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ‖β‖).eventually
    (gt_mem_nhds zero_lt_one)).exists
  exact isUnit_one_sub_of_norm_pow_lt_one _ n ((norm_primitiveMulCLM_pow_le β n).trans_lt hn)

def fundamentalSolution (β : UnitIntervalContinuousMap R) : UnitIntervalContinuousMap R := Ring.inverse (1 - primitiveMulCLM β) 1

theorem fundamentalSolution_eq_one_add (β : UnitIntervalContinuousMap R) : fundamentalSolution β = 1 + primitiveMulCLM β (fundamentalSolution β) := by
  have h := congrArg (fun T : UnitIntervalContinuousMap R →L[ℝ] UnitIntervalContinuousMap R => T 1)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_primitiveMulCLM β))
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at h
  rw [sub_eq_iff_eq_add] at h; exact h

theorem eq_fundamentalSolution_of_eq_one_add {β ψ : UnitIntervalContinuousMap R} (h : ψ = 1 + primitiveMulCLM β ψ) : ψ = fundamentalSolution β := by
  have h1 : (1 - primitiveMulCLM β) ψ = 1 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; nth_rw 1 [h]; abel
  have h2 := congrArg (fun T : UnitIntervalContinuousMap R →L[ℝ] UnitIntervalContinuousMap R => T ψ)
    (Ring.inverse_mul_cancel _ (isUnit_one_sub_primitiveMulCLM β))
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, h1] at h2
  rw [fundamentalSolution, h2]

end LinearODEFundamentalSolution
end MonopoleEquations
