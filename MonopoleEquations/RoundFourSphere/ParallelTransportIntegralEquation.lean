import MonopoleEquations.BubblingCompactness.ParallelTransportIntegralEquation
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology Nat
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportSmoothness
open ParallelTransportIntegralEquation

variable {r s : ℕ}

def primitiveMulCLM : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s :=
  (ContinuousLinearMap.compL ℝ (UnitIntervalPathSpace r s) (UnitIntervalPathSpace r s) (UnitIntervalPathSpace r s) primitive) ∘L (ContinuousLinearMap.mul ℝ (UnitIntervalPathSpace r s))

theorem primitiveMulCLM_apply (β g : UnitIntervalPathSpace r s) (σ : unitInterval) :
    primitiveMulCLM β g σ = ∫ τ in (0 : ℝ)..σ.1, extendToReal β τ * extendToReal g τ := by
  simp [primitiveMulCLM, primitive_apply]; rfl

theorem norm_primitiveMulCLM_pow_apply_le (β : UnitIntervalPathSpace r s) (n : ℕ) (g : UnitIntervalPathSpace r s) (σ : unitInterval) :
    ‖(((primitiveMulCLM β) ^ n) g) σ‖ ≤ (‖β‖ * σ.1) ^ n / n ! * ‖g‖ := by
  induction n generalizing σ with
  | zero => simpa using g.norm_coe_le_norm σ
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, primitiveMulCLM_apply]
    have hσ : (0 : ℝ) ≤ σ.1 := σ.2.1
    have hb : ∀ τ ∈ Ioc (0 : ℝ) σ.1, ‖extendToReal β τ * extendToReal (((primitiveMulCLM β) ^ n) g) τ‖ ≤
        (‖β‖ ^ (n + 1) * ‖g‖ / n !) * τ ^ n := by
      intro τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans σ.2.2⟩
      rw [extendToReal_of_mem_Icc (((primitiveMulCLM β) ^ n) g) hτ']
      calc _ ≤ ‖extendToReal β τ‖ * ‖(((primitiveMulCLM β) ^ n) g) ⟨τ, hτ'⟩‖ := norm_mul_le _ _
        _ ≤ ‖β‖ * ((‖β‖ * τ) ^ n / n ! * ‖g‖) :=
          mul_le_mul (norm_extendToReal_le β τ) (ih ⟨τ, hτ'⟩) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [mul_pow]; field_simp; ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hσ
      (MeasureTheory.ae_of_all _ hb)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_const_mul, integral_pow] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

theorem norm_primitiveMulCLM_pow_le (β : UnitIntervalPathSpace r s) (n : ℕ) : ‖(primitiveMulCLM β) ^ n‖ ≤ ‖β‖ ^ n / n ! := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  refine (norm_primitiveMulCLM_pow_apply_le β n g σ).trans ?_
  have : ‖β‖ * σ.1 ≤ ‖β‖ := by nlinarith [σ.2.2, norm_nonneg β]
  have h0 : 0 ≤ ‖β‖ * σ.1 := mul_nonneg (norm_nonneg _) σ.2.1
  gcongr

theorem isUnit_one_sub_primitiveMulCLM (β : UnitIntervalPathSpace r s) : IsUnit (1 - primitiveMulCLM β) := by
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ‖β‖).eventually
    (gt_mem_nhds zero_lt_one)).exists
  exact isUnit_one_sub_of_norm_pow_lt_one _ n ((norm_primitiveMulCLM_pow_le β n).trans_lt hn)

def linearIntegralEqSolution (β : UnitIntervalPathSpace r s) : UnitIntervalPathSpace r s := Ring.inverse (1 - primitiveMulCLM β) 1

theorem linearIntegralEqSolution_eq (β : UnitIntervalPathSpace r s) : linearIntegralEqSolution β = 1 + primitiveMulCLM β (linearIntegralEqSolution β) := by
  have h := congrArg (fun T : UnitIntervalPathSpace r s →L[ℝ] UnitIntervalPathSpace r s => T 1)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_primitiveMulCLM β))
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at h
  rw [sub_eq_iff_eq_add] at h; exact h

theorem contDiff_linearIntegralEqSolution : ContDiff ℝ ∞ (linearIntegralEqSolution : UnitIntervalPathSpace r s → UnitIntervalPathSpace r s) := by
  rw [contDiff_iff_contDiffAt]
  intro β
  have hK : ContDiffAt ℝ ∞ (fun β => 1 - primitiveMulCLM β) β :=
    contDiffAt_const.sub (primitiveMulCLM.contDiff.contDiffAt)
  have hR : ContDiffAt ℝ ∞ Ring.inverse (1 - primitiveMulCLM β) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) (isUnit_one_sub_primitiveMulCLM β).unit
    rwa [IsUnit.unit_spec] at this
  have h := (ContinuousLinearMap.apply ℝ (UnitIntervalPathSpace r s) (1 : UnitIntervalPathSpace r s)).contDiff.contDiffAt.comp β (hR.comp β hK)
  exact h

def negToGaugeAlgebraCLM : C(unitInterval, InfinitesimalGaugeAlgebra r s) →L[ℝ] UnitIntervalPathSpace r s :=
  -(ContinuousLinearMap.compLeftContinuous ℝ unitInterval (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s))

theorem negToGaugeAlgebraCLM_apply (β : C(unitInterval, InfinitesimalGaugeAlgebra r s)) (σ : unitInterval) :
    negToGaugeAlgebraCLM β σ = -InfinitesimalGaugeAlgebra.toGaugeAlgebra (β σ) := rfl

def parallelTransportSolution (β : C(unitInterval, InfinitesimalGaugeAlgebra r s)) (σ : ℝ) : GaugeAmbientAlgebra r s := extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) σ

theorem isParallelTransportSolution_parallelTransportSolution (β : C(unitInterval, InfinitesimalGaugeAlgebra r s)) :
    IsParallelTransportSolution (fun σ => β (projIcc 0 1 zero_le_one σ)) (parallelTransportSolution β) := by
  have hF : ∀ σ ∈ Icc (0 : ℝ) 1, parallelTransportSolution β σ = 1 + ∫ τ in (0 : ℝ)..σ, extendToReal (negToGaugeAlgebraCLM β) τ * extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) τ := by
    intro σ hσ
    rw [parallelTransportSolution, extendToReal_of_mem_Icc _ hσ]
    conv_lhs => rw [linearIntegralEqSolution_eq (negToGaugeAlgebraCLM β)]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, primitiveMulCLM_apply]
  have hc : Continuous fun τ => extendToReal (negToGaugeAlgebraCLM β) τ * extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) τ := (continuous_extendToReal _).mul (continuous_extendToReal _)
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [hF 0 ⟨le_rfl, zero_le_one⟩]; simp
  · have hd : HasDerivAt (fun σ => 1 + ∫ τ in (0 : ℝ)..σ, extendToReal (negToGaugeAlgebraCLM β) τ * extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) τ)
        (extendToReal (negToGaugeAlgebraCLM β) σ * extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) σ) σ :=
      (hc.integral_hasStrictDerivAt 0 σ).hasDerivAt.const_add 1
    have he : extendToReal (negToGaugeAlgebraCLM β) σ * extendToReal (linearIntegralEqSolution (negToGaugeAlgebraCLM β)) σ = -(InfinitesimalGaugeAlgebra.toGaugeAlgebra (β (projIcc 0 1 zero_le_one σ))) * parallelTransportSolution β σ := by
      rfl
    rw [← he]
    exact hd.hasDerivWithinAt.congr (fun y hy => hF y hy) (hF σ hσ)

end ParallelTransportSmoothness
end MonopoleEquations
