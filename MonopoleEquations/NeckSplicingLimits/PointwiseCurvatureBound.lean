import MonopoleEquations.NeckSplicingLimits.PointwiseCurvatureBoundBasic
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCurvatureBound

variable {r s : ℕ}

theorem norm_fieldStrength_apply_le_of_integral_le [Fact JetInequalitiesRestrictLocalLimit] {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {ε C' : ℝ} (hC' : 0 < C')
    (hR : ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ κ : ℝ), 0 < ρ → ρ ≤ 1 →
      FrameBoundedOn e (ball x ρ) 2 (K 2) → JetDensityInequalities C 0 e (ball x ρ) κ j → IntegrableOn (j 0) (ball x ρ) →
      (∫ y in ball x ρ, j 0 y) ≤ ε → j 0 x ≤ C' * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4))
    {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ} (hc : JetDensityControl C K e A U j)
    (y : RealFourSpace) (ρ : ℝ) (T : Set RealFourSpace) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hyT : ball y ρ ⊆ T)
    (hT : MeasurableSet T) (hTU : T ⊆ U) (hsm : (∫ x in T, j 0 x) ≤ ε) (i i' : Fin 4) :
    ‖fieldStrength e A y i i'‖ ≤ √(C' * (K 0 ^ 6 * ρ ^ 2 + (∫ x in T, j 0 x) / ρ ^ 4)) := by
  have hU' : ball y ρ ⊆ U := hyT.trans hTU
  have hB := ((Fact.out : JetInequalitiesRestrictLocalLimit) C 0 (K 0) e j U).1 (hc.jetDensityInequalities 0) (ball y ρ) hU' isOpen_ball 0
    le_rfl (K 0) le_rfl
  have h0 : ∀ x ∈ U, 0 ≤ j 0 x := (hc.jetDensityInequalities 0).nonneg 0
  have hle : (∫ x in ball y ρ, j 0 x) ≤ ∫ x in T, j 0 x := setIntegral_mono_of_nonneg_of_subset hc.integrableOn_and_integral_le.1 h0 hT hTU hyT
  have hj := hR e j y ρ (K 0) hρ hρ1 (frameBoundedOn_mono (hc.frameBoundedOn 2) hU') hB (hc.integrableOn_and_integral_le.1.mono_set hU')
    (hle.trans hsm)
  have hj' : j 0 y ≤ C' * (K 0 ^ 6 * ρ ^ 2 + (∫ x in T, j 0 x) / ρ ^ 4) := by
    refine hj.trans ?_
    gcongr
  have hyU : y ∈ U := hU' (mem_ball_self hρ)
  have hd := hc.iteratedDerivNormSq_fieldStrength_le 0 y hyU
  simp only [iteratedCovariantDerivNormSq_zero] at hd
  have hF : ‖fieldStrength e A y i i'‖ ^ 2 ≤ j 0 y := by
    refine le_trans ?_ hd
    calc ‖fieldStrength e A y i i'‖ ^ 2 ≤ ∑ b, ‖fieldStrength e A y i b‖ ^ 2 :=
          Finset.single_le_sum (f := fun b => ‖fieldStrength e A y i b‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ i')
      _ ≤ ∑ a, ∑ b, ‖fieldStrength e A y a b‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ∑ b, ‖fieldStrength e A y a b‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  have := Real.abs_le_sqrt (hF.trans hj')
  rwa [abs_norm] at this

theorem sq_sq_mul_sqrt_rescaled_eq (t c C' K E : ℝ) (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ C' * (K ^ 6 * (t / c) ^ 2 + E / (t / c) ^ 4)) :
    (t ^ 2 * √(C' * (K ^ 6 * (t / c) ^ 2 + E / (t / c) ^ 4))) ^ 2 =
      C' * K ^ 6 * t ^ 6 / c ^ 2 + c ^ 4 * C' * E := by
  rw [mul_pow, Real.sq_sqrt hB]
  field_simp

end PointwiseCurvatureBound
end MonopoleEquations
