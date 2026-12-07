import MonopoleEquations.NeckSplicingLimits.UniformCurvatureBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckDecayBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_imQuaternionTensorAction_le (P : QuaternionicRepresentation r s V) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) (v : V) (F : ℝ) (hη : ∀ a, ‖η a‖ ≤ F) :
    ‖P.imQuaternionTensorAction η v‖ ≤ (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ * F * ‖v‖ := by
  unfold QuaternionicRepresentation.imQuaternionTensorAction
  rw [ContinuousLinearMap.sum_apply, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [ContinuousLinearMap.mul_apply]
  calc ‖P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (η a) v)‖ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * ‖P.infinitesimalAction (η a) v‖ := (P.quaternionMul (imaginaryUnits a)).le_opNorm _
    _ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * (‖P.infinitesimalAction‖ * ‖η a‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (P.infinitesimalAction.le_opNorm₂ _ _) (norm_nonneg _)
    _ ≤ ‖P.quaternionMul (imaginaryUnits a)‖ * (‖P.infinitesimalAction‖ * F * ‖v‖) := by
        gcongr
        exact hη a
    _ = _ := by ring

theorem norm_antiSelfDualFieldStrength_sq_le (hFA : TwoFormDecomposition) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace)
    (hanti : ∀ i j, fieldStrength e A x j i = -fieldStrength e A x i j) :
    ‖antiSelfDualFieldStrength e A x‖ ^ 2 ≤ ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
  have h := (hFA.eq_selfDual_add_antiSelfDual_of_skew (W := InfinitesimalGaugeAlgebra r s) (fieldStrength e A x) hanti).2.1
  have h2 : ‖fieldStrength e A x‖ ^ 2 = ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun a _ => PiLp.norm_sq_eq_of_L2 _ _
  unfold antiSelfDualFieldStrength
  nlinarith [sq_nonneg ‖selfDualComponents _ (fieldStrength e A x)‖]

theorem firstOrderOperator_congr_of_eventuallyEq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u v : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] v) : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ v x := by
  unfold covariantFirstOrderOperator covariantDerivAlong Frame.directionalDeriv
  rw [h.fderiv_eq, h.eq_of_nhds]

theorem norm_sumCovariantDerivSq_le [Fact CovariantDerivCommutatorIdentities] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (hWS : SpinorSecondOrderCurvatureIdentities) (hGC : GaugeConnectionIdentities)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {χ h : RealFourSpace → V} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hD : ∀ x ∈ U, P.chiralOperatorAdjoint e A χ x = h x) {y : RealFourSpace} (hy : y ∈ U)
    {S L F : ℝ} (hS : |e.scalarCurvature y| ≤ S) (hL : ∀ i j k, |e.connectionCoeff i j k y| ≤ L) (hF : ‖antiSelfDualFieldStrength e A y‖ ≤ F) :
    ‖sumCovariantDerivSq e (P.negativeSpinorConnection e A) χ y‖ ≤ S / 4 * ‖χ y‖ + (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ * F * ‖χ y‖ +
      (∑ i, ‖P.symbol i‖) * √(iteratedCovariantDerivNormSq e (P.positiveSpinorConnection e A) 1 h y) + 16 * L * √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y) := by
  have hU : IsOpen U := he.isOpen
  have hΓ := (hGC.connections_isMetricOn hP he hA).2.2
  have hcov := ((Fact.out : CovariantDerivCommutatorIdentities) V e U (P.negativeSpinorConnection e A) χ he hΓ.contDiffOn hχ).1
  have hd : ∀ j, DifferentiableAt ℝ (covariantDerivAlong e (P.negativeSpinorConnection e A) j χ) y := by
    intro j
    have := (hcov [j]).differentiableOn (by simp) y hy
    exact this.differentiableAt (hU.mem_nhds hy)
  rw [sumCovariantDerivSq_eq_divCovariantDeriv_add e _ χ y hd]
  have hW := hWS.chiralOperator_comp_adjoint_eq hP he hA hχ y hy
  have hDh : P.chiralOperator e A (P.chiralOperatorAdjoint e A χ) y = P.chiralOperator e A h y := by
    unfold QuaternionicRepresentation.chiralOperator
    apply firstOrderOperator_congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hy] with x hx using hD x hx
  rw [hDh] at hW
  have hlap : divCovariantDeriv e (P.negativeSpinorConnection e A) χ y =
      (e.scalarCurvature y / 4) • χ y - P.imQuaternionTensorAction (fun a => antiSelfDualFieldStrength e A y a) (χ y) - P.chiralOperator e A h y := by
    rw [hW]; abel
  rw [hlap]
  have h1 : ‖(e.scalarCurvature y / 4) • χ y‖ ≤ S / 4 * ‖χ y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS (by norm_num)) (norm_nonneg _)
  have h2 := norm_imQuaternionTensorAction_le P (fun a => antiSelfDualFieldStrength e A y a) (χ y) F
    (fun a => (PiLp.norm_apply_le (antiSelfDualFieldStrength e A y) a).trans hF)
  have h3 : ‖P.chiralOperator e A h y‖ ≤ (∑ i, ‖P.symbol i‖) * √(iteratedCovariantDerivNormSq e (P.positiveSpinorConnection e A) 1 h y) := norm_firstOrderOperator_le _ _ _ _ _
  have h4 : ‖∑ i, ∑ k, e.connectionCoeff i i k y • covariantDerivAlong e (P.negativeSpinorConnection e A) k χ y‖ ≤
      16 * L * √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y) := by
    have hk : ∀ i k, ‖e.connectionCoeff i i k y • covariantDerivAlong e (P.negativeSpinorConnection e A) k χ y‖ ≤
        L * √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y) := by
      intro i k
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hL i i k) (norm_covariantDerivAlong_le_sqrt _ _ _ _ _) (norm_nonneg _) ((abs_nonneg _).trans (hL i i k))
    calc _ ≤ ∑ i : Fin 4, ∑ k : Fin 4, L * √(iteratedCovariantDerivNormSq e (P.negativeSpinorConnection e A) 1 χ y) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk i k))
      _ = _ := by simp; ring
  calc _ ≤ ‖(e.scalarCurvature y / 4) • χ y‖ + ‖P.imQuaternionTensorAction (fun a => antiSelfDualFieldStrength e A y a) (χ y)‖ + ‖P.chiralOperator e A h y‖ +
        ‖∑ i, ∑ k, e.connectionCoeff i i k y • covariantDerivAlong e (P.negativeSpinorConnection e A) k χ y‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by linarith
end NeckDecayBound
end MonopoleEquations
