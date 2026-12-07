import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem firstOrderOperator_smul (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {φ : RealFourSpace → ℝ} {u : RealFourSpace → W}
    {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    covariantFirstOrderOperator e Γ γ (fun y => φ y • u y) x = φ x • covariantFirstOrderOperator e Γ γ u x + ∑ i, e.directionalDeriv i φ x • γ i (u x) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong_smul hφ hu, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
  abel

theorem firstOrderOperator_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem directionalDeriv_eq_covariantDeriv_zero (e : Frame) (φ : RealFourSpace → ℝ) (x : RealFourSpace) (i : Fin 4) :
    e.directionalDeriv i φ x = covariantDeriv e (0 : Connection ℝ) φ x i := by
  simp [covariantDeriv, covariantDerivAlong]

theorem norm_sum_directionalDeriv_smul_le (e : Frame) (γ : Fin 4 → (W →L[ℝ] W')) (φ : RealFourSpace → ℝ) (x : RealFourSpace) (v : W) :
    ‖∑ i, e.directionalDeriv i φ x • γ i v‖ ≤ (∑ i, ‖γ i‖) * ‖covariantDeriv e (0 : Connection ℝ) φ x‖ * ‖v‖ := by
  have hd : ∀ i, |e.directionalDeriv i φ x| ≤ ‖covariantDeriv e (0 : Connection ℝ) φ x‖ := by
    intro i
    rw [directionalDeriv_eq_covariantDeriv_zero, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  calc ‖∑ i, e.directionalDeriv i φ x • γ i v‖ ≤ ∑ i, ‖e.directionalDeriv i φ x • γ i v‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖γ i‖ * ‖covariantDeriv e (0 : Connection ℝ) φ x‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |e.directionalDeriv i φ x| * ‖γ i v‖ ≤ ‖covariantDeriv e (0 : Connection ℝ) φ x‖ * (‖γ i‖ * ‖v‖) :=
              mul_le_mul (hd i) ((γ i).le_opNorm v) (norm_nonneg _) (norm_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s)
include hP

theorem deformationOperator_smul [Fact DeformationOperatorLocalCalculus] {φ : RealFourSpace → ℝ} {u : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    P.unperturbedDeformationOperator e A (fun y => φ y • u y) x = φ x • P.unperturbedDeformationOperator e A u x + ∑ i, e.directionalDeriv i φ x • P.deformationSymbol i (u x) := by
  have h := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).1
  rw [h e A (fun y => φ y • u y) x (hφ.smul hu), h e A u x hu, firstOrderOperator_smul e _ _ hφ hu]

theorem adjointChiralCodiffOperator_smul [Fact DeformationOperatorLocalCalculus] {φ : RealFourSpace → ℝ} {u : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    P.adjointChiralCodiffOperator e A (fun y => φ y • u y) x = φ x • P.adjointChiralCodiffOperator e A u x - ∑ i, e.directionalDeriv i φ x • P.adjointDeformationSymbol i (u x) := by
  have h := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.1
  rw [h e A (fun y => φ y • u y) x (hφ.smul hu), h e A u x hu, firstOrderOperator_smul e _ _ hφ hu]
  simp only [neg_add, smul_neg]
  abel

theorem deformationOperator_congr_of_eventuallyEq [Fact DeformationOperatorLocalCalculus] {u v : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v)
    (hu : DifferentiableAt ℝ u x) : P.unperturbedDeformationOperator e A u x = P.unperturbedDeformationOperator e A v x := by
  have hD := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).1
  rw [hD e A u x hu, hD e A v x (hu.congr_of_eventuallyEq h.symm)]
  exact (firstOrderOperator_congr h _).self_of_nhds

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq [Fact DeformationOperatorLocalCalculus] {u v : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v)
    (hu : DifferentiableAt ℝ u x) : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A v x := by
  have hD := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.1
  rw [hD e A u x hu, hD e A v x (hu.congr_of_eventuallyEq h.symm)]
  rw [(firstOrderOperator_congr h _).self_of_nhds]

theorem adjointChiralCodiffOperator_eq_zero_of_eventuallyEq_zero [Fact DeformationOperatorLocalCalculus] {u : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] fun _ => 0) :
    P.adjointChiralCodiffOperator e A u x = 0 := by
  rw [adjointChiralCodiffOperator_congr_of_eventuallyEq P hP e A h ((differentiableAt_const (0 : DeformationTargetFiber r s V)).congr_of_eventuallyEq h)]
  have hD := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.1
  rw [hD e A _ x (differentiableAt_const _), firstOrderOperator_zero, neg_zero]

theorem deformationOperator_eq_zero_of_eventuallyEq_zero [Fact DeformationOperatorLocalCalculus] {u : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] fun _ => 0) :
    P.unperturbedDeformationOperator e A u x = 0 := by
  rw [deformationOperator_congr_of_eventuallyEq P hP e A h ((differentiableAt_const (0 : DeformationDomainFiber r s V)).congr_of_eventuallyEq h)]
  have hD := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).1
  rw [hD e A _ x (differentiableAt_const _), firstOrderOperator_zero]

theorem positiveGaugeAction_sub [Fact DeformationOperatorLocalCalculus] (g : GaugeAmbientAlgebra r s) (u v : DeformationDomainFiber r s V) : P.positiveGaugeAction g (u - v) = P.positiveGaugeAction g u - P.positiveGaugeAction g v := by
  obtain ⟨Gp, Gm, -, -, -, -, hp, -⟩ := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.2.2.2.2.2.2.1
  rw [← hp, ← hp, ← hp, map_sub]

theorem negativeGaugeAction_sub [Fact DeformationOperatorLocalCalculus] (g : GaugeAmbientAlgebra r s) (u v : DeformationTargetFiber r s V) : P.negativeGaugeAction g (u - v) = P.negativeGaugeAction g u - P.negativeGaugeAction g v := by
  obtain ⟨Gp, Gm, -, -, -, -, -, hm⟩ := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.2.2.2.2.2.2.1
  rw [← hm, ← hm, ← hm, map_sub]

theorem norm_positiveGaugeAction_of_mem_unitary [Fact DeformationOperatorLocalCalculus] {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u : DeformationDomainFiber r s V) :
    ‖P.positiveGaugeAction g u‖ = ‖u‖ := (((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.2.2.2.2.2.1 g hg).1 u

theorem norm_negativeGaugeAction_of_mem_unitary [Fact DeformationOperatorLocalCalculus] {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u : DeformationTargetFiber r s V) :
    ‖P.negativeGaugeAction g u‖ = ‖u‖ := (((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hP).2.2.2.2.2.2.1 g hg).2.1 u
end

theorem norm_add_three_sq_le {W : Type} [NormedAddCommGroup W] (a b c : W) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h := norm_add₃_le (a := a) (b := b) (c := c)
  have h0 := norm_nonneg (a + b + c)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖), norm_nonneg a,
    norm_nonneg b, norm_nonneg c]

theorem norm_add_four_sq_le {W : Type} [NormedAddCommGroup W] (a b c d : W) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add₃_le (a := a) (b := b) (c := c)])
  have h0 := norm_nonneg (a + b + c + d)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖), norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d]

end ShiftedInverseEnergyEstimate
end MonopoleEquations
