import MonopoleEquations.LinearizationLimits.ShiftedInverseAdjointPerturbationBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem l2NormSq_shiftedInverse_sub_directionalDeriv_le [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {m : ℝ}
    (hm : 0 < m) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) {S : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hS : B.positiveFieldCocycle.IsSmoothSection S) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))} (hα : B.cotangentAdjointCocycle.IsSmoothSection α)
    {v : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hv : B.positiveFieldCocycle.IsSmoothSection v) {Kp Cv Km Cs Cce C4 : ℝ}
    (hKp : 0 ≤ Kp) (hCv : 0 ≤ Cv) (hKm : 0 ≤ Km) (hCs : 0 ≤ Cs) (hCce : 0 ≤ Cce) (hC4 : 0 ≤ C4)
    (hvb : 𝒜.IsNormBoundedBy v Cv) (hcp : ∀ α u, ‖P.deformationOperatorPerturbation α u‖ ≤ Kp * ‖α‖ * ‖u‖)
    (hcm : ∀ α χ, ‖P.adjointOperatorPerturbation α χ‖ ≤ Km * ‖α‖ * ‖χ‖)
    (hsob : ∀ z, B.positiveFieldCocycle.IsSmoothSection z → M.integralNormPowFour z ≤ Cs * (M.l2NormSq z + M.l2NormSq (M.localCovariantDeriv A z)) ^ 2)
    (hcov : ∀ z, B.positiveFieldCocycle.IsSmoothSection z → M.l2NormSq (M.localCovariantDeriv A z) ≤ M.l2NormSq (M.localDeformationOperator A z) + Cce * M.l2NormSq z)
    (h4 : M.integralNormPowFour (M.localDeformationOperator A v) ≤ C4) :
    M.l2NormSq (M.shiftedCompositeOperatorInverse m A fun a x => S a x - P.compositeOperatorDirectionalDeriv (M.frame a) (A a) (α a) (v a) x) ≤
      3 * (M.l2NormSq S / m ^ 2 + (Kp * Cv) ^ 2 * M.l2NormSq α / m +
        Km ^ 2 * Real.sqrt (C4 * Cs) * ((1 + Cce) / m ^ 2 + 1 / m) * M.l2NormSq α) := by
  have GA := ((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B M hP m A hm hA).2
  have vWp := positiveFieldCocycle_isOrthogonalCocycle M hP
  have CA := smoothSectionCalculus_holds M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have hχ : B.negativeFieldCocycle.IsSmoothSection fun a x => P.deformationOperatorPerturbation (α a x) (v a x) := isSmoothSection_deformationOperatorPerturbation M hP hα hv
  have hF2 : B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint A fun a x => P.deformationOperatorPerturbation (α a x) (v a x)) := isSmoothSection_localDeformationAdjoint M hP hA hχ
  have hh : B.positiveFieldCocycle.IsSmoothSection (fun a x => P.adjointOperatorPerturbation (α a x) (M.localDeformationOperator A v a x)) :=
    isSmoothSection_adjointOperatorPerturbation M hP hα (isSmoothSection_localDeformationOperator M hP hA hv)
  set F2 := M.localDeformationAdjoint A fun a x => P.deformationOperatorPerturbation (α a x) (v a x) with hF2def
  set h : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => P.adjointOperatorPerturbation (α a x) (M.localDeformationOperator A v a x) with hhdef
  have e2 : F2 + (1:ℝ) • h = fun a x => F2 a x + h a x := by funext a x; simp
  have hs2 : B.positiveFieldCocycle.IsSmoothSection (F2 + (1:ℝ) • h) := by rw [e2]; exact CA.isSmoothSection_add hF2 hh
  have hs0 : B.positiveFieldCocycle.IsSmoothSection fun a x => S a x - P.compositeOperatorDirectionalDeriv (M.frame a) (A a) (α a) (v a) x :=
    CA.isSmoothSection_sub hS (CA.isSmoothSection_add hF2 hh)
  have e : (fun a x => S a x - P.compositeOperatorDirectionalDeriv (M.frame a) (A a) (α a) (v a) x) =
      S + (-1:ℝ) • (F2 + (1:ℝ) • h) := by
    funext a x
    show S a x - (P.adjointChiralCodiffOperator (M.frame a) (A a) (fun y => P.deformationOperatorPerturbation (α a y) (v a y)) x +
      P.adjointOperatorPerturbation (α a x) (P.unperturbedDeformationOperator (M.frame a) (A a) (v a) x)) = S a x + (-1:ℝ) • (F2 a x + (1:ℝ) • h a x)
    rw [neg_one_smul, one_smul, sub_eq_add_neg]; rfl
  have hR0 := isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hs0
  have l1 := ((GA S hS).2.2.1 _ (-1) hs2).1
  have l2 := ((GA F2 hF2).2.2.1 h 1 hh).1
  rw [e, l1, l2] at hR0 ⊢
  have nR := isContinuous_norm_of_isSmoothSection vWp.norm_apply_eq hR0
  have n1 := isContinuous_norm_of_isSmoothSection vWp.norm_apply_eq (isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hS)
  have n2' := isContinuous_norm_of_isSmoothSection vWp.norm_apply_eq (isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hF2)
  have n3 := isContinuous_norm_of_isSmoothSection vWp.norm_apply_eq (isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hh)
  have hT := l2NormSq_le_three_mul_of_norm_le_add M nR n1 n2' n3 fun a x _ => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul, one_smul]
    have t1 := norm_add_le (M.shiftedCompositeOperatorInverse m A S a x) (-(M.shiftedCompositeOperatorInverse m A F2 a x + M.shiftedCompositeOperatorInverse m A h a x))
    have t2 := norm_add_le (M.shiftedCompositeOperatorInverse m A F2 a x) (M.shiftedCompositeOperatorInverse m A h a x)
    rw [norm_neg] at t1
    linarith
  have b1 : M.l2NormSq (M.shiftedCompositeOperatorInverse m A S) ≤ M.l2NormSq S / m ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith [(GA S hS).2.2.2.1]
  have bχ : M.l2NormSq (fun a x => P.deformationOperatorPerturbation (α a x) (v a x)) ≤ (Kp * Cv) ^ 2 * M.l2NormSq α := by
    refine l2NormSq_le_of_norm_le_mul M (isContinuous_norm_of_isSmoothSection (negativeFieldCocycle_isOrthogonalCocycle M hP).norm_apply_eq hχ) (isContinuous_norm_of_isSmoothSection (cotangentAdjointCocycle_isOrthogonalCocycle M hP).norm_apply_eq hα)
      (by positivity) fun a x hx => ?_
    calc ‖P.deformationOperatorPerturbation (α a x) (v a x)‖ ≤ Kp * ‖α a x‖ * ‖v a x‖ := hcp _ _
      _ ≤ Kp * ‖α a x‖ * Cv := mul_le_mul_of_nonneg_left (hvb a x hx) (by positivity)
      _ = Kp * Cv * ‖α a x‖ := by ring
  have b2 : M.l2NormSq (M.shiftedCompositeOperatorInverse m A F2) ≤ (Kp * Cv) ^ 2 * M.l2NormSq α / m := by
    rw [le_div_iff₀ hm]
    have := (GA S hS).2.2.2.2.2.1 _ hχ
    linarith
  have b3 := l2NormSq_shiftedInverse_adjointPerturbation_le M hP hm hA hα hv hKm hCs hCce hC4 hcm hsob hcov h4
  linarith

end WordValueDerivBound
