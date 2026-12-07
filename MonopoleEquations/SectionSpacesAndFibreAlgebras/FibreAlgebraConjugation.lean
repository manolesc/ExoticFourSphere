import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraPartsCalculus
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary)
include hW hP

theorem adjointPart_star_mk (k : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) (ha : a = InfinitesimalGaugeAlgebra.adjointAction k) :
    (FibreAlgebra.mk k a p m : FibreAlgebra r s V).star.adjointPart = InfinitesimalGaugeAlgebra.adjointAction (star k) := by
  ext1 ξ
  refine ext_inner_right ℝ fun ζ => ?_
  rw [inner_adjointPart_star hW hP, adjointPart_mk hW hP, ha, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, star_star]

theorem positivePart_star_mk (k : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (k1 : ℍ) (m : V →L[ℝ] V) :
    (FibreAlgebra.mk k a (P.quaternionMul k1 * P.groupAction k) m : FibreAlgebra r s V).star.positivePart = P.groupAction (star k) * P.quaternionMul (star k1) := by
  ext1 v
  refine ext_inner_right ℝ fun v' => ?_
  rw [inner_positivePart_star hW hP, positivePart_mk hW hP, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    hP.inner_groupAction_left, hP.inner_quaternionMul_left, star_star]
  rw [star_star]

theorem negativePart_star_mk (k : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p : V →L[ℝ] V) (k1 : ℍ) :
    (FibreAlgebra.mk k a p (P.quaternionMul k1 * P.groupAction k) : FibreAlgebra r s V).star.negativePart = P.groupAction (star k) * P.quaternionMul (star k1) := by
  ext1 v
  refine ext_inner_right ℝ fun v' => ?_
  rw [inner_negativePart_star hW hP, negativePart_mk hW hP, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    hP.inner_groupAction_left, hP.inner_quaternionMul_left, star_star, star_star]

theorem quaternionMul_groupAction_conj_eq {k1 : ℍ} (hk1 : k1 * star k1 = 1) {kg ga gb : GaugeAmbientAlgebra r s} (hg : kg * gb * star kg = ga) :
    P.quaternionMul k1 * P.groupAction kg * P.groupAction gb * (P.groupAction (star kg) * P.quaternionMul (star k1)) = P.groupAction ga := by
  calc P.quaternionMul k1 * P.groupAction kg * P.groupAction gb * (P.groupAction (star kg) * P.quaternionMul (star k1))
      = P.quaternionMul k1 * (P.groupAction kg * P.groupAction gb * P.groupAction (star kg)) * P.quaternionMul (star k1) := by
        simp only [mul_assoc]
    _ = P.quaternionMul k1 * P.groupAction ga * P.quaternionMul (star k1) := by rw [← hP.groupAction_mul, ← hP.groupAction_mul, hg]
    _ = P.quaternionMul k1 * P.quaternionMul (star k1) * P.groupAction ga := by rw [mul_assoc, hP.groupAction_commute_quaternionMul, ← mul_assoc]
    _ = P.groupAction ga := by rw [← hP.quaternionMul_mul, hk1, hP.quaternionMul_one, one_mul]

theorem mul_gaugeToFibreAlgebra_mul_star (k : SpinGaugeMonoid r s) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (ga gb : GaugeAmbientAlgebra r s)
    (hc : ga * k.2.2 = k.2.2 * gb) :
    ((FibreAlgebra.mk k.2.2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.positiveAction k) (P.negativeAction k) : FibreAlgebra r s V).mul (P.gaugeToFibreAlgebra gb)).mul
      (FibreAlgebra.mk k.2.2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.positiveAction k) (P.negativeAction k) : FibreAlgebra r s V).star = P.gaugeToFibreAlgebra ga := by
  have hk' : k * star k = 1 := Unitary.mul_star_self_of_mem hk
  have h1 : k.1 * star k.1 = 1 := by
    have := congrArg Prod.fst hk'; simpa using this
  have h2 : k.2.1 * star k.2.1 = 1 := by
    have := congrArg (fun z => z.2.1) hk'; simpa using this
  have h3 : k.2.2 * star k.2.2 = 1 := by
    have := congrArg (fun z => z.2.2) hk'; simpa using this
  have hg : k.2.2 * gb * star k.2.2 = ga := by rw [← hc, mul_assoc, h3, mul_one]
  apply fibreAlgebra_ext hW hP
  · rw [gaugePart_mul hW hP, gaugePart_mul hW hP, gaugePart_star hW hP, gaugePart_mk hW hP, gaugePart_gaugeToFibreAlgebra hW hP, gaugePart_gaugeToFibreAlgebra hW hP, hg]
  · rw [adjointPart_mul hW hP, adjointPart_mul hW hP, adjointPart_star_mk hW hP _ _ _ _ rfl, adjointPart_mk hW hP, adjointPart_gaugeToFibreAlgebra hW hP,
      adjointPart_gaugeToFibreAlgebra hW hP, ← InfinitesimalGaugeAlgebra.adjointAction_mul, ← InfinitesimalGaugeAlgebra.adjointAction_mul, hg]
  · rw [positivePart_mul hW hP, positivePart_mul hW hP, positivePart_mk hW hP, positivePart_gaugeToFibreAlgebra hW hP, positivePart_gaugeToFibreAlgebra hW hP]
    have : (FibreAlgebra.mk k.2.2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.positiveAction k) (P.negativeAction k) : FibreAlgebra r s V).star.positivePart =
        P.groupAction (star k.2.2) * P.quaternionMul (star k.1) := positivePart_star_mk hW hP _ _ _ _
    rw [this]
    exact quaternionMul_groupAction_conj_eq hW hP h1 hg
  · rw [negativePart_mul hW hP, negativePart_mul hW hP, negativePart_mk hW hP, negativePart_gaugeToFibreAlgebra hW hP, negativePart_gaugeToFibreAlgebra hW hP]
    have : (FibreAlgebra.mk k.2.2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.positiveAction k) (P.negativeAction k) : FibreAlgebra r s V).star.negativePart =
        P.groupAction (star k.2.2) * P.quaternionMul (star k.2.1) := negativePart_star_mk hW hP _ _ _ _
    rw [this]
    exact quaternionMul_groupAction_conj_eq hW hP h2 hg

end
end ConfigurationCorrespondence
end MonopoleEquations
