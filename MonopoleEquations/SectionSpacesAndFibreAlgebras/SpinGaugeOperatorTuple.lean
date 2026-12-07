import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev FibreAlgebraOperatorTuple (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type :=
  GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V)
def toOperatorTuple (w : FibreAlgebra r s V) : FibreAlgebraOperatorTuple r s V := (w.gaugePart, w.adjointPart, w.positivePart, w.negativePart)
def ofOperatorTuple (z : FibreAlgebraOperatorTuple r s V) : FibreAlgebra r s V := FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2
def actionOperatorTuple (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : FibreAlgebraOperatorTuple r s V := (k.2.2, InfinitesimalGaugeAlgebra.adjointAction k.2.2, P.positiveAction k, P.negativeAction k)
def conjBySpinGauge (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) : FibreAlgebra r s V :=
  ofOperatorTuple (actionOperatorTuple P k * toOperatorTuple w * actionOperatorTuple P (star k))

theorem mul_eq_ofOperatorTuple_mul (w w' : FibreAlgebra r s V) : w.mul w' = ofOperatorTuple (toOperatorTuple w * toOperatorTuple w') := rfl

variable {P : QuaternionicRepresentation r s V}
omit [FiniteDimensional ℝ V] in
theorem quaternionMul_mul_groupAction_mul (hP : P.IsQuaternionicUnitary) (p q : ℍ) (g h : GaugeAmbientAlgebra r s) :
    P.quaternionMul (p * q) * P.groupAction (g * h) = P.quaternionMul p * P.groupAction g * (P.quaternionMul q * P.groupAction h) := by
  rw [hP.quaternionMul_mul, hP.groupAction_mul, mul_assoc, mul_assoc, ← mul_assoc (P.groupAction g), hP.groupAction_commute_quaternionMul, mul_assoc]
omit [FiniteDimensional ℝ V] in
theorem actionOperatorTuple_mul (hP : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) : actionOperatorTuple P (k * k') = actionOperatorTuple P k * actionOperatorTuple P k' :=
  Prod.ext rfl (Prod.ext (InfinitesimalGaugeAlgebra.adjointAction_mul _ _) (Prod.ext (quaternionMul_mul_groupAction_mul hP _ _ _ _) (quaternionMul_mul_groupAction_mul hP _ _ _ _)))
omit [FiniteDimensional ℝ V] in
theorem actionOperatorTuple_one (hP : P.IsQuaternionicUnitary) : actionOperatorTuple P 1 = 1 := by
  have h : P.quaternionMul 1 * P.groupAction 1 = 1 := by rw [hP.quaternionMul_one, hP.groupAction_one, one_mul]
  exact Prod.ext rfl (Prod.ext InfinitesimalGaugeAlgebra.adjointAction_one (Prod.ext h h))
omit [FiniteDimensional ℝ V] in
theorem actionOperatorTuple_star_mul_self (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    actionOperatorTuple P (star k) * actionOperatorTuple P k = 1 := by rw [← actionOperatorTuple_mul hP, hk.1, actionOperatorTuple_one hP]
omit [FiniteDimensional ℝ V] in
theorem actionOperatorTuple_mul_star_self (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    actionOperatorTuple P k * actionOperatorTuple P (star k) = 1 := by rw [← actionOperatorTuple_mul hP, hk.2, actionOperatorTuple_one hP]
omit [FiniteDimensional ℝ V] in
theorem inner_quaternionMul_mul_groupAction (hP : P.IsQuaternionicUnitary) (p : ℍ) (g : GaugeAmbientAlgebra r s) (v w : V) :
    ⟪(P.quaternionMul p * P.groupAction g) v, w⟫ = ⟪v, (P.quaternionMul (star p) * P.groupAction (star g)) w⟫ := by
  rw [← hP.groupAction_commute_quaternionMul (star g)]
  simp only [mul_apply_eq_comp]
  rw [hP.inner_quaternionMul_left, hP.inner_groupAction_left]
theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) hk.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) hk.2⟩

theorem eq_of_same_adjoint {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {T S S' : W →L[ℝ] W}
    (h : ∀ v w, ⟪S v, w⟫ = ⟪v, T w⟫) (h' : ∀ v w, ⟪S' v, w⟫ = ⟪v, T w⟫) : S = S' := by
  ext v
  exact ext_inner_right ℝ fun w => by rw [h, h']

variable [Fact FibreAlgebraOperationsContinuousLinear]
theorem toOperatorTuple_ofOperatorTuple (hP : P.IsQuaternionicUnitary) (z : FibreAlgebraOperatorTuple r s V) : toOperatorTuple (ofOperatorTuple z) = z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨h1, h2, h3, h4⟩ := h z.1 z.2.1 z.2.2.1 z.2.2.2
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
theorem ofOperatorTuple_toOperatorTuple (hP : P.IsQuaternionicUnitary) (w : FibreAlgebra r s V) : ofOperatorTuple (toOperatorTuple w) = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact h w
theorem eq_of_toOperatorTuple_eq (hP : P.IsQuaternionicUnitary) {w w' : FibreAlgebra r s V} (h : toOperatorTuple w = toOperatorTuple w') : w = w' := by
  rw [← ofOperatorTuple_toOperatorTuple hP w, h, ofOperatorTuple_toOperatorTuple hP]
theorem exists_continuousLinear_toOperatorTuple (hP : P.IsQuaternionicUnitary) : ∃ L : FibreAlgebra r s V →L[ℝ] FibreAlgebraOperatorTuple r s V, ∀ w, L w = toOperatorTuple w := by
  obtain ⟨-, -, -, -, ⟨a, ha⟩, ⟨p, hp⟩, ⟨m, hm⟩, ⟨g, hg⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact ⟨g.prod (a.prod (p.prod m)), fun w =>
    Prod.ext (hg w) (Prod.ext (ha w) (Prod.ext (hp w) (hm w)))⟩
theorem exists_continuousLinearMap_ofOperatorTuple (hP : P.IsQuaternionicUnitary) : ∃ L : FibreAlgebraOperatorTuple r s V →L[ℝ] FibreAlgebra r s V, ∀ z, L z = ofOperatorTuple z := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact h
theorem toOperatorTuple_mul (hP : P.IsQuaternionicUnitary) (w w' : FibreAlgebra r s V) : toOperatorTuple (w.mul w') = toOperatorTuple w * toOperatorTuple w' := by
  rw [mul_eq_ofOperatorTuple_mul, toOperatorTuple_ofOperatorTuple hP]
theorem toOperatorTuple_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    toOperatorTuple (conjBySpinGauge P k w) = actionOperatorTuple P k * toOperatorTuple w * actionOperatorTuple P (star k) := toOperatorTuple_ofOperatorTuple hP _
theorem gaugePart_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).gaugePart = k.2.2 * w.gaugePart * star k.2.2 := congrArg (fun z => z.1) (toOperatorTuple_conjBySpinGauge hP k w)
theorem adjointPart_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).adjointPart = InfinitesimalGaugeAlgebra.adjointAction k.2.2 * w.adjointPart * InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) :=
  congrArg (fun z => z.2.1) (toOperatorTuple_conjBySpinGauge hP k w)
theorem positivePart_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).positivePart = P.positiveAction k * w.positivePart * P.positiveAction (star k) := congrArg (fun z => z.2.2.1) (toOperatorTuple_conjBySpinGauge hP k w)
theorem negativePart_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).negativePart = P.negativeAction k * w.negativePart * P.negativeAction (star k) := congrArg (fun z => z.2.2.2) (toOperatorTuple_conjBySpinGauge hP k w)

theorem gaugePart_star_and_inner_star_eq (hP : P.IsQuaternionicUnitary) (w : FibreAlgebra r s V) :
    w.star.gaugePart = star w.gaugePart ∧ (∀ ξ ζ, ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫) ∧
    (∀ v v', ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫) ∧ ∀ v v', ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact h w
theorem toOperatorTuple_star_eq_of_inner (hP : P.IsQuaternionicUnitary) {w : FibreAlgebra r s V} {z : FibreAlgebraOperatorTuple r s V} (h1 : z.1 = star w.gaugePart)
    (h2 : ∀ ξ ζ, ⟪z.2.1 ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫) (h3 : ∀ v v', ⟪z.2.2.1 v, v'⟫ = ⟪v, w.positivePart v'⟫)
    (h4 : ∀ v v', ⟪z.2.2.2 v, v'⟫ = ⟪v, w.negativePart v'⟫) : toOperatorTuple w.star = z := by
  obtain ⟨s1, s2, s3, s4⟩ := gaugePart_star_and_inner_star_eq hP w
  exact Prod.ext (s1.trans h1.symm) (Prod.ext (eq_of_same_adjoint s2 h2) (Prod.ext (eq_of_same_adjoint s3 h3) (eq_of_same_adjoint s4 h4)))
theorem toOperatorTuple_star_actionOperatorTuple (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) : toOperatorTuple (ofOperatorTuple (actionOperatorTuple P k)).star = actionOperatorTuple P (star k) := by
  have h := toOperatorTuple_ofOperatorTuple hP (actionOperatorTuple P k)
  have h1 : (ofOperatorTuple (actionOperatorTuple P k)).gaugePart = k.2.2 := congrArg (fun z => z.1) h
  have h2 : (ofOperatorTuple (actionOperatorTuple P k)).adjointPart = InfinitesimalGaugeAlgebra.adjointAction k.2.2 := congrArg (fun z => z.2.1) h
  have h3 : (ofOperatorTuple (actionOperatorTuple P k)).positivePart = P.positiveAction k := congrArg (fun z => z.2.2.1) h
  have h4 : (ofOperatorTuple (actionOperatorTuple P k)).negativePart = P.negativeAction k := congrArg (fun z => z.2.2.2) h
  refine toOperatorTuple_star_eq_of_inner hP ?_ (fun ξ ζ => ?_) (fun v w => ?_) fun v w => ?_
  · rw [h1]; rfl
  · rw [h2]; have := InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star (star k.2.2) ξ ζ; rwa [star_star] at this
  · rw [h3]; have := inner_quaternionMul_mul_groupAction hP (star k.1) (star k.2.2) v w; rwa [star_star, star_star] at this
  · rw [h4]; have := inner_quaternionMul_mul_groupAction hP (star k.2.1) (star k.2.2) v w; rwa [star_star, star_star] at this
theorem mul_mul_star_actionOperatorTuple_eq_conj (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    ((ofOperatorTuple (actionOperatorTuple P k)).mul w).mul (ofOperatorTuple (actionOperatorTuple P k)).star = conjBySpinGauge P k w := by
  rw [mul_eq_ofOperatorTuple_mul, toOperatorTuple_mul hP, toOperatorTuple_ofOperatorTuple hP, toOperatorTuple_star_actionOperatorTuple hP]; rfl

theorem conjBySpinGauge_one_of_mem_unitary (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    conjBySpinGauge P k (FibreAlgebra.mk 1 1 1 1) = FibreAlgebra.mk 1 1 1 1 := by
  change conjBySpinGauge P k (ofOperatorTuple 1) = ofOperatorTuple 1
  unfold conjBySpinGauge; rw [toOperatorTuple_ofOperatorTuple hP, mul_one, actionOperatorTuple_mul_star_self hP hk]
theorem conjBySpinGauge_mul (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w w' : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).mul (conjBySpinGauge P k w') = conjBySpinGauge P k (w.mul w') := by
  apply eq_of_toOperatorTuple_eq hP
  rw [toOperatorTuple_mul hP, toOperatorTuple_conjBySpinGauge hP, toOperatorTuple_conjBySpinGauge hP, toOperatorTuple_conjBySpinGauge hP, toOperatorTuple_mul hP]
  have := actionOperatorTuple_star_mul_self hP hk
  generalize actionOperatorTuple P k = a at *
  generalize actionOperatorTuple P (star k) = b at *
  generalize toOperatorTuple w = x
  generalize toOperatorTuple w' = y
  calc a * x * b * (a * y * b) = a * x * (b * a) * y * b := by simp only [mul_assoc]
    _ = _ := by rw [this, mul_one, mul_assoc a x y]
theorem conjBySpinGauge_star (hP : P.IsQuaternionicUnitary) (k : SpinGaugeMonoid r s) (w : FibreAlgebra r s V) :
    conjBySpinGauge P k w.star = (conjBySpinGauge P k w).star := by
  apply eq_of_toOperatorTuple_eq hP
  obtain ⟨s1, s2, s3, s4⟩ := gaugePart_star_and_inner_star_eq hP w
  refine (toOperatorTuple_star_eq_of_inner hP ?_ (fun ξ ζ => ?_) (fun v v' => ?_) fun v v' => ?_).symm
  · change (conjBySpinGauge P k w.star).gaugePart = _
    rw [gaugePart_conjBySpinGauge hP, gaugePart_conjBySpinGauge hP, s1, star_mul, star_mul, star_star, mul_assoc]
  · change ⟪(conjBySpinGauge P k w.star).adjointPart ξ, ζ⟫ = _
    rw [adjointPart_conjBySpinGauge hP, adjointPart_conjBySpinGauge hP]
    simp only [mul_apply_eq_comp]
    rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, s2, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, star_star]
  · change ⟪(conjBySpinGauge P k w.star).positivePart v, v'⟫ = _
    rw [positivePart_conjBySpinGauge hP, positivePart_conjBySpinGauge hP]
    simp only [mul_apply_eq_comp (_ * _), mul_apply_eq_comp (P.positiveAction _)]
    unfold QuaternionicRepresentation.positiveAction
    rw [inner_quaternionMul_mul_groupAction hP, s3, inner_quaternionMul_mul_groupAction hP]
    simp
  · change ⟪(conjBySpinGauge P k w.star).negativePart v, v'⟫ = _
    rw [negativePart_conjBySpinGauge hP, negativePart_conjBySpinGauge hP]
    simp only [mul_apply_eq_comp (_ * _), mul_apply_eq_comp (P.negativeAction _)]
    unfold QuaternionicRepresentation.negativeAction
    rw [inner_quaternionMul_mul_groupAction hP, s4, inner_quaternionMul_mul_groupAction hP]
    simp
end SpinGaugeOperatorTuple
end MonopoleEquations
