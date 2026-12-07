import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section

namespace MonopoleEquations.QuaternionicActionDerivative
theorem commutator_imaginaryUnits_eq_sum_of_star_eq_neg {p : ℍ} (hp : star p = -p) (a : Fin 3) :
    imaginaryUnits a * p - p * imaginaryUnits a = ∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a • imaginaryUnits b := by
  have h0 : p.re = 0 := by
    have := congrArg (fun x : ℍ => x.re) hp
    simp at this; linarith
  fin_cases a <;> ext <;> simp [imaginaryUnits, imCoords, Fin.sum_univ_three, h0] <;> ring
theorem sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) (b c : Fin 3) :
    ∑ a, conjImMatrix p a b * conjImMatrix p a c = if b = c then 1 else 0 := by
  have h1 : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  rw [← conjImMatrix_one, ← h1, conjImMatrix_mul]
  simp [conjImMatrix_star_apply_swap]
theorem quaternionMul_sum_imaginaryUnits_apply {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (c : Fin 3 → ℝ) (y : V) : P.quaternionMul (∑ b, c b • imaginaryUnits b) y = ∑ b, c b • P.quaternionMul (imaginaryUnits b) y := by
  simp [map_sum, map_smul]
theorem hasFDerivAt_groupAction {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) g :=
  ((h.contDiff_groupAction.differentiable (by simp)) g).hasFDerivAt
theorem inner_quaternionMul_eq_inner_star {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (c : ℍ) (x w : V) : ⟪x, P.quaternionMul c w⟫ = ⟪P.quaternionMul (star c) x, w⟫ := by
  rw [h.inner_quaternionMul_left, star_star]
end MonopoleEquations.QuaternionicActionDerivative

namespace MonopoleEquations.QuaternionicRepresentation
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

namespace IsQuaternionicUnitary
variable (h : P.IsQuaternionicUnitary)
include h
theorem inner_quaternionMul_quaternionMul (a : ℍ) (v w : V) : ⟪P.quaternionMul a v, P.quaternionMul a w⟫ = ‖a‖ ^ 2 * ⟪v, w⟫ := by
  have e : star a * a = (‖a‖ ^ 2 : ℝ) • (1 : ℍ) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]; ext <;> simp [sq]
  rw [h.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← h.quaternionMul_mul, e, map_smul, h.quaternionMul_one]
  simp [real_inner_smul_right]
theorem norm_quaternionMul (a : ℍ) (v : V) : ‖P.quaternionMul a v‖ = ‖a‖ * ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, h.inner_quaternionMul_quaternionMul, real_inner_self_eq_norm_sq]
theorem inner_quaternionMul_imaginaryUnits_eq_neg (a : Fin 3) (v w : V) : ⟪P.quaternionMul (imaginaryUnits a) v, w⟫ = -⟪v, P.quaternionMul (imaginaryUnits a) w⟫ := by
  rw [h.inner_quaternionMul_left, star_imaginaryUnits]; simp [inner_neg_right]
theorem inner_groupAction_groupAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) : ⟪P.groupAction g v, P.groupAction g w⟫ = ⟪v, w⟫ := by
  rw [h.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← h.groupAction_mul, Unitary.star_mul_self_of_mem hg, h.groupAction_one]
  rfl
theorem norm_groupAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) : ‖P.groupAction g v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h.inner_groupAction_groupAction hg]
theorem groupAction_star_mul_self {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : P.groupAction (star g) * P.groupAction g = 1 := by
  rw [← h.groupAction_mul, Unitary.star_mul_self_of_mem hg, h.groupAction_one]
theorem groupAction_mul_star_self {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : P.groupAction g * P.groupAction (star g) = 1 := by
  rw [← h.groupAction_mul, Unitary.mul_star_self_of_mem hg, h.groupAction_one]
theorem fderiv_groupAction_left_mul (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.groupAction g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) = P.infinitesimalAction ξ * P.groupAction g := by
  have h1 := (QuaternionicActionDerivative.hasFDerivAt_groupAction h (1 * g)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => P.groupAction a * P.groupAction g) (Filter.Eventually.of_forall fun a => (h.groupAction_mul a g).symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.groupAction g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e
theorem fderiv_groupAction_right_mul (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.groupAction g (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = P.groupAction g * P.infinitesimalAction ξ := by
  have h1 := (QuaternionicActionDerivative.hasFDerivAt_groupAction h (g * 1)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => P.groupAction g * P.groupAction a) (Filter.Eventually.of_forall fun a => (h.groupAction_mul g a).symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)) (P.groupAction g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e
theorem inner_infinitesimalAction_eq_neg (ξ : InfinitesimalGaugeAlgebra r s) (v w : V) : ⟪P.infinitesimalAction ξ v, w⟫ = -⟪v, P.infinitesimalAction ξ w⟫ := by
  let S : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add
      map_smul' := fun c x => Prod.ext (funext fun a => by ext <;> simp) (funext fun b => by
        apply Complex.ext <;> simp) }
  have hS : ∀ x, S x = star x := fun _ => rfl
  have h1 := ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ V v)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have h2 := (((innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ V w)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    ((QuaternionicActionDerivative.hasFDerivAt_groupAction h (S 1)).comp (1 : GaugeAmbientAlgebra r s) S.hasFDerivAt))
  have h1' := h1.congr_of_eventuallyEq (f₁ := fun g => ⟪v, P.groupAction (S g) w⟫)
    (Filter.Eventually.of_forall fun g => by
      show ⟪v, P.groupAction (star g) w⟫ = ⟪w, P.groupAction g v⟫
      exact (h.inner_groupAction_left g v w).symm.trans (real_inner_comm w _))
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simp only [ContinuousLinearMap.comp_apply, hS, star_one, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra, map_neg,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply, inner_neg_right] at e
  show ⟪fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) v, w⟫ = -⟪v, fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) w⟫
  rw [real_inner_comm]; linarith
theorem infinitesimalAction_mul_quaternionMul_comm (ξ : InfinitesimalGaugeAlgebra r s) (a : ℍ) : P.infinitesimalAction ξ * P.quaternionMul a = P.quaternionMul a * P.infinitesimalAction ξ := by
  have h1 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.quaternionMul a)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)) (P.quaternionMul a)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (QuaternionicActionDerivative.hasFDerivAt_groupAction h 1)
  have h1' := h1.congr_of_eventuallyEq (f₁ := fun g => P.quaternionMul a * P.groupAction g)
    (Filter.Eventually.of_forall fun g => by simp [h.groupAction_commute_quaternionMul])
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e
end IsQuaternionicUnitary
end MonopoleEquations.QuaternionicRepresentation

namespace MonopoleEquations.QuaternionicActionDerivative
theorem infinitesimalAction_quaternionMul_apply {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (a : ℍ) (v : V) :
    P.infinitesimalAction ξ (P.quaternionMul a v) = P.quaternionMul a (P.infinitesimalAction ξ v) := by
  have := congrArg (fun L => L v) (h.infinitesimalAction_mul_quaternionMul_comm ξ a); simpa using this
end MonopoleEquations.QuaternionicActionDerivative

namespace MonopoleEquations.QuaternionicRepresentation
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

namespace IsQuaternionicUnitary
variable (h : P.IsQuaternionicUnitary)
include h
theorem groupAction_mul_infinitesimalAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.groupAction g * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) * P.groupAction g := by
  rw [← h.fderiv_groupAction_right_mul, ← h.fderiv_groupAction_left_mul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, mul_assoc,
    Unitary.star_mul_self_of_mem hg, mul_one]
theorem infinitesimalAction_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η) = P.infinitesimalAction ξ * P.infinitesimalAction η - P.infinitesimalAction η * P.infinitesimalAction ξ := by
  have hu : ∀ t : ℝ, NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∈ unitary (GaugeAmbientAlgebra r s) := fun t => by
    rw [← map_smul]; exact exp_toGaugeAlgebra_mem_unitary _
  have hγ : ∀ t : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t :=
    fun t => hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t
  have hA : HasDerivAt (fun u : ℝ => P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
      (fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    ((QuaternionicActionDerivative.hasFDerivAt_groupAction h _).comp_hasDerivAt (0 : ℝ) (hγ 0)).congr_deriv (by simp)
  have e := InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul (1 : GaugeAmbientAlgebra r s) ξ
  rw [mul_one, InfinitesimalGaugeAlgebra.adjointAction_one, mul_one] at e
  have hAd : HasDerivAt (fun u : ℝ => InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) (InfinitesimalGaugeAlgebra.bracket ξ) 0 := by
    have hd : HasFDerivAt (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
        (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))) (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) :=
      ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp)) _).hasFDerivAt
    refine (hd.comp_hasDerivAt (0 : ℝ) (hγ 0)).congr_deriv ?_
    simp [e]
  have hF : HasDerivAt (fun u : ℝ => P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) * P.infinitesimalAction η)
      (fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * P.infinitesimalAction η) 0 :=
    (hA.mul (hasDerivAt_const (0 : ℝ) (P.infinitesimalAction η))).congr_deriv (by simp)
  have hR : HasDerivAt (fun u : ℝ => P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) η))
      (P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η)) 0 :=
    (((P.infinitesimalAction).comp (ContinuousLinearMap.apply ℝ (InfinitesimalGaugeAlgebra r s) η)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hAd).congr_deriv
      (by simp)
  have hG : HasDerivAt (fun u : ℝ => P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) η) *
      P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
      (P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η) + P.infinitesimalAction η * fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    (hR.mul hA).congr_deriv (by simp [h.groupAction_one, InfinitesimalGaugeAlgebra.adjointAction_one])
  have hFG : (fun u : ℝ => P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) * P.infinitesimalAction η) =
      fun u => P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) η) * P.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) :=
    funext fun u => h.groupAction_mul_infinitesimalAction (hu u) η
  rw [hFG] at hF
  have e2 := hF.unique hG
  show P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η) = fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * P.infinitesimalAction η - P.infinitesimalAction η * fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)
  rw [e2]; abel
theorem groupAction_exp [FiniteDimensional ℝ V] (ξ : InfinitesimalGaugeAlgebra r s) :
    P.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) = NormedSpace.exp (P.infinitesimalAction ξ) := by
  let H : ℝ → V →L[ℝ] V := fun t => P.groupAction (NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) * NormedSpace.exp (t • -P.infinitesimalAction ξ)
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (QuaternionicActionDerivative.hasFDerivAt_groupAction h _).comp_hasDerivAt t (hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t)
    have h2 := h1.mul (hasDerivAt_exp_smul_const' (-P.infinitesimalAction ξ) t)
    refine h2.congr_deriv ?_
    rw [Function.comp_apply, h.fderiv_groupAction_right_mul]
    simp [mul_assoc]
  have hc := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) (fun t => (hH t).deriv) 1 0
  simp only [H, one_smul, zero_smul, NormedSpace.exp_zero, h.groupAction_one, mul_one] at hc
  have e1 : NormedSpace.exp (-P.infinitesimalAction ξ) * NormedSpace.exp (P.infinitesimalAction ξ) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl (P.infinitesimalAction ξ)).neg_left)
      ((NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)).symm ▸ edist_lt_top _ _),
      neg_add_cancel, NormedSpace.exp_zero]
  calc P.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      = P.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) * NormedSpace.exp (-P.infinitesimalAction ξ) * NormedSpace.exp (P.infinitesimalAction ξ) := by
        rw [mul_assoc, e1, mul_one]
    _ = NormedSpace.exp (P.infinitesimalAction ξ) := by rw [hc, one_mul]
theorem polarizedMomentMap_comm (a : Fin 3) (v w : V) : P.polarizedMomentMap a v w = P.polarizedMomentMap a w v := by
  refine ext_inner_right ℝ fun ξ => ?_
  rw [inner_polarizedMomentMap, inner_polarizedMomentMap, h.inner_quaternionMul_imaginaryUnits_eq_neg, h.inner_infinitesimalAction_eq_neg, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, neg_neg, real_inner_comm]
theorem polarizedMomentMap_groupAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (P.groupAction g v) (P.groupAction g w) = InfinitesimalGaugeAlgebra.adjointAction g (P.polarizedMomentMap a v w) := by
  refine ext_inner_right ℝ fun ξ => ?_
  have hAd : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  have e1 : P.infinitesimalAction ξ (P.groupAction g v) = P.groupAction g (P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) v) := by
    have := congrArg (fun L => L v) (h.groupAction_mul_infinitesimalAction hg (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ))
    rw [hAd] at this; exact this.symm
  have e2 : ∀ y, P.quaternionMul (imaginaryUnits a) (P.groupAction g y) = P.groupAction g (P.quaternionMul (imaginaryUnits a) y) := fun y =>
    (congrArg (fun L => L y) (h.groupAction_commute_quaternionMul g (imaginaryUnits a))).symm
  rw [inner_polarizedMomentMap, e1, e2, h.inner_groupAction_groupAction hg, ← inner_polarizedMomentMap, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
theorem polarizedMomentMap_infinitesimalAction (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (P.infinitesimalAction ξ v) w + P.polarizedMomentMap a v (P.infinitesimalAction ξ w) = InfinitesimalGaugeAlgebra.bracket ξ (P.polarizedMomentMap a v w) := by
  refine ext_inner_right ℝ fun ζ => ?_
  have k1 : ⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ζ v), P.infinitesimalAction ξ w⟫ = -⟪P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ξ (P.infinitesimalAction ζ v)), w⟫ := by
    have := h.inner_infinitesimalAction_eq_neg ξ (P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction ζ v)) w; rw [QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h] at this; linarith
  have k2 : ⟪InfinitesimalGaugeAlgebra.bracket ξ (P.polarizedMomentMap a v w), ζ⟫ = ⟪P.polarizedMomentMap a v w, InfinitesimalGaugeAlgebra.bracket ζ ξ⟫ := by
    rw [InfinitesimalGaugeAlgebra.bracket_anticomm ξ, inner_neg_left, InfinitesimalGaugeAlgebra.inner_bracket_eq_inner_bracket, InfinitesimalGaugeAlgebra.bracket_anticomm ξ ζ, inner_neg_right, neg_neg]
  rw [inner_add_left, k2, inner_polarizedMomentMap, inner_polarizedMomentMap, inner_polarizedMomentMap, k1, h.infinitesimalAction_bracket]
  simp [sub_eq_add_neg, ContinuousLinearMap.mul_apply, inner_add_left, inner_neg_left]
theorem polarizedMomentMap_quaternionMul (p : ℍ) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (P.quaternionMul p v) (P.quaternionMul p w) = ∑ b, conjImMatrix p a b • P.polarizedMomentMap b v w := by
  refine ext_inner_right ℝ fun ξ => ?_
  have e : star p * imaginaryUnits a * p = ∑ b, conjImMatrix p a b • imaginaryUnits b := by
    have := mul_imaginaryUnits_mul_star (star p) a
    rw [star_star] at this; rw [this]; simp [conjImMatrix_star_apply_swap]
  have e2 : ∀ y, P.quaternionMul (star p) (P.quaternionMul (imaginaryUnits a) (P.quaternionMul p y)) = P.quaternionMul (∑ b, conjImMatrix p a b • imaginaryUnits b) y := fun y => by
    rw [← e, h.quaternionMul_mul, h.quaternionMul_mul]; rfl
  rw [inner_polarizedMomentMap, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, QuaternionicActionDerivative.inner_quaternionMul_eq_inner_star h p, e2, QuaternionicActionDerivative.quaternionMul_sum_imaginaryUnits_apply]
  simp only [sum_inner, real_inner_smul_left, inner_polarizedMomentMap]
theorem polarizedMomentMap_quaternionMul_add_of_star_eq_neg {p : ℍ} (hp : star p = -p) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (P.quaternionMul p v) w + P.polarizedMomentMap a v (P.quaternionMul p w) = ∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a • P.polarizedMomentMap b v w := by
  refine ext_inner_right ℝ fun ξ => ?_
  have k : ∀ y, P.quaternionMul (imaginaryUnits a) (P.quaternionMul p y) + P.quaternionMul (star p) (P.quaternionMul (imaginaryUnits a) y) =
      P.quaternionMul (∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a • imaginaryUnits b) y := fun y => by
    rw [← QuaternionicActionDerivative.commutator_imaginaryUnits_eq_sum_of_star_eq_neg hp a, hp]
    simp [h.quaternionMul_mul, map_sub, sub_eq_add_neg]
  rw [inner_add_left, inner_polarizedMomentMap, inner_polarizedMomentMap, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, QuaternionicActionDerivative.inner_quaternionMul_eq_inner_star h p, ← inner_add_left, k, QuaternionicActionDerivative.quaternionMul_sum_imaginaryUnits_apply]
  simp only [sum_inner, real_inner_smul_left, inner_polarizedMomentMap]
theorem weightedMomentMapNormSq_groupAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (t : GaugeFactor r s → ℝ) (v : V) :
    P.weightedMomentMapNormSq t (P.groupAction g v) = P.weightedMomentMapNormSq t v := by
  rw [weightedMomentMapNormSq_eq_sum_inner, weightedMomentMapNormSq_eq_sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [QuaternionicRepresentation.momentMap, h.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hg]
theorem weightedMomentMapNormSq_quaternionMul {p : ℍ} (hp : ‖p‖ = 1) (t : GaugeFactor r s → ℝ) (v : V) : P.weightedMomentMapNormSq t (P.quaternionMul p v) = P.weightedMomentMapNormSq t v := by
  have hm : ∀ a, P.momentMap (P.quaternionMul p v) a = ∑ b, conjImMatrix p a b • P.momentMap v b := fun a => h.polarizedMomentMap_quaternionMul p a v v
  have o00 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 0 0
  rw [Fin.sum_univ_three, if_pos rfl] at o00
  have o01 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 0 1
  rw [Fin.sum_univ_three, if_neg (by decide)] at o01
  have o02 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 0 2
  rw [Fin.sum_univ_three, if_neg (by decide)] at o02
  have o10 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 1 0
  rw [Fin.sum_univ_three, if_neg (by decide)] at o10
  have o11 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 1 1
  rw [Fin.sum_univ_three, if_pos rfl] at o11
  have o12 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 1 2
  rw [Fin.sum_univ_three, if_neg (by decide)] at o12
  have o20 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 2 0
  rw [Fin.sum_univ_three, if_neg (by decide)] at o20
  have o21 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 2 1
  rw [Fin.sum_univ_three, if_neg (by decide)] at o21
  have o22 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp 2 2
  rw [Fin.sum_univ_three, if_pos rfl] at o22
  rw [weightedMomentMapNormSq_eq_sum_inner, weightedMomentMapNormSq_eq_sum_inner]
  simp only [hm, Fin.sum_univ_three, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 0), P.momentMap v 0⟫ * o00 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 0), P.momentMap v 1⟫ * o01 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 0), P.momentMap v 2⟫ * o02 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 1), P.momentMap v 0⟫ * o10 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 1), P.momentMap v 1⟫ * o11 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 1), P.momentMap v 2⟫ * o12 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 2), P.momentMap v 0⟫ * o20 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 2), P.momentMap v 1⟫ * o21 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v 2), P.momentMap v 2⟫ * o22
theorem groupAction_mul_imQuaternionTensorAction {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) :
    P.groupAction g * P.imQuaternionTensorAction η = P.imQuaternionTensorAction (fun a => InfinitesimalGaugeAlgebra.adjointAction g (η a)) * P.groupAction g := by
  simp only [QuaternionicRepresentation.imQuaternionTensorAction, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc P.groupAction g * (P.quaternionMul (imaginaryUnits a) * P.infinitesimalAction (η a)) = P.quaternionMul (imaginaryUnits a) * (P.groupAction g * P.infinitesimalAction (η a)) := by
        rw [← mul_assoc (P.groupAction g), h.groupAction_commute_quaternionMul, mul_assoc]
    _ = P.quaternionMul (imaginaryUnits a) * P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g (η a)) * P.groupAction g := by rw [h.groupAction_mul_infinitesimalAction hg, mul_assoc]
end IsQuaternionicUnitary
end MonopoleEquations.QuaternionicRepresentation
