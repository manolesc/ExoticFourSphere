import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RotateAndReframe
variable {r s : ℕ}

theorem star_mul_self_of_norm_eq_one {h : ℍ} (hh : ‖h‖ = 1) : star h * h = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hh]; simp
theorem mul_star_self_of_norm_eq_one {h : ℍ} (hh : ‖h‖ = 1) : h * star h = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hh]; simp
theorem norm_star_of_norm_eq_one {h : ℍ} (hh : ‖h‖ = 1) : ‖star h‖ = 1 := by rw [Quaternion.norm_star, hh]

theorem fromAmbient_toAmbient (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) = 1 := by
  ext1 ξ
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, fromAmbient_toAmbient]

theorem gaugeTransform_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  refine PiLp.ext fun i => ?_
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_one]

theorem triple_mem_unitary {a b : ℍ} {c : GaugeAmbientAlgebra r s} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) :
    ((a, b, c) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · simp [Prod.ext_iff, star_mul_self_of_norm_eq_one ha, star_mul_self_of_norm_eq_one hb, Unitary.star_mul_self_of_mem hc]
  · simp [Prod.ext_iff, mul_star_self_of_norm_eq_one ha, mul_star_self_of_norm_eq_one hb, Unitary.mul_star_self_of_mem hc]

section
variable [Fact LeftRightMulIsDoubleCover]

theorem norm_leftRightMulCLM_apply {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : RealFourSpace) : ‖leftRightMulCLM a b y‖ = ‖y‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 a b ha hb).1 y

theorem leftRightMulCLM_star_apply_leftRightMulCLM {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : RealFourSpace) :
    leftRightMulCLM (star a) (star b) (leftRightMulCLM a b y) = y := by
  have H := (Fact.out : LeftRightMulIsDoubleCover).1 (star a) (star b) a b
  rw [star_mul_self_of_norm_eq_one ha, star_mul_self_of_norm_eq_one hb, (Fact.out : LeftRightMulIsDoubleCover).2.1] at H
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T y) H
  simpa using this.symm

theorem leftRightMulCLM_apply_leftRightMulCLM_star {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : RealFourSpace) :
    leftRightMulCLM a b (leftRightMulCLM (star a) (star b) y) = y := by
  have := leftRightMulCLM_star_apply_leftRightMulCLM (norm_star_of_norm_eq_one ha) (norm_star_of_norm_eq_one hb) y
  simpa using this

def leftRightMulLinearIsometryEquiv (a b : ℍ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace where
  toFun := leftRightMulCLM a b
  invFun := leftRightMulCLM (star a) (star b)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := leftRightMulCLM_star_apply_leftRightMulCLM ha hb
  right_inv := leftRightMulCLM_apply_leftRightMulCLM_star ha hb
  norm_map' := norm_leftRightMulCLM_apply ha hb

@[simp] theorem leftRightMulLinearIsometryEquiv_apply {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : RealFourSpace) : leftRightMulLinearIsometryEquiv a b ha hb y = leftRightMulCLM a b y := rfl
@[simp] theorem leftRightMulLinearIsometryEquiv_symm_apply {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (y : RealFourSpace) :
    (leftRightMulLinearIsometryEquiv a b ha hb).symm y = leftRightMulCLM (star a) (star b) y := rfl

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn (univ : Set RealFourSpace) :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_isSmoothOn (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem frameRotation_const_star (a b : ℍ) (c : GaugeAmbientAlgebra r s) :
    SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => ((star a, star b, c) : SpinGaugeMonoid r s)) = fun _ => leftRightMulCLM a b := by
  funext x; simp only [SpinGaugeMonoid.frameChange, star_star]

theorem isTransition_leftRightMul {a b : ℍ} {c : GaugeAmbientAlgebra r s} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) :
    IsTransition Frame.flat univ Frame.flat univ (leftRightMulCLM a b) (fun _ => ((star a, star b, c) : SpinGaugeMonoid r s)) := by
  have hO := frameRotation_const_star a b c
  refine ⟨?_, contDiffOn_const, fun _ _ => triple_mem_unitary (norm_star_of_norm_eq_one ha) (norm_star_of_norm_eq_one hb) hc⟩
  rw [hO]
  refine ⟨flat_isSmoothOn_univ, flat_isSmoothOn_univ, (leftRightMulCLM a b).contDiff.contDiffOn, mapsTo_univ _ _,
    fun x _ v => norm_leftRightMulCLM_apply ha hb v, fun x _ => ?_⟩
  rw [ContinuousLinearMap.fderiv]
  ext1 v; rfl

theorem pullback_leftMul_eq_transform (A : GaugePotential r s) (h : ℍ) : pullbackPotential A (leftRightMulCLM h 1) (fun _ => leftRightMulCLM h 1) =
    transitionPotential Frame.flat (leftRightMulCLM h 1) (fun _ => ((star h, star 1, 1) : SpinGaugeMonoid r s)) A := by
  rw [transitionPotential, frameRotation_const_star]
  exact (gaugeTransform_one _ _).symm

theorem gaugeTransform_const_pullbackPotential_rightMul (A : GaugePotential r s) (h : ℍ) (c : GaugeAmbientAlgebra r s) :
    gaugeTransform Frame.flat (fun _ => c) (pullbackPotential A (leftRightMulCLM 1 h) fun _ => leftRightMulCLM 1 h) =
    transitionPotential Frame.flat (leftRightMulCLM 1 h) (fun _ => ((star 1, star h, c) : SpinGaugeMonoid r s)) A := by
  rw [transitionPotential, frameRotation_const_star]; rfl

theorem gaugeTransform_apply_congr (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A B : GaugePotential r s} {x : RealFourSpace} (hx : A x = B x) :
    gaugeTransform e g A x = gaugeTransform e g B x := by simp only [gaugeTransform, hx]

end

abbrev ZeroDimensionalSpace : Type := EuclideanSpace ℝ (Fin 0)
def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroDimensionalSpace := ⟨0, fun _ => 0⟩

theorem zeroRepresentation_isQuaternionicUnitary : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := Subsingleton.elim _ _
  quaternionMul_mul _ _ := Subsingleton.elim _ _
  inner_quaternionMul_left _ _ _ := by simp [zeroRepresentation]
  contDiff_groupAction := contDiff_const
  groupAction_one := Subsingleton.elim _ _
  groupAction_mul _ _ := Subsingleton.elim _ _
  inner_groupAction_left _ _ _ := by simp [zeroRepresentation]
  groupAction_commute_quaternionMul _ _ := Subsingleton.elim _ _

theorem negativeAction_mk_star_one_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    (a : ℍ) : P.negativeAction ((star a, star 1, 1) : SpinGaugeMonoid r s) = 1 := by
  simp [QuaternionicRepresentation.negativeAction, hP.quaternionMul_one, hP.groupAction_one]

theorem positiveAction_mk_star_one_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    (a : ℍ) : P.positiveAction ((star a, star 1, 1) : SpinGaugeMonoid r s) = P.quaternionMul (star a) := by
  simp [QuaternionicRepresentation.positiveAction, hP.groupAction_one]

end RotateAndReframe
end MonopoleEquations
