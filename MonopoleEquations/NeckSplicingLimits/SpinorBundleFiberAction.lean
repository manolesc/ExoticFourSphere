import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped ContDiff RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace FiberAction
open MatrixRepresentationCriterion
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem contDiff_orthogonalSumMk {f : E → W} {g : E → W'} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (orthogonalSumMk (f x) (g x) : OrthogonalSum W W') :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp (hf.prodMk hg)

theorem contDiff_selfDualTensorMap {p : E → ℍ} {κ : E → W →L[ℝ] W'} (hp : ContDiff ℝ ∞ p) (hκ : ContDiff ℝ ∞ κ)
    (w : SelfDualTensor W) : ContDiff ℝ ∞ fun x => selfDualTensorMap (p x) (κ x) w := by
  rw [contDiff_piLp 2]
  intro a
  have e : (fun x => selfDualTensorMap (p x) (κ x) w a) = fun x => ∑ b, conjImMatrix (p x) a b • κ x (w b) := by
    funext x
    simp [selfDualTensorMap]
  rw [e]
  exact ContDiff.sum fun b _ => (contDiff_conjImMatrix hp a b).smul (hκ.clm_apply contDiff_const)

theorem contDiff_leftRightMulCLM {p q : E → ℍ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (v : RealFourSpace) :
    ContDiff ℝ ∞ fun x => leftRightMulCLM (p x) (q x) v := by
  rw [contDiff_piLp 2]
  intro m
  have e : (fun x => leftRightMulCLM (p x) (q x) v m) = fun x => ∑ n, leftRightMulMatrix (p x) (q x) m n * v n := by
    funext x
    simp [leftRightMulCLM]
  rw [e]
  exact ContDiff.sum fun n _ => (contDiff_leftRightMulMatrix hp hq m n).mul contDiff_const

theorem contDiff_cotangentTensorMap {O : E → RealFourSpace →L[ℝ] RealFourSpace} {κ : E → W →L[ℝ] W'}
    (hO : ∀ v, ContDiff ℝ ∞ fun x => O x v) (hκ : ContDiff ℝ ∞ κ) (w : CotangentTensor W) :
    ContDiff ℝ ∞ fun x => pullbackTensorMap (O x) (κ x) w := by
  rw [contDiff_piLp 2]
  intro i
  have e : (fun x => pullbackTensorMap (O x) (κ x) w i) =
      fun x => ∑ j, O x (EuclideanSpace.single i 1) j • κ x (w j) := by
    funext x
    simp [pullbackTensorMap]
  rw [e]
  refine ContDiff.sum fun j _ => ContDiff.smul ?_ (hκ.clm_apply contDiff_const)
  exact ((contDiff_piLp 2).1 (hO _)) j
end

theorem cotangentTensorMap_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : W →L[ℝ] W) = 1 := by
  ext w i
  simp [pullbackTensorMap]

theorem inner_map_map_of_forall_norm_map_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (f : W →L[ℝ] W)
    (h : ∀ v, ‖f v‖ = ‖v‖) (u v : W) : ⟪f u, f v⟫ = ⟪u, v⟫ :=
  (⟨f.toLinearMap, h⟩ : W →ₗᵢ[ℝ] W).inner_map_map u v

theorem inner_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (a c : W) (b d : W') :
    ⟪(orthogonalSumMk a b : OrthogonalSum W W'), orthogonalSumMk c d⟫ = ⟪a, c⟫ + ⟪b, d⟫ := by
  simp [orthogonalSumMk, WithLp.prod_inner_apply]

section
variable (P : QuaternionicRepresentation r s V)

theorem domainFiberAction_apply (k : SpinGaugeMonoid r s) (u : DeformationDomainFiber r s V) : P.domainFiberAction k u =
    orthogonalSumMk (P.positiveAction k u.fst) (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction k.2.2 u.snd.fst) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.snd.snd)) := rfl
theorem targetFiberAction_apply (k : SpinGaugeMonoid r s) (χ : DeformationTargetFiber r s V) : P.targetFiberAction k χ =
    orthogonalSumMk (P.negativeAction k χ.fst) (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) χ.snd) := rfl

theorem contDiff_positiveAction (hP : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ P.positiveAction := by
  have h3 : ContDiff ℝ ∞ fun k : SpinGaugeMonoid r s => P.groupAction k.2.2 :=
    hP.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd)
  exact ((P.quaternionMul.contDiff.comp contDiff_fst).clm_comp h3 :
    ContDiff ℝ ∞ fun k : SpinGaugeMonoid r s => (P.quaternionMul k.1).comp (P.groupAction k.2.2))
theorem contDiff_negativeAction (hP : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ P.negativeAction := by
  have h3 : ContDiff ℝ ∞ fun k : SpinGaugeMonoid r s => P.groupAction k.2.2 :=
    hP.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd)
  exact ((P.quaternionMul.contDiff.comp (contDiff_fst.comp contDiff_snd)).clm_comp h3 :
    ContDiff ℝ ∞ fun k : SpinGaugeMonoid r s => (P.quaternionMul k.2.1).comp (P.groupAction k.2.2))

theorem contDiff_adjointAction_gaugeComponent : ContDiff ℝ ∞ fun k : SpinGaugeMonoid r s => InfinitesimalGaugeAlgebra.adjointAction k.2.2 :=
  InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp (contDiff_snd.comp contDiff_snd)

theorem contDiff_domainFiberAction [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ P.domainFiberAction := by
  rw [contDiff_clm_apply_iff]
  intro u
  exact contDiff_orthogonalSumMk ((contDiff_positiveAction P hP).clm_apply contDiff_const)
    (contDiff_orthogonalSumMk (contDiff_adjointAction_gaugeComponent.clm_apply contDiff_const) (contDiff_selfDualTensorMap contDiff_fst contDiff_adjointAction_gaugeComponent _))

theorem contDiff_targetFiberAction [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ P.targetFiberAction := by
  rw [contDiff_clm_apply_iff]
  intro χ
  exact contDiff_orthogonalSumMk ((contDiff_negativeAction P hP).clm_apply contDiff_const)
    (contDiff_cotangentTensorMap (contDiff_leftRightMulCLM (contDiff_star contDiff_fst) (contDiff_star (contDiff_fst.comp contDiff_snd))) contDiff_adjointAction_gaugeComponent _)

theorem domainFiberAction_one (hC : TransitionGroupoidLaws) (hE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) : P.domainFiberAction 1 = 1 := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [domainFiberAction_apply]
  have h1 := (hC.action_mul hP).1
  have h2 : selfDualTensorMap (1 : ℍ) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = 1 :=
    (hE.selfDualTensorMap_comp (1 : ℍ) 1 (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)).2.1
  simp only [Prod.snd_one, Prod.fst_one, InfinitesimalGaugeAlgebra.adjointAction_one, h1, h2]
  rfl

theorem targetFiberAction_one (hC : TransitionGroupoidLaws) (hA : LeftRightMulIsDoubleCover) (hP : P.IsQuaternionicUnitary) : P.targetFiberAction 1 = 1 := by
  refine ContinuousLinearMap.ext fun χ => ?_
  rw [targetFiberAction_apply]
  have h1 := (hC.action_mul hP).2.1
  simp only [Prod.snd_one, Prod.fst_one, InfinitesimalGaugeAlgebra.adjointAction_one, h1, star_one, hA.2.1, cotangentTensorMap_one]
  rfl

theorem domainFiberAction_mul (hC : TransitionGroupoidLaws) (hE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) :
    P.domainFiberAction (k * k') = P.domainFiberAction k * P.domainFiberAction k' := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [show (P.domainFiberAction k * P.domainFiberAction k') u = P.domainFiberAction k (P.domainFiberAction k' u) from rfl, domainFiberAction_apply, domainFiberAction_apply,
    domainFiberAction_apply]
  have h1 := ((hC.action_mul hP).2.2 k k').1
  have h2 := (hE.selfDualTensorMap_comp k.1 k'.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)).1
  have h3 : selfDualTensorMap (k.1 * k'.1) (InfinitesimalGaugeAlgebra.adjointAction k.2.2 * InfinitesimalGaugeAlgebra.adjointAction k'.2.2) = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L
      selfDualTensorMap k'.1 (InfinitesimalGaugeAlgebra.adjointAction k'.2.2) := h2.symm
  simp only [Prod.snd_mul, Prod.fst_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, h1, h3]
  rfl

theorem targetFiberAction_mul (hC : TransitionGroupoidLaws) (hA : LeftRightMulIsDoubleCover) (hI : LocalIsometryNaturality) (hP : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) :
    P.targetFiberAction (k * k') = P.targetFiberAction k * P.targetFiberAction k' := by
  refine ContinuousLinearMap.ext fun χ => ?_
  rw [show (P.targetFiberAction k * P.targetFiberAction k') χ = P.targetFiberAction k (P.targetFiberAction k' χ) from rfl, targetFiberAction_apply, targetFiberAction_apply,
    targetFiberAction_apply]
  have h1 := ((hC.action_mul hP).2.2 k k').2
  have h2 := (hI.cotangentTensorMap_comp (leftRightMulCLM (star k.1) (star k.2.1)) (leftRightMulCLM (star k'.1) (star k'.2.1))
    (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)).1
  have h3 : pullbackTensorMap (leftRightMulCLM (star k'.1 * star k.1) (star k'.2.1 * star k.2.1))
      (InfinitesimalGaugeAlgebra.adjointAction k.2.2 * InfinitesimalGaugeAlgebra.adjointAction k'.2.2) = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L
      pullbackTensorMap (leftRightMulCLM (star k'.1) (star k'.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2) := by
    rw [h2, hA.1]; rfl
  simp only [Prod.snd_mul, Prod.fst_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, h1, star_mul, h3]
  rfl
end

theorem fiberActionProperties_of_transition [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LocalIsometryNaturality] : FiberActionProperties := by
  intro r s V _ _ _ P τ hP
  have hA : LeftRightMulIsDoubleCover := Fact.out
  have hE : FieldEquationTransitionCovariance := Fact.out
  have hC : TransitionGroupoidLaws := Fact.out
  have hI : LocalIsometryNaturality := Fact.out
  refine ⟨domainFiberAction_one P hC hE hP, targetFiberAction_one P hC hA hP, contDiff_domainFiberAction P hP, contDiff_targetFiberAction P hP,
    InfinitesimalGaugeAlgebra.contDiff_adjointAction, ?_, ?_, fun k k' => ⟨domainFiberAction_mul P hC hE hP k k', targetFiberAction_mul P hC hA hI hP k k'⟩, ?_⟩
  · intro g u
    have h1 := hP.quaternionMul_one
    rw [domainFiberAction_apply]
    simp only [QuaternionicRepresentation.positiveGaugeAction, QuaternionicRepresentation.positiveAction, h1, one_mul]
  · intro g χ
    have h1 := hP.quaternionMul_one
    rw [targetFiberAction_apply]
    have h2 : leftRightMulCLM 1 1 = ContinuousLinearMap.id ℝ RealFourSpace := hA.2.1
    simp only [QuaternionicRepresentation.negativeGaugeAction, QuaternionicRepresentation.negativeAction, h1, one_mul, star_one, h2]
  · intro k hk
    obtain ⟨n1, n2, n3, n4, n5, -, -, -⟩ := hE.norm_action_of_mem_unitary hP hk
    have nS : ∀ w, ‖selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w‖ = ‖w‖ :=
      (hE.selfDualTensorMap_comp k.1 k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)).2.2.2 n4 n3
    have nO : ∀ v, ‖leftRightMulCLM (star k.1) (star k.2.1) v‖ = ‖v‖ :=
      (hA.2.2.1 (star k.1) (star k.2.1) (by rw [norm_star, n4]) (by rw [norm_star, n5])).1
    have nT := (hI.norm_cotangentTensorMap nO n3).1
    have iS : ∀ u v : DeformationDomainFiber r s V, ⟪(P.domainFiberAction k u).snd, (P.domainFiberAction k v).snd⟫ = ⟪u.snd, v.snd⟫ := by
      intro u v
      rw [domainFiberAction_apply, domainFiberAction_apply]
      show ⟪orthogonalSumMk _ _, orthogonalSumMk _ _⟫ = _
      rw [inner_orthogonalSumMk, inner_map_map_of_forall_norm_map_eq _ n3, inner_map_map_of_forall_norm_map_eq _ nS]
      simp [WithLp.prod_inner_apply]
    have iF : ∀ u v : DeformationDomainFiber r s V, ⟪(P.domainFiberAction k u).fst, (P.domainFiberAction k v).fst⟫ = ⟪u.fst, v.fst⟫ :=
      fun u v => inner_map_map_of_forall_norm_map_eq _ n1 _ _
    refine ⟨fun u v => ?_, fun u v => ?_, iF, iS⟩
    · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      exact congrArg₂ (· + ·) (iF u v) (iS u v)
    · rw [targetFiberAction_apply, targetFiberAction_apply, inner_orthogonalSumMk, inner_map_map_of_forall_norm_map_eq _ n2, inner_map_map_of_forall_norm_map_eq _ nT,
        WithLp.prod_inner_apply]
      rfl
end FiberAction

theorem fiberActionProperties [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LocalIsometryNaturality] : FiberActionProperties :=
  FiberAction.fiberActionProperties_of_transition
instance instFactSpinorBundleAction
    [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LocalIsometryNaturality] : Fact FiberActionProperties := ⟨fiberActionProperties⟩

end MonopoleEquations
