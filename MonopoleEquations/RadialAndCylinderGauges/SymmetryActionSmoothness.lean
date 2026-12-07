import MonopoleEquations.RadialAndCylinderGauges.TorusExponentialPlaneRotation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

open QuaternionStarNorm MatrixRepresentationCriterion

theorem contDiff_compContinuousLinearMap {D W W' X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {F : D → ContinuousMultilinearMap ℝ (fun _ : Fin n => W') X} {B : D → (W →L[ℝ] W')}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun x => (F x).compContinuousLinearMap (fun _ => B x) := by
  have h1 : ContDiff ℝ ∞ fun x => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin n => W) (fun _ => W') X (fun _ => B x) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => hB)
  exact h1.clm_apply hF

theorem contDiff_positiveAction : ContDiff ℝ ∞ fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.positiveAction k :=
  (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp contDiff_fst).mul (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))

theorem contDiff_negativeAction : ContDiff ℝ ∞ fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.negativeAction k :=
  (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
    (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))

theorem contDiff_star_spinGaugeMonoid : ContDiff ℝ ∞ fun k : SpinGaugeMonoid 2 2 => star k := by
  have h : (fun k : SpinGaugeMonoid 2 2 => star k) = fun k => (star k.1, star k.2.1, QuaternionStarNorm.starContinuousLinearMap k.2.2) := rfl
  rw [h]
  exact (contDiff_star contDiff_fst).prodMk ((contDiff_star (contDiff_fst.comp contDiff_snd)).prodMk
    (QuaternionStarNorm.starContinuousLinearMap.contDiff.comp (contDiff_snd.comp contDiff_snd)))

theorem contDiff_adjointAction : ContDiff ℝ ∞ fun k : SpinGaugeMonoid 2 2 => InfinitesimalGaugeAlgebra.adjointAction k.2.2 :=
  InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp (contDiff_snd.comp contDiff_snd)

theorem contDiff_fieldSymmetryAction : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  have h : (fun k : SpinGaugeMonoid 2 2 => fieldSymmetryAction k v) = fun k => (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm
      (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst, bifundamentalDoubletFirstRep.positiveAction k v.snd) := rfl
  rw [h]
  refine (ContinuousLinearEquiv.contDiff _).comp (ContDiff.prodMk ?_ (contDiff_positiveAction.clm_apply contDiff_const))
  refine (contDiff_piLp 2).2 fun i => ?_
  simp only [cotangentTensorMap_leftRightMulCLM_apply]
  exact ContDiff.sum fun j _ => (contDiff_leftRightMulMatrix (contDiff_star contDiff_fst) (contDiff_star (contDiff_fst.comp contDiff_snd)) j i).smul
    (contDiff_adjointAction.clm_apply contDiff_const)

theorem contDiff_equationSymmetryAction : ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  refine contDiff_clm_apply_iff.2 fun y => ?_
  have h : (fun k : SpinGaugeMonoid 2 2 => equationSymmetryAction k y) = fun k => (WithLp.prodContinuousLinearEquiv 2 ℝ (SelfDualTensor GaugeAlgebra) MatterSpace).symm
      (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) y.fst, bifundamentalDoubletFirstRep.negativeAction k y.snd) := rfl
  rw [h]
  refine (ContinuousLinearEquiv.contDiff _).comp (ContDiff.prodMk ?_ (contDiff_negativeAction.clm_apply contDiff_const))
  refine (contDiff_piLp 2).2 fun a => ?_
  simp only [selfDualTensorMap_apply]
  exact ContDiff.sum fun b _ => (contDiff_conjImMatrix contDiff_fst a b).smul (contDiff_adjointAction.clm_apply contDiff_const)

def homogeneousComponent (d : Fin 6) : BoundedPolynomialMap →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun d : Fin 6 => ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace) d

theorem homogeneousComponent_apply (d : Fin 6) (e : BoundedPolynomialMap) : homogeneousComponent d e = e d := rfl

theorem contDiff_conjugate : ContDiff ℝ ∞ (fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap => p.2.conjugate p.1) := by
  refine contDiff_pi.2 fun d => ?_
  have hA : ContDiff ℝ ∞ fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap => equationSymmetryAction p.1 := contDiff_equationSymmetryAction.comp contDiff_fst
  have hP : ContDiff ℝ ∞ fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap => p.2 d := (homogeneousComponent d).contDiff.comp contDiff_snd
  have hG : ContDiff ℝ ∞ fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap =>
      (p.2 d).compContinuousLinearMap (fun _ => bifundamentalDoubletFirstRep.positiveAction (star p.1)) :=
    contDiff_compContinuousLinearMap hP (contDiff_positiveAction.comp (contDiff_star_spinGaugeMonoid.comp contDiff_fst))
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _).contDiff.comp hA).clm_apply hG

theorem contDiff_eval : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) := by
  have e : (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) = fun p => ∑ d : Fin 6,
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => ℝ) EquationSpace (fun _ => 1)
        ((p.1 d).compContinuousLinearMap fun _ =>
          ContinuousLinearMap.smulRightL ℝ ℝ MatterSpace (1 : ℝ →L[ℝ] ℝ) p.2) := by
    funext p; simp [BoundedPolynomialMap.eval]
  rw [e]
  exact ContDiff.sum fun d _ => (ContinuousLinearMap.contDiff _).comp
    (contDiff_compContinuousLinearMap ((homogeneousComponent d).contDiff.comp contDiff_fst)
      ((ContinuousLinearMap.contDiff _).comp contDiff_snd))

theorem exists_continuousLinearMap_eval : ∃ L : BoundedPolynomialMap →L[ℝ] MatterSpace → EquationSpace, ∀ e v, L e v = e.eval v :=
  ⟨ContinuousLinearMap.pi fun v => ∑ d : Fin 6, ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => MatterSpace) EquationSpace
    (fun _ => v) ∘L homogeneousComponent d, fun e v => by simp [BoundedPolynomialMap.eval, homogeneousComponent_apply]⟩

end SymmetryGroupAction
end MonopoleEquations
