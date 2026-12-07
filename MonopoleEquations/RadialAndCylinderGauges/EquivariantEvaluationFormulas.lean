import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.ParallelMapProperties
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.TransitionConnectionCovariance
import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldEquations
import MonopoleEquations.ConnectionsAndCurvature.TransitionComposition
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
import MonopoleEquations.ConnectionsAndCurvature.DeformationExpansion
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryCurvatureNaturality
import MonopoleEquations.ConnectionsAndCurvature.GaugeConnectionIdentities
import MonopoleEquations.ConnectionsAndCurvature.PrincipalSymbolEquivariance
import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthIdentities
import MonopoleEquations.ConnectionsAndCurvature.BilinearProductRule
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCommutator
import MonopoleEquations.ConnectionsAndCurvature.InducedConnectionCurvature
import MonopoleEquations.ConnectionsAndCurvature.CurvatureTensorSymmetries
import MonopoleEquations.ConnectionsAndCurvature.CotangentTensorPowerRebracketing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeActionFormulas
open PlanarFieldEquations

theorem continuousSMul_equationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := (Fact.out : LeftRightMulIsDoubleCover).2.1

theorem positiveAction_one_one (h : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), h) = bifundamentalDoubletFirstRep.groupAction h := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem negativeAction_one_one (h : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), h) = bifundamentalDoubletFirstRep.groupAction h := by
  simp [QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, conjImMatrix_one]

theorem fieldSymmetryAction_one_one_fst (h : GaugeAmbientAlgebra 2 2) (w : FieldSpace) (i : Fin 4) : (fieldSymmetryAction (1, 1, h) w).fst i = InfinitesimalGaugeAlgebra.adjointAction h (w.fst i) := by
  haveI : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
  simp [fieldSymmetryAction, leftRightMulCLM_one_one]

theorem fieldSymmetryAction_one_one_snd (h : GaugeAmbientAlgebra 2 2) (w : FieldSpace) : (fieldSymmetryAction (1, 1, h) w).snd = bifundamentalDoubletFirstRep.groupAction h w.snd := by
  haveI : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
  simp [fieldSymmetryAction, positiveAction_one_one]

theorem equationSymmetryAction_one_one_snd (h : GaugeAmbientAlgebra 2 2) (y : EquationSpace) : (equationSymmetryAction (1, 1, h) y).snd = bifundamentalDoubletFirstRep.groupAction h y.snd := by
  simp [equationSymmetryAction, negativeAction_one_one]

theorem couplingWeightedInner_eq_inner_couplingScale (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = ⟪InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹) ξ, η⟫ := by
  simp only [couplingWeightedInner, PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem couplingWeightedInner_adjointAction (t : GaugeFactor 2 2 → ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ η : GaugeAlgebra) :
    couplingWeightedInner t (InfinitesimalGaugeAlgebra.adjointAction h ξ) (InfinitesimalGaugeAlgebra.adjointAction h η) = couplingWeightedInner t ξ η := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hh]

theorem sum_sq_div_eq_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) : ∑ α : GaugeAlgebraBasisIndex 2 2, ξ α ^ 2 / t α.factor = couplingWeightedInner t ξ ξ := by
  simp [couplingWeightedInner, sq]

theorem couplingWeightedNormSq_selfDualTensorMap_adjointAction (t : GaugeFactor 2 2 → ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (η : SelfDualTensor GaugeAlgebra) :
    couplingWeightedNormSq t (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction h) η) = couplingWeightedNormSq t η := by
  simp only [couplingWeightedNormSq, sum_sq_div_eq_couplingWeightedInner, selfDualTensorMap_one_apply, couplingWeightedInner_adjointAction t hh]

theorem inner_infinitesimalActionDual (v w : MatterSpace) (ζ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual v w, ζ⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction ζ v, w⟫ := by
  conv_lhs => rw [InfinitesimalGaugeAlgebra.eq_sum_smul_basisVector ζ]
  conv_rhs => rw [InfinitesimalGaugeAlgebra.eq_sum_smul_basisVector ζ]
  simp only [inner_sum, real_inner_smul_right, InfinitesimalGaugeAlgebra.inner_basisVector, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun α _ => by simp [QuaternionicRepresentation.infinitesimalActionDual]

theorem infinitesimalActionDual_groupAction {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v w : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.groupAction h v) (bifundamentalDoubletFirstRep.groupAction h w) = InfinitesimalGaugeAlgebra.adjointAction h (bifundamentalDoubletFirstRep.infinitesimalActionDual v w) := by
  refine ext_inner_right ℝ fun ξ => ?_
  have hAd : InfinitesimalGaugeAlgebra.adjointAction h (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ) = ξ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hh, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  have e1 : bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction h v) = bifundamentalDoubletFirstRep.groupAction h (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ) v) := by
    have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hh (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ))
    rw [hAd] at this; exact this.symm
  rw [inner_infinitesimalActionDual, e1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hh, ← inner_infinitesimalActionDual, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]

theorem symbol_groupAction (h : GaugeAmbientAlgebra 2 2) (j : Fin 4) (v : MatterSpace) : bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.groupAction h v) = bifundamentalDoubletFirstRep.groupAction h (bifundamentalDoubletFirstRep.symbol j v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul h (star (quaternionBasis j)))
  exact this.symm

theorem eval_conjugate (k : SpinGaugeMonoid 2 2) (E : BoundedPolynomialMap) (w : MatterSpace) : (E.conjugate k).eval w = equationSymmetryAction k (E.eval (bifundamentalDoubletFirstRep.positiveAction (star k) w)) := by
  simp [BoundedPolynomialMap.eval, BoundedPolynomialMap.conjugate, map_sum]

theorem star_one_one (h : GaugeAmbientAlgebra 2 2) : star ((1 : ℍ), (1 : ℍ), h) = ((1 : ℍ), (1 : ℍ), star h) :=
  Prod.ext (star_one _) (Prod.ext (star_one _) rfl)

theorem eval_groupAction_of_isEquivariant {E : BoundedPolynomialMap} (hE : E.IsEquivariant) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (w : MatterSpace) :
    E.eval (bifundamentalDoubletFirstRep.groupAction h w) = equationSymmetryAction (1, 1, h) (E.eval w) := by
  conv_lhs => rw [← hE h hh]
  rw [eval_conjugate, star_one_one, positiveAction_one_one]
  have := congrArg (fun L => L w) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hh)
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
  rw [this]

theorem differentiable_eval (E : BoundedPolynomialMap) : Differentiable ℝ E.eval := by
  intro v
  unfold BoundedPolynomialMap.eval
  have hs : (fun v : MatterSpace => ∑ d, E d fun _ => v) = ∑ d, (fun v : MatterSpace => E d fun _ => v) := by
    ext1 u; simp
  rw [hs]
  refine DifferentiableAt.sum fun d _ => ?_
  classical
  exact ((E d).hasStrictFDerivAt _).differentiableAt.comp v
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

theorem fderiv_eval_groupAction_of_isEquivariant {E : BoundedPolynomialMap} (hE : E.IsEquivariant) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v w : MatterSpace) :
    fderiv ℝ E.eval (bifundamentalDoubletFirstRep.groupAction h v) (bifundamentalDoubletFirstRep.groupAction h w) = equationSymmetryAction (1, 1, h) (fderiv ℝ E.eval v w) := by
  have hd : HasFDerivAt E.eval (fderiv ℝ E.eval (bifundamentalDoubletFirstRep.groupAction h v)) (bifundamentalDoubletFirstRep.groupAction h v) := (differentiable_eval E _).hasFDerivAt
  have h1 : HasFDerivAt (fun u => E.eval (bifundamentalDoubletFirstRep.groupAction h u)) ((fderiv ℝ E.eval (bifundamentalDoubletFirstRep.groupAction h v)).comp (bifundamentalDoubletFirstRep.groupAction h)) v :=
    hd.comp v (bifundamentalDoubletFirstRep.groupAction h).hasFDerivAt
  have h2 : HasFDerivAt (fun u => equationSymmetryAction (1, 1, h) (E.eval u)) ((equationSymmetryAction (1, 1, h)).comp (fderiv ℝ E.eval v)) v :=
    (equationSymmetryAction (1, 1, h)).hasFDerivAt.comp v (differentiable_eval E v).hasFDerivAt
  have h3 : (fun u => E.eval (bifundamentalDoubletFirstRep.groupAction h u)) = fun u => equationSymmetryAction (1, 1, h) (E.eval u) := funext (eval_groupAction_of_isEquivariant hE hh)
  have h1' : HasFDerivAt (fun u => equationSymmetryAction (1, 1, h) (E.eval u))
      ((fderiv ℝ E.eval (bifundamentalDoubletFirstRep.groupAction h v)).comp (bifundamentalDoubletFirstRep.groupAction h)) v := by rw [← h3]; exact h1
  have h4 : (fderiv ℝ E.eval (bifundamentalDoubletFirstRep.groupAction h v)).comp (bifundamentalDoubletFirstRep.groupAction h) = (equationSymmetryAction (1, 1, h)).comp (fderiv ℝ E.eval v) :=
    h1'.unique h2
  have h5 := DFunLike.congr_fun h4 w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h5
  exact h5

end GaugeActionFormulas
end MonopoleEquations
