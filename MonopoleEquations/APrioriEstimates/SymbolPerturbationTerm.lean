import MonopoleEquations.APrioriEstimates.ConnectionCoeffScalarCurvatureBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

variable {K : ℝ}

theorem uniformFirstOrderBound_covariantDeriv_zero_potential : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => covariantDeriv d.1 (0 : Connection ℝ) d.2.1 :=
  (UniformFirstOrderBound.toLp fun i => (uniformFirstOrderBound_fderiv_potential (K := K)).continuousLinearMap_apply (uniformFirstOrderBound_basisVector i)).congr_of_eq (by
    funext d y; ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv])

theorem uniformFirstOrderBound_quarterComplexGradient : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => quarterComplexGradient d.1 d.2.1 :=
  ((uniformFirstOrderBound_covariantDeriv_zero_potential (K := K)).continuousLinearMap_comp (leftRightMulCLM (imaginaryUnits 0) 1)).const_smul (-(1 / 4)) |>.congr_of_eq (by
    funext d y; simp [quarterComplexGradient, Frame.scaledComplexGradient, complexStructure])

theorem uniformFirstOrderBound_connectionFormICoeff_add_quarterComplexGradient : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d y => d.1.connectionFormICoeff y + quarterComplexGradient d.1 d.2.1 y := uniformFirstOrderBound_connectionFormICoeff.add uniformFirstOrderBound_quarterComplexGradient

theorem cotangentTensor_zero_apply (e : Frame) (x : RealFourSpace) (i : Fin 4) (v : RealFourSpace) (j : Fin 4) :
    (Connection.cotangentTensor (0 : Connection ℝ) e) x i v j = -∑ k, e.connectionCoeff i j k x * v k := by
  simp [Connection.cotangentTensor]

theorem exists_norm_quarterTwistSelfDualCurvature_le : ∃ C, ∀ d x, BoundedSecondOrderDataAt K d x → ‖quarterTwistSelfDualCurvature d.1 d.2.1 x‖ ≤ C := by
  obtain ⟨Cw, hCw⟩ := (uniformFirstOrderBound_connectionFormICoeff_add_quarterComplexGradient (K := K)).exists_norm_le
  obtain ⟨Cd, hCd⟩ := exists_norm_directionalDeriv_le_of_uniformFirstOrderBound (uniformFirstOrderBound_connectionFormICoeff_add_quarterComplexGradient (K := K))
  obtain ⟨L, hL⟩ := exists_forall_connectionCoeff_bound (K := K)
  refine ⟨‖selfDualComponents ℝ‖ * (‖antisymmetrize ℝ‖ * (4 * (|Cd| + 16 * (|L| * |Cw|)))), fun d x hS => ?_⟩
  set w : RealFourSpace → RealFourSpace := fun y => d.1.connectionFormICoeff y + quarterComplexGradient d.1 d.2.1 y with hw
  have hwx : ‖w x‖ ≤ |Cw| := (hCw d x hS).trans (le_abs_self _)
  have hT : ∀ i, ‖(Connection.cotangentTensor (0 : Connection ℝ) d.1) x i (w x)‖ ≤ 16 * (|L| * |Cw|) := by
    intro i
    refine (norm_le_sum_norm_apply _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 4 * (|L| * |Cw|)) fun j _ => ?_).trans (le_of_eq (by simp; ring))
    rw [cotangentTensor_zero_apply, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => |L| * |Cw|) fun k _ => ?_).trans (le_of_eq (by simp))
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul ((hL (i, j, k) d x hS).1.trans (le_abs_self _))
      ((PiLp.norm_apply_le (w x) k).trans hwx) (norm_nonneg _) (abs_nonneg _)
  have hcov : ‖covariantDeriv d.1 (Connection.cotangentTensor (0 : Connection ℝ) d.1) w x‖ ≤ 4 * (|Cd| + 16 * (|L| * |Cw|)) := by
    refine (norm_le_sum_norm_apply _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => |Cd| + 16 * (|L| * |Cw|)) fun i _ => ?_).trans
      (le_of_eq (by simp; ring))
    show ‖d.1.directionalDeriv i w x + (Connection.cotangentTensor (0 : Connection ℝ) d.1) x i (w x)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add ((hCd d x hS i).trans (le_abs_self _)) (hT i))
  show ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv d.1 (Connection.cotangentTensor (0 : Connection ℝ) d.1) w x))‖ ≤ _
  refine ((selfDualComponents ℝ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((antisymmetrize ℝ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hcov (norm_nonneg _))

def symbolPerturbationTerm (d : Frame × (RealFourSpace → ℝ) × (RealFourSpace → ℝ)) (y : RealFourSpace) : RepresentationSpace →L[ℝ] RepresentationSpace :=
  (1 / 4 : ℝ) • ∑ k, d.1.directionalDeriv k d.2.1 y • bifundamentalDoubletFirstRep.symbol k +
    d.2.2 y • ∑ i, (bifundamentalDoubletFirstRep.symbol i).comp (bifundamentalDoubletFirstRep.quaternionMul (d.1.connectionFormJKPart y i))

theorem chiralEquationRhs_eq_symbolPerturbationTerm (e : Frame) (f ρ : RealFourSpace → ℝ) (y : RealFourSpace) (v : RepresentationSpace) :
    chiralEquationRhs e f ρ (y, v) = symbolPerturbationTerm (e, f, ρ) y v := by
  simp [chiralEquationRhs, symbolPerturbationTerm]

theorem uniformFirstOrderBound_symbolPerturbationTerm : UniformFirstOrderBound (BoundedSecondOrderDataAt K) symbolPerturbationTerm :=
  (((UniformFirstOrderBound.sum Finset.univ fun k _ => ((uniformFirstOrderBound_fderiv_potential (K := K)).continuousLinearMap_apply (uniformFirstOrderBound_basisVector k)).smul
    (UniformFirstOrderBound.const (bifundamentalDoubletFirstRep.symbol k))).const_smul (1 / 4)).add
    ((uniformFirstOrderBound_weight (K := K)).smul (UniformFirstOrderBound.sum Finset.univ fun i _ =>
      ((uniformFirstOrderBound_connectionFormJKPart i).continuousLinearMap_comp bifundamentalDoubletFirstRep.quaternionMul).continuousLinearMap_comp (ContinuousLinearMap.compL ℝ RepresentationSpace RepresentationSpace RepresentationSpace (bifundamentalDoubletFirstRep.symbol i))))).congr_of_eq (by
    funext d y; simp [symbolPerturbationTerm, Frame.directionalDeriv])

end MonopoleEquations.LocalSupremumBound
