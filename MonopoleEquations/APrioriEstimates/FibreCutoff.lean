import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.APrioriEstimates.ParametricSmoothConvergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

theorem toContinuousLinearMap_columns {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : W →L[ℝ] W) : EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.columns W L) = L := by
  ext v
  simp [EndColumnSpace.toContinuousLinearMap, EndColumnSpace.columns]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ W).sum_repr' v]
  simp [map_sum, map_smul]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem gaugeToFibreAlgebra_adjointPart (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := by
  simp [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebra.adjointPart, FibreAlgebra.mk, FibreAlgebra.toFibreAlgebraSum, FibreAlgebra.ofOrthogonalSum, toContinuousLinearMap_columns]

theorem gaugeToFibreAlgebra_negativePart (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  simp [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebra.negativePart, FibreAlgebra.mk, FibreAlgebra.toFibreAlgebraSum, FibreAlgebra.ofOrthogonalSum, toContinuousLinearMap_columns]

theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]

theorem norm_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  have h1 : ⟪P.groupAction g v, P.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hP.groupAction_one]
    rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

def fibreCutoff (K₀ : ℝ) (v : V) : ℝ := Real.smoothTransition (K₀ ^ 2 + 1 - ‖v‖ ^ 2)

theorem contDiff_fibreCutoff (K₀ : ℝ) : ContDiff ℝ ∞ (fibreCutoff (V := V) K₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem fibreCutoff_eq_one_of_norm_le {K₀ : ℝ} {v : V} (h : ‖v‖ ≤ K₀) : fibreCutoff K₀ v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := pow_le_pow_left₀ (norm_nonneg v) h 2
  linarith

theorem fibreCutoff_eq_zero_of_lt_norm {K₀ : ℝ} {v : V} (h : |K₀| + 1 < ‖v‖) : fibreCutoff K₀ v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h0 : 0 ≤ |K₀| + 1 := by positivity
  have := pow_lt_pow_left₀ h h0 two_ne_zero
  have h2 : K₀ ^ 2 = |K₀| ^ 2 := (sq_abs K₀).symm
  nlinarith [abs_nonneg K₀]

theorem fibreCutoff_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (K₀ : ℝ) (v : V) : fibreCutoff K₀ (P.groupAction g v) = fibreCutoff K₀ v := by
  simp [fibreCutoff, norm_groupAction_of_mem_unitary hP hg]

def equationFibreFst : EquationFibre r s V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def equationFibreSnd : EquationFibre r s V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

theorem equationFibreFst_apply (y : EquationFibre r s V) : equationFibreFst y = y.fst := rfl

theorem equationFibreSnd_apply (y : EquationFibre r s V) : equationFibreSnd y = y.snd := rfl

end FibreCutoffPerturbation
end MonopoleEquations
