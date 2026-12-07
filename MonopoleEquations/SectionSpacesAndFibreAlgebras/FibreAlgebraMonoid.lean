import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraMonoid
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure ProjectionsOfMk (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : Prop where
  projections_mk : ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m
  mk_parts : ∀ w : FibreAlgebra r s V, FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w

omit [FiniteDimensional ℝ V] in
theorem withLp_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff _).2 (Prod.ext h1 h2)

variable (H : ProjectionsOfMk r s V)
include H

theorem gaugePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := (H.projections_mk _ _ _ _).1
theorem adjointPart_mul (w w' : FibreAlgebra r s V) : (w.mul w').adjointPart = w.adjointPart * w'.adjointPart := (H.projections_mk _ _ _ _).2.1
theorem positivePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').positivePart = w.positivePart * w'.positivePart := (H.projections_mk _ _ _ _).2.2.1
theorem negativePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').negativePart = w.negativePart * w'.negativePart := (H.projections_mk _ _ _ _).2.2.2

theorem fibreAlgebra_mul_assoc (w w' w'' : FibreAlgebra r s V) : (w.mul w').mul w'' = w.mul (w'.mul w'') := by
  show FibreAlgebra.mk _ _ _ _ = FibreAlgebra.mk _ _ _ _
  rw [gaugePart_mul H, gaugePart_mul H, adjointPart_mul H, adjointPart_mul H, positivePart_mul H, positivePart_mul H, negativePart_mul H, negativePart_mul H,
    mul_assoc, mul_assoc, mul_assoc, mul_assoc]

theorem fibreAlgebra_one_mul (w : FibreAlgebra r s V) : (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V).mul w = w := by
  show FibreAlgebra.mk _ _ _ _ = _
  rw [(H.projections_mk 1 1 1 1).1, (H.projections_mk 1 1 1 1).2.1, (H.projections_mk 1 1 1 1).2.2.1, (H.projections_mk 1 1 1 1).2.2.2,
    one_mul, one_mul, one_mul, one_mul, H.mk_parts]

theorem fibreAlgebra_mul_one (w : FibreAlgebra r s V) : w.mul (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V) = w := by
  show FibreAlgebra.mk _ _ _ _ = _
  rw [(H.projections_mk 1 1 1 1).1, (H.projections_mk 1 1 1 1).2.1, (H.projections_mk 1 1 1 1).2.2.1, (H.projections_mk 1 1 1 1).2.2.2,
    mul_one, mul_one, mul_one, mul_one, H.mk_parts]

omit H in
theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (y : SelfDualTensor W) :
    selfDualTensorMap 1 κ y = WithLp.toLp 2 fun a => κ (y a) := by
  ext a
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

theorem actOnConfig_one (u : ConfigurationFibre r s V) : (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V).actOnConfig u = u := by
  show WithLp.toLp 2 (_, _) = _
  rw [(H.projections_mk 1 1 1 1).2.1, (H.projections_mk 1 1 1 1).2.2.1]
  refine withLp_ext ?_ ?_
  · ext i; simp [cotangentTensorMap_one_apply]
  · simp

theorem actOnEquation_one (y : EquationFibre r s V) : (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V).actOnEquation y = y := by
  show WithLp.toLp 2 (_, _) = _
  rw [(H.projections_mk 1 1 1 1).2.1, (H.projections_mk 1 1 1 1).2.2.2, selfDualTensorMap_one_apply]
  refine withLp_ext ?_ ?_
  · ext i; simp
  · simp

theorem adjointPart_one : (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V).adjointPart = 1 := (H.projections_mk 1 1 1 1).2.1

theorem actOnConfig_mul (w w' : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : (w.mul w').actOnConfig u = w.actOnConfig (w'.actOnConfig u) := by
  show WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
  rw [adjointPart_mul H, positivePart_mul H]
  refine withLp_ext ?_ ?_
  · ext i; simp [FibreAlgebra.actOnConfig]
  · simp [FibreAlgebra.actOnConfig]

theorem actOnEquation_mul (w w' : FibreAlgebra r s V) (y : EquationFibre r s V) : (w.mul w').actOnEquation y = w.actOnEquation (w'.actOnEquation y) := by
  show WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
  rw [adjointPart_mul H, negativePart_mul H]
  refine withLp_ext ?_ ?_
  · ext i; simp [selfDualTensorMap_one_apply, FibreAlgebra.actOnEquation]
  · simp [FibreAlgebra.actOnEquation]

end FibreAlgebraMonoid
end MonopoleEquations
