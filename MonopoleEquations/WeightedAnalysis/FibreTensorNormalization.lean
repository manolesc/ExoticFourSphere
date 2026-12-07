import MonopoleEquations.WeightedAnalysis.GaugeEquivarianceDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem fibreTensor_sub_fst (x y : FibreTensorSpace) (i : Fin 4) : (x - y).fst i = x.fst i - y.fst i := rfl
theorem fibreTensor_sub_snd (x y : FibreTensorSpace) : (x - y).snd = x.snd - y.snd := rfl
theorem fibreTensor_toLp_fst (f : Fin 4 → ModelFibreAlgebra) (a : MatterSpace) (i : Fin 4) :
    (WithLp.toLp 2 (WithLp.toLp 2 f, a) : FibreTensorSpace).fst i = f i := rfl
theorem fibreTensor_toLp_snd (f : Fin 4 → ModelFibreAlgebra) (a : MatterSpace) : (WithLp.toLp 2 (WithLp.toLp 2 f, a) : FibreTensorSpace).snd = a := rfl
theorem fibreTensor_ext {x y : FibreTensorSpace} (h1 : ∀ i, x.fst i = y.fst i) (h2 : x.snd = y.snd) : x = y :=
  orthogonalSum_ext (PiLp.ext h1) h2

section
variable (D : CouplingPath) (s : ℝ) (z : ℂ) (v : FieldSpace)
theorem fieldNormalization_fst_zero : (D.fieldNormalization s z v).fst 0 = D.baseConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst 0) := by simp [CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale]
theorem fieldNormalization_fst_one : (D.fieldNormalization s z v).fst 1 = D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst 1) := by simp [CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale]
theorem fieldNormalization_fst_two : (D.fieldNormalization s z v).fst 2 = D.baseConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst 2) := by simp [CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale]
theorem fieldNormalization_fst_three : (D.fieldNormalization s z v).fst 3 = D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst 3) := by simp [CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale]
theorem fieldNormalization_snd : (D.fieldNormalization s z v).snd = D.spinorWeight s z • v.snd := by simp [CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale]
theorem configuration_apply (u : ℂ → FieldSpace) : D.configuration s u z = D.referenceConfigurationAt s z + D.fieldNormalization s z (u z) := rfl
end

theorem metric_smoothOn_puncturedPlane [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := by
  have hτ := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s).1
  exact ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ hτ).1

end MonopoleEquations.FieldEquationGaugeEquivariance
