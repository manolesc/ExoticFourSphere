import MonopoleEquations.WeightedAnalysis.DiagonalIntertwining
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NormalizingMapIntertwining
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem firstFiberPotential_eq_zero_of_cutoff_eq_one (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (hχ : WeightedPuncturedPlane.diskCutoff z = 1) : firstFiberPotential (D.referenceConfigurationAt s) z = 0 := by
  have h : PlanarFieldEquations.radialCutoff z = 1 := hχ
  simp [firstFiberPotential, ModelDeformationComplex.CouplingPath.referenceConfigurationAt, referenceConfiguration, h]

theorem secondFiberPotential_eq_zero_of_cutoff_eq_one (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (hχ : WeightedPuncturedPlane.diskCutoff z = 1) : secondFiberPotential (D.referenceConfigurationAt s) z = 0 := by
  have h : PlanarFieldEquations.radialCutoff z = 1 := hχ
  simp [secondFiberPotential, ModelDeformationComplex.CouplingPath.referenceConfigurationAt, referenceConfiguration, h]

theorem intertwinesDiagonal_symmetricModelPart (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (hχ : WeightedPuncturedPlane.diskCutoff z = 1) (α β γ : ℝ) : IntertwinesDiagonal α β γ (D.symmetricModelPart s z) := by
  unfold ModelDeformationComplex.CouplingPath.symmetricModelPart
  rw [hχ, sub_self, mul_zero, zero_smul, add_zero]
  refine IntertwinesDiagonal.smul (IntertwinesDiagonal.sum fun j => IntertwinesDiagonal.symbol_comp j ?_) _
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, fieldInfinitesimalAction_comp_fieldDiagonal, fieldDiagonal_comp_comm]

theorem intertwinesDiagonal_remainderPart (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (α β γ : ℝ) : IntertwinesDiagonal α β γ (D.remainderPart s z) := by
  unfold ModelDeformationComplex.CouplingPath.remainderPart
  exact IntertwinesDiagonal.smul (IntertwinesDiagonal.sum fun j => IntertwinesDiagonal.symbol_comp j (fieldDiagonal_comp_comm _ _ _ _ _ _)) _

theorem intertwinesDiagonal_fiberDirectionPart (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (hχ : WeightedPuncturedPlane.diskCutoff z = 1) (α β γ : ℝ) : IntertwinesDiagonal α β γ (D.fiberDirectionPart s z) := by
  unfold ModelDeformationComplex.CouplingPath.fiberDirectionPart
  simp only [firstFiberPotential_eq_zero_of_cutoff_eq_one D s z hχ, secondFiberPotential_eq_zero_of_cutoff_eq_one D s z hχ]
  refine IntertwinesDiagonal.add (IntertwinesDiagonal.smul (intertwinesDiagonal_of_forall_apply fun u => ?_) _) (IntertwinesDiagonal.smul (intertwinesDiagonal_of_forall_apply fun u => ?_) _)
  · apply deformationTarget_ext
    · simp; module
    · intro k; fin_cases k <;> simp <;> module
    · simp
  · apply deformationTarget_ext
    · simp
    · intro k; fin_cases k <;> simp
    · simp

theorem intertwinesDiagonal_modelCoefficient (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (hχ : WeightedPuncturedPlane.diskCutoff z = 1) (α β γ : ℝ) : IntertwinesDiagonal α β γ (D.modelCoefficient s z) :=
  ((intertwinesDiagonal_symmetricModelPart D s z hχ α β γ).add (intertwinesDiagonal_fiberDirectionPart D s z hχ α β γ)).add (intertwinesDiagonal_remainderPart D s z α β γ)

end MonopoleEquations.NormalizingMapIntertwining
