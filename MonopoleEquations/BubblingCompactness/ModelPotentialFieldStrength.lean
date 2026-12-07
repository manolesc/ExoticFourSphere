import MonopoleEquations.BubblingCompactness.CutoffModelPotential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.ModelPotentialChargeDensity

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ m, Frame.flat.basisVector m = fun _ => EuclideanSpace.single m 1 := fun m => by funext; rfl
  simp [Frame.structureCoeff, hv, VectorField.lieBracket]

theorem fderiv_apply_eq_fderiv_coord {ι : Type} [Fintype ι] (f : RealFourSpace → EuclideanSpace ℝ ι) (x v : RealFourSpace)
    (hf : DifferentiableAt ℝ f x) (a : ι) : fderiv ℝ f x v a = fderiv ℝ (fun y => f y a) x v := by
  have h := (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  show _ = fderiv ℝ (EuclideanSpace.proj a ∘ f) x v
  rw [h.fderiv]; rfl

theorem directionalDeriv_flat_modelPotential (i j : Fin 4) (k : Fin 3) (x : RealFourSpace) :
    Frame.flat.directionalDeriv i (fun y => modelPotential y j) x (.inl (0, k)) =
      cutoffDivId (‖x‖ ^ 2) * imMulConjTable (EuclideanSpace.single i 1) j k + imMulConjTable x j k * deriv cutoffDivId (‖x‖ ^ 2) * (2 * x i) := by
  have hd : DifferentiableAt ℝ (fun y => modelPotential y j) x := by
    have : ContDiff ℝ ∞ (fun y => modelPotential y j) := (contDiff_piLp 2).1 contDiff_modelPotential j
    exact (this.differentiable (by simp)).differentiableAt
  simp only [Frame.directionalDeriv, Frame.basisVector, Frame.flat, ContinuousLinearMap.id_apply]
  rw [fderiv_apply_eq_fderiv_coord _ _ _ hd]
  change fderiv ℝ (fun y : RealFourSpace => cutoffDivId (‖y‖ ^ 2) * imMulConjCoord j k y) x _ = _
  rw [(hasFDerivAt_cutoffDivId_mul_imMulConjCoord j k x).fderiv]
  simp [EuclideanSpace.inner_single_right]

def crossProduct (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bracket_inl (ξ η : InfinitesimalGaugeAlgebra 1 0) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.bracket ξ η (.inl (0, k)) = 2 * crossProduct (fun m => ξ (.inl (0, m))) (fun m => η (.inl (0, m))) k := by
  fin_cases k <;> simp [InfinitesimalGaugeAlgebra.bracket, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion, crossProduct] <;> ring

theorem fieldStrength_flat_modelPotential_inl (x : RealFourSpace) (i j : Fin 4) (k : Fin 3) :
    fieldStrength Frame.flat modelPotential x i j (.inl (0, k)) =
      (cutoffDivId (‖x‖ ^ 2) * imMulConjTable (EuclideanSpace.single i 1) j k + imMulConjTable x j k * deriv cutoffDivId (‖x‖ ^ 2) * (2 * x i)) -
      (cutoffDivId (‖x‖ ^ 2) * imMulConjTable (EuclideanSpace.single j 1) i k + imMulConjTable x i k * deriv cutoffDivId (‖x‖ ^ 2) * (2 * x j)) +
      2 * crossProduct (fun m => cutoffDivId (‖x‖ ^ 2) * imMulConjTable x i m) (fun m => cutoffDivId (‖x‖ ^ 2) * imMulConjTable x j m) k := by
  simp only [fieldStrength, PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, structureCoeff_flat, zero_smul,
    Finset.sum_const_zero, sub_zero, directionalDeriv_flat_modelPotential, bracket_inl, modelPotential_apply]

theorem flatTopologicalChargeDensity_modelPotential_eq_cutoff (x : RealFourSpace) : flatTopologicalChargeDensity (.inl 0) modelPotential x = 48 * cutoffDivId (‖x‖ ^ 2) * (1 - cutoffDivId (‖x‖ ^ 2) * ‖x‖ ^ 2) *
    (cutoffDivId (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv cutoffDivId (‖x‖ ^ 2)) := by
  have hs : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
  simp only [flatTopologicalChargeDensity, topologicalChargeDensity, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.sum_univ_one, Fin.sum_univ_three]
  simp [GaugeAlgebraBasisIndex.factor, selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, fieldStrength_flat_modelPotential_inl, imMulConjTable, crossProduct]
  generalize cutoffDivId (‖x‖ ^ 2) = p
  generalize deriv cutoffDivId (‖x‖ ^ 2) = d
  rw [hs]
  ring

end MonopoleEquations.ModelPotentialChargeDensity
