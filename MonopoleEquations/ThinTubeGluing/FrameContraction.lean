import MonopoleEquations.ThinTubeGluing.SliceOperatorContDiffBound
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {r s : ℕ}

def frameContraction : RealFourSpace →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ m : Fin 4, (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).smulRight (piLpProj (InfinitesimalGaugeAlgebra r s) m)

theorem frameContraction_apply (v : RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : frameContraction v w = ∑ m, v m • w m := by
  simp [frameContraction]

theorem frameContraction_uPlaneProjection_single (i : Fin 4) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    frameContraction (uPlaneProjection (EuclideanSpace.single i 1)) w = if i = 0 ∨ i = 2 then w i else 0 := by
  rw [frameContraction_apply]
  fin_cases i <;> simp [Fin.sum_univ_four, uPlaneProjection_apply]

theorem fderiv_radial_add_eq_sum_fieldStrength_flat {U : Set RealFourSpace} {a : GaugePotential r s} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hrad : ∀ x ∈ U, ∑ m, (uPlaneProjection x) m • a x m = 0) {x : RealFourSpace} (hx : x ∈ U) (b : Fin 4) :
    fderiv ℝ (fun y => a y b) x (uPlaneProjection x) + (if b = 0 ∨ b = 2 then a x b else 0) =
      ∑ m, (uPlaneProjection x) m • fieldStrength Frame.flat a x m b := by
  have hda : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd : ∀ m, HasFDerivAt (fun y => a y m) ((piLpProj (InfinitesimalGaugeAlgebra r s) m).comp (fderiv ℝ a x)) x :=
    fun m => (piLpProj (InfinitesimalGaugeAlgebra r s) m).hasFDerivAt.comp x hda.hasFDerivAt
  have hφ : HasFDerivAt (fun y => frameContraction (uPlaneProjection y) (a y))
      ((frameContraction (uPlaneProjection x)).comp (fderiv ℝ a x) + (frameContraction.comp uPlaneProjection).flip (a x)) x :=
    (frameContraction.hasFDerivAt.comp x uPlaneProjection.hasFDerivAt).clm_apply hda.hasFDerivAt
  have h0 : HasFDerivAt (fun y => frameContraction (uPlaneProjection y) (a y)) (0 : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s) x := by
    apply (hasFDerivAt_const (0 : InfinitesimalGaugeAlgebra r s) x).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [frameContraction_apply]; exact hrad y hy
  have hu := hφ.unique h0
  have hdi : ∀ m v, fderiv ℝ (fun y => a y m) x v = fderiv ℝ a x v m := fun m v => by
    rw [(hd m).fderiv]; rfl
  have key : ∀ i, (if i = 0 ∨ i = 2 then a x i else 0) +
      ∑ m, (uPlaneProjection x) m • fderiv ℝ a x (EuclideanSpace.single i 1) m = 0 := by
    intro i
    have := congrArg (fun L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s => L (EuclideanSpace.single i 1)) hu
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at this
    rw [frameContraction_uPlaneProjection_single, frameContraction_apply] at this
    rw [add_comm]; exact this
  have hexp : fderiv ℝ a x (uPlaneProjection x) = ∑ m, (uPlaneProjection x) m • fderiv ℝ a x (EuclideanSpace.single m 1) := by
    conv_lhs => rw [eq_sum_smul_single (uPlaneProjection x)]
    simp [map_sum, map_smul]
  have hbr : ∑ m, (uPlaneProjection x) m • InfinitesimalGaugeAlgebra.bracket (a x m) (a x b) = 0 := by
    have : InfinitesimalGaugeAlgebra.bracket (∑ m, (uPlaneProjection x) m • a x m) (a x b) = 0 := by rw [hrad x hx]; simp
    simpa [map_sum, map_smul] using this
  have hf : ∀ m, fieldStrength Frame.flat a x m b = fderiv ℝ a x (EuclideanSpace.single m 1) b -
      fderiv ℝ a x (EuclideanSpace.single b 1) m + InfinitesimalGaugeAlgebra.bracket (a x m) (a x b) := by
    intro m
    simp only [fieldStrength, PiLp.toLp_apply, structureCoeff_flat, zero_smul, Finset.sum_const_zero, sub_zero, Frame.directionalDeriv, hdi]
    rfl
  have hS := key b
  rw [hdi, hexp]
  simp only [hf, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hbr, add_zero]
  have e1 : (∑ m, (uPlaneProjection x) m • fderiv ℝ a x (EuclideanSpace.single m 1)) b =
      ∑ m, (uPlaneProjection x) m • fderiv ℝ a x (EuclideanSpace.single m 1) b := by
    simp [WithLp.ofLp_sum]
  rw [e1]
  have e2 : ∑ m, (uPlaneProjection x) m • fderiv ℝ a x (EuclideanSpace.single b 1) m =
      -(if b = 0 ∨ b = 2 then a x b else 0) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hS
  rw [e2, sub_neg_eq_add]
end

theorem orthonormalFrame_apply (x v : RealFourSpace) :
    branchedCoverMetric.orthonormalFrame x v = WithLp.toLp 2 (fun j => branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) j * v j) := by
  ext j; simp [WarpedMetric.orthonormalFrame]

theorem frameScales_ne_zero [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) (j : Fin 4) : branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) j ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := branchedCoverMetric_orthonormalFrame_isSmoothOn.isInvertible x (mem_univ _)
  have h1 : branchedCoverMetric.orthonormalFrame x (EuclideanSpace.single j 1) = 0 := by rw [orthonormalFrame_single, h, zero_smul]
  rw [← he] at h1
  have h2 : (EuclideanSpace.single j (1 : ℝ)) = 0 := e.injective (by simpa using h1)
  have := congrArg (fun v : RealFourSpace => v j) h2
  simp at this

theorem orthonormalFrame_coframe_apply [Fact CoverCoordinateDeckProperties] (x v : RealFourSpace) :
    branchedCoverMetric.orthonormalFrame.coframe x v = WithLp.toLp 2 (fun j => (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) j)⁻¹ * v j) := by
  have h := congrArg (fun O : RealFourSpace →L[ℝ] RealFourSpace => O v) (comp_coframe_eq_id branchedCoverMetric_orthonormalFrame_isSmoothOn (mem_univ x))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, orthonormalFrame_apply] at h
  ext j
  have hj := congrArg (fun w : RealFourSpace => w j) h
  simp only [PiLp.toLp_apply] at hj
  simp only [PiLp.toLp_apply]
  rw [← hj, ← mul_assoc, inv_mul_cancel₀ (frameScales_ne_zero x j), one_mul]

theorem matrixEntry_orthonormalFrame_coframe [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) (j m : Fin 4) :
    matrixEntry (branchedCoverMetric.orthonormalFrame.coframe x) j m = if j = m then (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) m)⁻¹ else 0 := by
  simp only [matrixEntry, orthonormalFrame_coframe_apply, PiLp.toLp_apply]
  by_cases h : j = m
  · subst h; simp
  · simp [h]

theorem coordinatePotential_orthonormalFrame [Fact CoverCoordinateDeckProperties] {r s : ℕ} (A : GaugePotential r s) (x : RealFourSpace) (m : Fin 4) :
    coordinatePotential branchedCoverMetric.orthonormalFrame A x m = (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) m)⁻¹ • A x m := by
  rw [coordinatePotential_apply]
  simp only [matrixEntry_orthonormalFrame_coframe, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_uPlaneProjection_smul_coordinatePotential_eq_zero [Fact CoverCoordinateDeckProperties] {ρ δ : ℝ} {u₀ : ℂ} {c : RealFourSpace → FieldSpace} (hN : IsRadialSliceGauge ρ δ u₀ c) {x : RealFourSpace}
    (hx : x ∈ tube ρ) : ∑ m, (uPlaneProjection x) m • coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart c) x m = 0 := by
  have h := hN.radial_gauge x hx
  simp only [Fin.sum_univ_four, uPlaneProjection_apply, coordinatePotential_orthonormalFrame]
  have h02 : branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) 2 = branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) 0 := rfl
  have h' : (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord x) 0)⁻¹ • (x 0 • (c x).fst 0 + x 2 • (c x).fst 2) = 0 := by
    rw [h, smul_zero]
  rw [← h']
  simp only [show ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) by decide,
    show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) by decide, true_or, or_true, if_true, if_false,
    zero_smul, zero_mul, add_zero, h02, smul_smul, smul_add]
  rw [mul_comm (x 0), mul_comm (x 2)]
  rfl

end NormalFormSliceJets
end MonopoleEquations
