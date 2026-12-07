import MonopoleEquations.ThinTubeGluing.ComplexCoordinatesThreeHalvesRadius
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

def diagonalMap (d : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => d i • piLpProj ℝ i

theorem diagonalMap_apply (d : Fin 4 → ℝ) (v : RealFourSpace) (j : Fin 4) : diagonalMap d v j = d j * v j := by
  simp [diagonalMap]

theorem orthonormalFrame_eq_diagonalMap (m : WarpedMetric) (x : RealFourSpace) : m.orthonormalFrame x = diagonalMap (m.frameScales (planeComplexCoord x)) := rfl

def elementaryDiagonalMap (i : Fin 4) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun j => if j = i then piLpProj ℝ j else 0

theorem diagonalMap_eq_sum (d : Fin 4 → ℝ) : diagonalMap d = ∑ i, d i • elementaryDiagonalMap i := by
  ext v j
  have h : ∀ c, (if j = c then piLpProj ℝ j else (0 : RealFourSpace →L[ℝ] ℝ)) v = if j = c then v j else 0 := fun c => by
    split_ifs <;> rfl
  simp [diagonalMap, elementaryDiagonalMap, h]

theorem diagonalMap_inv_diagonalMap_apply (d : Fin 4 → ℝ) (hd : ∀ i, d i ≠ 0) (v : RealFourSpace) : diagonalMap (fun i => (d i)⁻¹) (diagonalMap d v) = v := by
  ext j; simp only [diagonalMap_apply]; field_simp [hd j]

theorem diagonalMap_diagonalMap_inv_apply (d : Fin 4 → ℝ) (hd : ∀ i, d i ≠ 0) (v : RealFourSpace) : diagonalMap d (diagonalMap (fun i => (d i)⁻¹) v) = v := by
  ext j; simp only [diagonalMap_apply]; field_simp [hd j]

theorem diagonalMap_isInvertible (d : Fin 4 → ℝ) (hd : ∀ i, d i ≠ 0) : (diagonalMap d).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (diagonalMap d) (diagonalMap fun i => (d i)⁻¹) (diagonalMap_inv_diagonalMap_apply d hd) (diagonalMap_diagonalMap_inv_apply d hd), rfl⟩

theorem det_diagonalMap (d : Fin 4 → ℝ) : (diagonalMap d).det = ∏ i, d i := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h : LinearMap.toMatrix b b (diagonalMap d : RealFourSpace →ₗ[ℝ] RealFourSpace) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [b, diagonalMap, Matrix.diagonal_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h, Matrix.det_diagonal]

section
variable (hM : branchedCoverMetric.IsSmoothPositiveOn univ)
include hM

theorem contDiff_branchedCoverMetric : ContDiff ℝ ∞ branchedCoverMetric.logConformalFactor ∧ ContDiff ℝ ∞ branchedCoverMetric.firstFiberWarp ∧ ContDiff ℝ ∞ branchedCoverMetric.secondFiberWarp :=
  ⟨contDiffOn_univ.1 hM.contDiffOn_logConformalFactor, contDiffOn_univ.1 hM.contDiffOn_firstFiberWarp, contDiffOn_univ.1 hM.contDiffOn_secondFiberWarp⟩

theorem contDiff_branchedCoverMetric_frameScales (i : Fin 4) : ContDiff ℝ ∞ fun z => branchedCoverMetric.frameScales z i := by
  obtain ⟨hs, hp, hq⟩ := contDiff_branchedCoverMetric hM
  fin_cases i <;> simp only [WarpedMetric.frameScales]
  · exact Real.contDiff_exp.comp hs.neg
  · exact hp.inv fun z => (hM.fiberWarps_pos z (mem_univ z)).1.ne'
  · exact Real.contDiff_exp.comp hs.neg
  · exact hq.inv fun z => (hM.fiberWarps_pos z (mem_univ z)).2.ne'

theorem branchedCoverMetric_frameScales_ne_zero (z : ℂ) (i : Fin 4) : branchedCoverMetric.frameScales z i ≠ 0 := by
  have := hM.fiberWarps_pos z (mem_univ z)
  fin_cases i <;> simp [WarpedMetric.frameScales, Real.exp_ne_zero, this.1.ne', this.2.ne']

theorem branchedCoverMetric_orthonormalFrame_isSmoothOn : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := by
  refine ⟨isOpen_univ, ?_, fun x _ => diagonalMap_isInvertible _ (branchedCoverMetric_frameScales_ne_zero hM (planeComplexCoord x))⟩
  have : branchedCoverMetric.orthonormalFrame = fun x => ∑ i, branchedCoverMetric.frameScales (planeComplexCoord x) i • elementaryDiagonalMap i := by
    funext x; rw [orthonormalFrame_eq_diagonalMap, diagonalMap_eq_sum]
  rw [this]
  refine ContDiff.contDiffOn (ContDiff.sum fun i _ => ?_)
  exact ((contDiff_branchedCoverMetric_frameScales hM i).comp contDiff_complexCoord).smul contDiff_const

theorem branchedCoverMetric_volumeDensity_pos (z : ℂ) : 0 < branchedCoverMetric.volumeDensity z := by
  have := hM.fiberWarps_pos z (mem_univ z)
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]
  exact mul_pos (Real.exp_pos _) (mul_pos this.1 this.2)

theorem branchedCoverMetric_orthonormalFrame_volumeDensity (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame.volumeDensity x = branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  have hp := hM.fiberWarps_pos (planeComplexCoord x) (mem_univ _)
  rw [Frame.volumeDensity, orthonormalFrame_eq_diagonalMap, det_diagonalMap, Fin.prod_univ_four]
  simp only [WarpedMetric.frameScales, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have he : Real.exp (2 * branchedCoverMetric.logConformalFactor (planeComplexCoord x)) = Real.exp (branchedCoverMetric.logConformalFactor (planeComplexCoord x)) * Real.exp (branchedCoverMetric.logConformalFactor (planeComplexCoord x)) := by
    rw [two_mul, Real.exp_add]
  have hpos : 0 < (Real.exp (branchedCoverMetric.logConformalFactor (planeComplexCoord x)))⁻¹ * (branchedCoverMetric.firstFiberWarp (planeComplexCoord x))⁻¹ * (Real.exp (branchedCoverMetric.logConformalFactor (planeComplexCoord x)))⁻¹ *
      (branchedCoverMetric.secondFiberWarp (planeComplexCoord x))⁻¹ :=
    mul_pos (mul_pos (mul_pos (inv_pos.2 (Real.exp_pos _)) (inv_pos.2 hp.1)) (inv_pos.2 (Real.exp_pos _)))
      (inv_pos.2 hp.2)
  rw [he, Real.exp_neg, abs_of_pos hpos]
  field_simp

theorem continuous_branchedCoverMetric_volumeDensity_complexCoord : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨hs, hp, hq⟩ := contDiff_branchedCoverMetric hM
  have : ContDiff ℝ ∞ branchedCoverMetric.volumeDensity := by
    have h2 : ContDiff ℝ ∞ fun z => Real.exp (2 * branchedCoverMetric.logConformalFactor z) := Real.contDiff_exp.comp (contDiff_const.mul hs)
    exact h2.mul (hp.mul hq)
  exact (this.comp contDiff_complexCoord).continuous

end

end ModelTubeGeometry
end MonopoleEquations
