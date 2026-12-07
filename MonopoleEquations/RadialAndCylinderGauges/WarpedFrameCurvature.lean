import MonopoleEquations.RadialAndCylinderGauges.WarpedFrameLogDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedOrthonormalFrame
open PlanarFieldEquations

variable {m : WarpedMetric} {U : Set ℂ}

theorem differentiableAt_frameScales_comp_complexCoord (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => m.frameScales (planeComplexCoord y) i) x := by
  obtain ⟨hσ, hP, hQ⟩ := differentiableAt_warps_of_isSmoothPositiveOn hs hx
  have hpos := hs.fiberWarps_pos _ hx
  have hpzd : DifferentiableAt ℝ planeComplexCoord x := contDiff_complexCoord.differentiable (by simp) x
  have h : DifferentiableAt ℝ (fun z => m.frameScales z i) (planeComplexCoord x) := by
    fin_cases i
    · show DifferentiableAt ℝ (fun z => Real.exp (-m.logConformalFactor z)) (planeComplexCoord x)
      exact (Real.differentiableAt_exp).comp _ hσ.neg
    · show DifferentiableAt ℝ (fun z => (m.firstFiberWarp z)⁻¹) (planeComplexCoord x)
      exact hP.inv hpos.1.ne'
    · show DifferentiableAt ℝ (fun z => Real.exp (-m.logConformalFactor z)) (planeComplexCoord x)
      exact (Real.differentiableAt_exp).comp _ hσ.neg
    · show DifferentiableAt ℝ (fun z => (m.secondFiberWarp z)⁻¹) (planeComplexCoord x)
      exact hQ.inv hpos.2.ne'
  exact h.comp x hpzd

theorem frameScales_ne_zero (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i : Fin 4) : m.frameScales (planeComplexCoord x) i ≠ 0 := by
  have := hs.fiberWarps_pos _ hx
  fin_cases i <;> simp [WarpedMetric.frameScales, Real.exp_ne_zero, this.1.ne', this.2.ne']

theorem structureCoeff_orthonormalFrame (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i j k : Fin 4) :
    m.orthonormalFrame.structureCoeff i j k x = Real.exp (-m.logConformalFactor (planeComplexCoord x)) *
    (![![![0, 0, 0, 0], ![0, -derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![derivAlongImag m.logConformalFactor (planeComplexCoord x), 0, -derivAlongReal m.logConformalFactor (planeComplexCoord x), 0], ![0, 0, 0, -derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x)]],
      ![![0, derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0], ![0, derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0]],
      ![![-derivAlongImag m.logConformalFactor (planeComplexCoord x), 0, derivAlongReal m.logConformalFactor (planeComplexCoord x), 0], ![0, -derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x)]],
      ![![0, 0, 0, derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x)], ![0, 0, 0, 0], ![0, 0, 0, derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x)], ![0, 0, 0, 0]]] i j k : ℝ) := by
  have h := ((Fact.out : DiagonalFrameIdentities).structureCoeff_connectionCoeff_eq (differentiableAt_frameScales_comp_complexCoord hs hx) (frameScales_ne_zero hs hx) i j k).1
  simp only [← orthonormalFrame_eq_diagonalFrame] at h
  rw [h, directionalDeriv_frameScales_div_eq_logDerivFrameMatrix hs hx, directionalDeriv_frameScales_div_eq_logDerivFrameMatrix hs hx]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [logDerivFrameMatrix] <;> ring

theorem connectionCoeff_orthonormalFrame (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i j k : Fin 4) :
    m.orthonormalFrame.connectionCoeff i j k x = Real.exp (-m.logConformalFactor (planeComplexCoord x)) *
      ((if i = j then logDerivFrameMatrix m (planeComplexCoord x) k i else 0) - if i = k then logDerivFrameMatrix m (planeComplexCoord x) j i else 0) := by
  have h := ((Fact.out : DiagonalFrameIdentities).structureCoeff_connectionCoeff_eq (differentiableAt_frameScales_comp_complexCoord hs hx) (frameScales_ne_zero hs hx) i j k).2
  simp only [← orthonormalFrame_eq_diagonalFrame] at h
  rw [h]
  split_ifs <;> (try simp only [directionalDeriv_frameScales_div_eq_logDerivFrameMatrix hs hx]) <;> ring

@[simp] theorem quaternionMk_re (a b c d : ℝ) : (quaternionMk a b c d).re = a := rfl
@[simp] theorem quaternionMk_imI (a b c d : ℝ) : (quaternionMk a b c d).imI = b := rfl
@[simp] theorem quaternionMk_imJ (a b c d : ℝ) : (quaternionMk a b c d).imJ = c := rfl
@[simp] theorem quaternionMk_imK (a b c d : ℝ) : (quaternionMk a b c d).imK = d := rfl

theorem selfDualConnectionForm_orthonormalFrame (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i : Fin 4) :
    m.orthonormalFrame.selfDualConnectionForm x i = (Real.exp (-m.logConformalFactor (planeComplexCoord x)) / 2) •
    ![-derivAlongImag m.logConformalFactor (planeComplexCoord x) • imaginaryUnits 1, derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x) • imaginaryUnits 0 - derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x) • imaginaryUnits 2, derivAlongReal m.logConformalFactor (planeComplexCoord x) • imaginaryUnits 1,
      derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x) • imaginaryUnits 0 + derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x) • imaginaryUnits 2] i := by
  simp only [Frame.selfDualConnectionForm, connectionCoeff_orthonormalFrame hs hx, Fin.sum_univ_four]
  fin_cases i <;> ext <;> simp [logDerivFrameMatrix, quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem scalarCurvature_orthonormalFrame (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) : m.orthonormalFrame.scalarCurvature x = m.scalarCurvature (planeComplexCoord x) := by
  set y := complexEmbedding (planeComplexCoord x) with hy
  set w := x - y with hw
  have hpw : planeComplexCoord w = 0 := by rw [hw, complexCoord_eq_coe_complexCoordZeroTwo, map_sub, ← complexCoord_eq_coe_complexCoordZeroTwo, complexCoord_complexEmbedding, sub_self]
  have hyU : y ∈ planeComplexCoord ⁻¹' U := by simp [Set.mem_preimage, hy, complexCoord_complexEmbedding, hx]
  have hwf : ∀ v, m.orthonormalFrame (v + w) = m.orthonormalFrame v := fun v => by simp only [WarpedMetric.orthonormalFrame, complexCoord_add, hpw, add_zero]
  have iso : m.orthonormalFrame.IsLocalIsometry (planeComplexCoord ⁻¹' U) m.orthonormalFrame (planeComplexCoord ⁻¹' U) (fun v => v + w) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) :=
    { source_smoothOn := orthonormalFrame_isSmoothOn hs
      target_smoothOn := orthonormalFrame_isSmoothOn hs
      contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
      mapsTo := fun v hv => by simpa [Set.mem_preimage, complexCoord_add, hpw] using hv
      norm_frameChange_apply := fun _ _ _ => rfl
      fderiv_comp_frame_eq := fun v _ => by
        rw [fderiv_add_const, fderiv_id', hwf]; rfl }
  have h := ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq iso y hyU).2
  simp only [hw, add_sub_cancel] at h
  rw [← h]; rfl

end WarpedOrthonormalFrame
end MonopoleEquations
