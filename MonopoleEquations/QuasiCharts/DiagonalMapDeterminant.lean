import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ModelFrameChange
open TubeModelGeometry

def diagonalCLM (a b c d : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => ![a, b, c, d] i • piLpProj ℝ i

theorem diagonalCLM_apply (a b c d : ℝ) (v : RealFourSpace) :
    diagonalCLM a b c d v = WithLp.toLp 2 ![a * v 0, b * v 1, c * v 2, d * v 3] := by
  ext i; fin_cases i <;> simp [diagonalCLM]

theorem diagonalCLM_comp (a b c d a' b' c' d' : ℝ) :
    diagonalCLM a b c d ∘L diagonalCLM a' b' c' d' = diagonalCLM (a * a') (b * b') (c * c') (d * d') := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [diagonalCLM_apply] <;> ring

theorem diagonalCLM_one : diagonalCLM 1 1 1 1 = ContinuousLinearMap.id ℝ RealFourSpace := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [diagonalCLM_apply]

theorem diagonalCLM_eq_sum (a b c d : ℝ) : diagonalCLM a b c d =
    a • ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1 : RealFourSpace)) ∘L piLpProj ℝ (0 : Fin 4)) +
    b • ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1 : RealFourSpace)) ∘L piLpProj ℝ (1 : Fin 4)) +
    c • ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 2 1 : RealFourSpace)) ∘L piLpProj ℝ (2 : Fin 4)) +
    d • ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 3 1 : RealFourSpace)) ∘L piLpProj ℝ (3 : Fin 4)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [diagonalCLM_apply]

theorem piLpCLM_eq_sum (A B C D : RealFourSpace →L[ℝ] ℝ) : (piLpCLM ![A, B, C, D] : RealFourSpace →L[ℝ] RealFourSpace) =
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1 : RealFourSpace)) ∘L A +
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1 : RealFourSpace)) ∘L B +
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 2 1 : RealFourSpace)) ∘L C +
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 3 1 : RealFourSpace)) ∘L D := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp

abbrev standardBasis : Module.Basis (Fin 4) ℝ RealFourSpace := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem det_eq_det_matrix (f : RealFourSpace →L[ℝ] RealFourSpace) :
    f.det = (Matrix.of fun i j : Fin 4 => f (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix standardBasis]
  congr 1

theorem det_diagonalCLM (a b c d : ℝ) : (diagonalCLM a b c d).det = a * b * c * d := by
  rw [det_eq_det_matrix]
  have : (Matrix.of fun i j : Fin 4 => diagonalCLM a b c d (EuclideanSpace.single j 1) i) =
      Matrix.diagonal ![a, b, c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalCLM_apply]
  rw [this, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [mul_assoc]

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_comp]

theorem det_id : (ContinuousLinearMap.id ℝ RealFourSpace).det = 1 := by
  simp [ContinuousLinearMap.det]

theorem isInvertible_of_det_ne_zero {f : RealFourSpace →L[ℝ] RealFourSpace} (h : f.det ≠ 0) : f.IsInvertible := by
  refine ⟨(LinearMap.equivOfDetNeZero (f : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem isInvertible_inverse {f : RealFourSpace →L[ℝ] RealFourSpace} (h : f.IsInvertible) : f.inverse.IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact ⟨e.symm, rfl⟩

theorem det_inverse {f : RealFourSpace →L[ℝ] RealFourSpace} (h : f.IsInvertible) : f.inverse.det = f.det⁻¹ := by
  have h1 : f.inverse.det * f.det = 1 := by
    rw [← det_comp, h.inverse_comp_self, det_id]
  exact eq_inv_of_mul_eq_one_left h1

theorem diagonalCLM_isInvertible {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (diagonalCLM a b c d).IsInvertible := by
  apply isInvertible_of_det_ne_zero; rw [det_diagonalCLM]; positivity

theorem complexStructure_apply (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  ext m
  fin_cases m <;> simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

abbrev evenCoordReflection : RealFourSpace →L[ℝ] RealFourSpace := diagonalCLM (-1) 1 (-1) 1

theorem evenCoordReflection_apply (v : RealFourSpace) : evenCoordReflection v = negPlaneInvolution v := by
  ext i; fin_cases i <;> simp [diagonalCLM_apply, negPlaneInvolution]

theorem evenCoordReflection_comp_self : evenCoordReflection ∘L evenCoordReflection = ContinuousLinearMap.id ℝ RealFourSpace := by
  rw [diagonalCLM_comp, ← diagonalCLM_one]; norm_num

theorem evenCoordReflection_comp_diagonalCLM (a b c d : ℝ) : evenCoordReflection ∘L diagonalCLM a b c d = diagonalCLM a b c d ∘L evenCoordReflection := by
  rw [diagonalCLM_comp, diagonalCLM_comp]; congr 1 <;> ring

theorem isOrientedOrthogonalNormalizingIf_id : IsOrientedOrthogonalNormalizingIf (ContinuousLinearMap.id ℝ RealFourSpace) True := by
  refine ⟨fun v => rfl, by rw [det_id]; norm_num, fun _ => Or.inl fun v => rfl⟩

theorem complexStructureSign_id : complexStructureSign (ContinuousLinearMap.id ℝ RealFourSpace) = 1 := by
  simp [complexStructureSign, complexStructure_apply, EuclideanSpace.norm_eq, Fin.sum_univ_four]

theorem isOrientedOrthogonalNormalizingIf_evenCoordReflection : IsOrientedOrthogonalNormalizingIf evenCoordReflection True := by
  refine ⟨fun v => ?_, by rw [det_diagonalCLM]; norm_num, fun _ => Or.inr fun v => ?_⟩
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [diagonalCLM_apply, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [diagonalCLM_apply, complexStructure_apply]

theorem complexStructureSign_evenCoordReflection : complexStructureSign evenCoordReflection = -1 := by
  simp [complexStructureSign, complexStructure_apply, PiLp.inner_apply, Fin.sum_univ_four, diagonalCLM_apply]

theorem frameChange_eq_of_comp_eq {e e' : Frame} {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace} {L M : RealFourSpace →L[ℝ] RealFourSpace} (hφ : fderiv ℝ φ y = L)
    (hinv : (e' (φ y)).IsInvertible) (h : e' (φ y) ∘L M = L ∘L e y) : TubeModelGeometry.frameChange e e' φ y = M := by
  show (e' (φ y)).inverse ∘L fderiv ℝ φ y ∘L e y = M
  rw [hφ, ← h, ← ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self, ContinuousLinearMap.id_comp]

end ModelFrameChange
end MonopoleEquations
