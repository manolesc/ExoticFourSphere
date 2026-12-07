import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrames
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalFrame

theorem diagonalFrame_apply (h : Fin 4 → RealFourSpace → ℝ) (y v : RealFourSpace) (i : Fin 4) :
    diagonalFrame h y v i = h i y * v i := by
  simp [diagonalFrame]

theorem diagonalFrame_comp (h g : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) :
    diagonalFrame h y ∘L diagonalFrame g y = diagonalFrame (fun i y => h i y * g i y) y := by
  ext v i
  simp [diagonalFrame_apply, mul_assoc]

theorem diagonalFrame_eq_id_of_forall_eq_one (h : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) (hh : ∀ i, h i y = 1) :
    diagonalFrame h y = ContinuousLinearMap.id ℝ RealFourSpace := by
  ext v i
  simp [diagonalFrame_apply, hh]

theorem diagonalFrame_comp_diagonalFrame_inv (h : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) (hy : ∀ i, h i y ≠ 0) :
    diagonalFrame h y ∘L diagonalFrame (fun i y => (h i y)⁻¹) y = ContinuousLinearMap.id ℝ RealFourSpace := by
  rw [diagonalFrame_comp, diagonalFrame_eq_id_of_forall_eq_one]; intro i; simp [hy i]

theorem diagonalFrame_inv_comp_diagonalFrame (h : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) (hy : ∀ i, h i y ≠ 0) :
    diagonalFrame (fun i y => (h i y)⁻¹) y ∘L diagonalFrame h y = ContinuousLinearMap.id ℝ RealFourSpace := by
  rw [diagonalFrame_comp, diagonalFrame_eq_id_of_forall_eq_one]; intro i; simp [hy i]

theorem diagonalFrame_isInvertible (h : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) (hy : ∀ i, h i y ≠ 0) :
    (diagonalFrame h y).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (diagonalFrame_comp_diagonalFrame_inv h y hy) (diagonalFrame_inv_comp_diagonalFrame h y hy)

theorem coframe_diagonalFrame_apply (h : Fin 4 → RealFourSpace → ℝ) (y : RealFourSpace) (hy : ∀ i, h i y ≠ 0) (w : RealFourSpace) (k : Fin 4) :
    (diagonalFrame h).coframe y w k = w k / h k y := by
  rw [Frame.coframe, ContinuousLinearMap.inverse_eq (diagonalFrame_comp_diagonalFrame_inv h y hy) (diagonalFrame_inv_comp_diagonalFrame h y hy),
    diagonalFrame_apply, div_eq_inv_mul]

theorem basisVector_diagonalFrame (h : Fin 4 → RealFourSpace → ℝ) (i : Fin 4) :
    (diagonalFrame h).basisVector i = fun y => h i y • EuclideanSpace.single i (1 : ℝ) := by
  funext y; ext j
  simp only [Frame.basisVector, diagonalFrame_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> simp_all

theorem diagonalFrame_isSmoothOn {h : Fin 4 → RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hs : ∀ i, ContDiffOn ℝ ∞ (h i) U)
    (hn : ∀ i, ∀ x ∈ U, h i x ≠ 0) : (diagonalFrame h).IsSmoothOn U := by
  refine ⟨hU, ?_, fun x hx => diagonalFrame_isInvertible h x fun i => hn i x hx⟩
  exact contDiffOn_piLpCLM fun i => (hs i).smul contDiffOn_const

theorem directionalDeriv_diagonalFrame {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (h : Fin 4 → RealFourSpace → ℝ) (u : RealFourSpace → A) x i :
    (diagonalFrame h).directionalDeriv i u x = h i x • fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [Frame.directionalDeriv, basisVector_diagonalFrame, map_smul]

theorem volumeDensity_diagonalFrame (h : Fin 4 → RealFourSpace → ℝ) x : (diagonalFrame h).volumeDensity x = |∏ i, h i x|⁻¹ := by
  rw [Frame.volumeDensity, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (diagonalFrame h x : RealFourSpace →ₗ[ℝ] RealFourSpace) =
      Matrix.diagonal fun i => h i x := by
    ext a b
    simp [LinearMap.toMatrix_apply, diagonalFrame_apply, Matrix.diagonal_apply]
  rw [this, Matrix.det_diagonal]

end DiagonalFrame
end MonopoleEquations
