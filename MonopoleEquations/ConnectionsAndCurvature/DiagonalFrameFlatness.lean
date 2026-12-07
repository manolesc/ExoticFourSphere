import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameConnectionCoefficients
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalFrame

theorem hasFDerivAt_comp_coord {f : ℝ → ℝ} {x : RealFourSpace} (b : Fin 4) (hf : DifferentiableAt ℝ f (x b)) :
    HasFDerivAt (fun y : RealFourSpace => f (y b))
      (deriv f (x b) • (PiLp.proj 2 (fun _ : Fin 4 => ℝ) b : RealFourSpace →L[ℝ] ℝ)) x :=
  hf.hasDerivAt.comp_hasFDerivAt x (PiLp.proj 2 (fun _ : Fin 4 => ℝ) b).hasFDerivAt

theorem diagonalFrame_directionalDeriv_eq_zero_of_ne {f : Fin 4 → ℝ → ℝ} {x : RealFourSpace} {a b : Fin 4} (hab : a ≠ b)
    (hf : DifferentiableAt ℝ (f b) (x b)) :
    (diagonalFrame fun i y => f i (y i)).directionalDeriv a (fun y => f b (y b)) x = 0 := by
  rw [directionalDeriv_diagonalFrame, (hasFDerivAt_comp_coord b hf).fderiv]
  simp [PiLp.single_apply, Ne.symm hab]

theorem diagonalFrame_structureCoeff_eq_zero {f : Fin 4 → ℝ → ℝ} {x : RealFourSpace} (hx : ∀ i, DifferentiableAt ℝ (f i) (x i) ∧ f i (x i) ≠ 0)
    (i j k : Fin 4) : (diagonalFrame fun i y => f i (y i)).structureCoeff i j k x = 0 := by
  have hd : ∀ i, DifferentiableAt ℝ (fun y : RealFourSpace => f i (y i)) x :=
    fun i => (hasFDerivAt_comp_coord i (hx i).1).differentiableAt
  rw [structureCoeff_diagonalFrame hd fun i => (hx i).2]
  by_cases hjk : j = k <;> by_cases hik : i = k
  · subst hjk; subst hik; simp
  · subst hjk; simp [hik, diagonalFrame_directionalDeriv_eq_zero_of_ne hik (hx _).1]
  · subst hik; simp [hjk, diagonalFrame_directionalDeriv_eq_zero_of_ne hjk (hx _).1]
  · simp [hjk, hik]

theorem diagonalFrame_connectionCoeff_eq_zero {f : Fin 4 → ℝ → ℝ} {x : RealFourSpace}
    (hx : ∀ i, DifferentiableAt ℝ (f i) (x i) ∧ f i (x i) ≠ 0)
    (i j k : Fin 4) : (diagonalFrame fun i y => f i (y i)).connectionCoeff i j k x = 0 := by
  simp [Frame.connectionCoeff, diagonalFrame_structureCoeff_eq_zero hx]

theorem diagonalFrame_flat_of_isOpen {f : Fin 4 → ℝ → ℝ} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (f i) (x i) ∧ f i (x i) ≠ 0) : ∀ x ∈ U,
    (∀ i j k, (diagonalFrame fun i y => f i (y i)).structureCoeff i j k x = 0 ∧
      (diagonalFrame fun i y => f i (y i)).connectionCoeff i j k x = 0) ∧
    (∀ i, (diagonalFrame fun i y => f i (y i)).selfDualConnectionForm x i = 0 ∧
      (diagonalFrame fun i y => f i (y i)).antiSelfDualConnectionForm x i = 0) ∧
    ∀ i j k l, (diagonalFrame fun i y => f i (y i)).curvatureTensor x i j k l = 0 := by
  intro x hx
  set e := diagonalFrame fun i y => f i (y i) with he
  have hl0 : ∀ y ∈ U, ∀ i j k, e.connectionCoeff i j k y = 0 := fun y hy => diagonalFrame_connectionCoeff_eq_zero fun i => hf i y hy
  refine ⟨fun i j k => ⟨diagonalFrame_structureCoeff_eq_zero (fun i => hf i x hx) i j k, hl0 x hx i j k⟩,
    fun i => ⟨by simp [Frame.selfDualConnectionForm, hl0 x hx], by simp [Frame.antiSelfDualConnectionForm, hl0 x hx]⟩, ?_⟩
  have hl : ∀ y ∈ U, e.torsionFreeMetricConnection y = 0 := by
    intro y hy
    funext i
    ext w m
    simp [Frame.torsionFreeMetricConnection, Connection.cotangentTensor, hl0 y hy]
  have hev : ∀ j, (fun y => e.torsionFreeMetricConnection y j) =ᶠ[𝓝 x] fun _ => 0 := fun j => by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [hl y hy]
  intro i j k l
  rw [Frame.curvatureTensor, curvature, Frame.directionalDeriv_congr (hev j), Frame.directionalDeriv_congr (hev i), hl x hx]
  simp

end DiagonalFrame
end MonopoleEquations
