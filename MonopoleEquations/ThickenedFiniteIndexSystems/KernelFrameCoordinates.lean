import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrthonormalKernelFrame
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (Θ : EquivariantKernelBundle X Y G Λ H)

theorem eq_sum_smul_single {r : ℕ} (v : RealCoordinateSpace r) : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
  have := (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at this
  exact this.symm

theorem inner_frameCoordinates {r : ℕ} (t : ℝ) (φ : RealCoordinateSpace r →L[ℝ] Λ) (v : RealCoordinateSpace r) (ξ : Λ) :
    ⟪v, Θ.frameCoordinates t φ ξ⟫ = Θ.innerProduct t (φ v) ξ := by
  conv_rhs => rw [eq_sum_smul_single v]
  simp [EquivariantKernelBundle.frameCoordinates, inner_sum, inner_smul_right, EuclideanSpace.inner_single_right, map_sum,
    map_smul, mul_comm]

theorem frameCoordinates_apply_frame {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) (v : RealCoordinateSpace r) :
    Θ.frameCoordinates t φ (φ v) = v := by
  refine ext_inner_left ℝ fun w => ?_
  rw [inner_frameCoordinates, h.2]

theorem frameCoordinates_comp_frame {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) :
    Θ.frameCoordinates t φ ∘L φ = 1 := by
  ext1 v; simp [frameCoordinates_apply_frame Θ h v]

theorem kernelOperator_apply_frame_eq_zero {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) (v : RealCoordinateSpace r) :
    Θ.kernelOperator t x (φ v) = 0 := by
  have : φ v ∈ (Θ.kernelOperator t x).ker := h.1 ▸ LinearMap.mem_range_self _ v
  simpa using this

theorem exists_frame_apply_eq_of_mem_kernel {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) {ξ : Λ}
    (hξ : Θ.kernelOperator t x ξ = 0) : ∃ v, φ v = ξ := by
  have : ξ ∈ (Θ.kernelOperator t x).ker := by simpa using hξ
  rw [← h.1] at this
  simpa using this

theorem frame_frameCoordinates_and_norm_sq {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) {ξ : Λ}
    (hξ : Θ.kernelOperator t x ξ = 0) : φ (Θ.frameCoordinates t φ ξ) = ξ ∧ ‖Θ.frameCoordinates t φ ξ‖ ^ 2 = Θ.innerProduct t ξ ξ := by
  obtain ⟨v, rfl⟩ := exists_frame_apply_eq_of_mem_kernel Θ h hξ
  rw [frameCoordinates_apply_frame Θ h, h.2, real_inner_self_eq_norm_sq]
  exact ⟨rfl, rfl⟩

theorem isInvertible_prod_kernelOperator_frameCoordinates [CompleteSpace Λ] [CompleteSpace H] {r : ℕ} {t : ℝ} {x : X}
    {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ) (hs : Function.Surjective (Θ.kernelOperator t x)) :
    ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).IsInvertible := by
  have hinj : ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).ker = ⊥ := by
    rw [eq_bot_iff]
    intro ξ hξ
    have h1 : Θ.kernelOperator t x ξ = 0 ∧ Θ.frameCoordinates t φ ξ = 0 := by simpa [Prod.ext_iff] using hξ
    have := (frame_frameCoordinates_and_norm_sq Θ h h1.1).1
    rw [h1.2, map_zero] at this
    simp [← this]
  have hsurj : ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, a⟩ -
    obtain ⟨ξ₁, hξ₁⟩ := hs y
    refine ⟨ξ₁ + φ (a - Θ.frameCoordinates t φ ξ₁), ?_⟩
    simp [hξ₁, kernelOperator_apply_frame_eq_zero Θ h, frameCoordinates_apply_frame Θ h]
  exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end OrthonormalKernelFrame
end MonopoleEquations
