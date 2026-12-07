import MonopoleEquations.BubblingCompactness.IsometryMatrixDeterminant
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescalingCovariantDeriv

variable {e : Frame} {z : RealFourSpace} {lam : ℝ} {L O : RealFourSpace →L[ℝ] RealFourSpace} {U : Set RealFourSpace}

theorem isInvertible_of_norm_map (hO : ∀ v, ‖O v‖ = ‖v‖) : O.IsInvertible :=
  ⟨((⟨O.toLinearMap, hO⟩ : RealFourSpace →ₗᵢ[ℝ] RealFourSpace).toLinearIsometryEquiv rfl).toContinuousLinearEquiv,
    by ext v; rfl⟩

theorem isInvertible_inverse (hL : L.IsInvertible) : L.inverse.IsInvertible := by
  obtain ⟨Le, rfl⟩ := hL
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearMap.isInvertible_equiv

theorem frame_isSmoothOn_comp_affine (he : e.IsSmoothOn U) (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) :
    Frame.IsSmoothOn (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      ((fun y => z + lam • L y) ⁻¹' U) where
  isOpen := he.isOpen.preimage (by fun_prop)
  contDiffOn := by
    have h1 : ContDiffOn ℝ ∞ (fun y => e (z + lam • L y)) ((fun y => z + lam • L y) ⁻¹' U) :=
      he.contDiffOn.comp (by fun_prop : ContDiff ℝ ∞ fun y : RealFourSpace => z + lam • L y).contDiffOn
        (fun y hy => hy)
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  isInvertible := fun y hy => (isInvertible_inverse hL).comp ((he.isInvertible _ hy).comp (isInvertible_of_norm_map hO))

theorem volumeDensity_comp_affine (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) (y : RealFourSpace) :
    Frame.volumeDensity (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) y = |L.det| * e.volumeDensity (z + lam • L y) := by
  obtain ⟨Le, rfl⟩ := hL
  have hO1 := abs_det_eq_one_of_norm_map hO
  simp only [Frame.volumeDensity, ContinuousLinearMap.inverse_equiv]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rw [ContinuousLinearMap.det] at hO1
  have : LinearMap.det (Le.symm : RealFourSpace →L[ℝ] RealFourSpace).toLinearMap = (LinearMap.det (Le : RealFourSpace →L[ℝ] RealFourSpace).toLinearMap)⁻¹ :=
    ContinuousLinearEquiv.det_coe_symm Le
  rw [this, abs_mul, abs_mul, hO1, abs_inv]
  simp only [ContinuousLinearMap.det, mul_one, mul_inv, inv_inv]

end AffineRescalingCovariantDeriv
end MonopoleEquations
