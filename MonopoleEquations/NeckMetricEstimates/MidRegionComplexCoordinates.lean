import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity

theorem complexStructure_apply (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  ext m
  fin_cases m <;> simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [firstComplexCoord]

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = ⟨v 2, v 3⟩ := by
  apply Complex.ext <;> simp [secondComplexCoord]

theorem realFourSpaceToComplexPair_snd_eq (v : RealFourSpace) : (realFourSpaceToComplexPair v).2 = secondComplexCoord v := by rw [secondComplexCoord_apply]; rfl

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) :
    ofComplexCoords l m v = WithLp.toLp 2 ![(l v).re, (l v).im, (m v).re, (m v).im] := by
  ext i; fin_cases i <;> simp [ofComplexCoords]

theorem firstComplexCoord_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : firstComplexCoord (ofComplexCoords l m v) = l v := by
  rw [firstComplexCoord_apply, ofComplexCoords_apply]; apply Complex.ext <;> simp

theorem secondComplexCoord_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : secondComplexCoord (ofComplexCoords l m v) = m v := by
  rw [secondComplexCoord_apply, ofComplexCoords_apply]; apply Complex.ext <;> simp

theorem secondComplexCoord_complexStructure (v : RealFourSpace) : secondComplexCoord (complexStructure v) = Complex.I * secondComplexCoord v := by
  rw [secondComplexCoord_apply, secondComplexCoord_apply, complexStructure_apply]; apply Complex.ext <;> simp

theorem norm_secondComplexCoord_complexStructure (v : RealFourSpace) : ‖secondComplexCoord (complexStructure v)‖ = ‖secondComplexCoord v‖ := by
  rw [secondComplexCoord_complexStructure, norm_mul, Complex.norm_I, one_mul]

theorem eq_of_complexCoords_eq (v w : RealFourSpace) (h1 : firstComplexCoord v = firstComplexCoord w) (h2 : secondComplexCoord v = secondComplexCoord w) : v = w := by
  rw [firstComplexCoord_apply, firstComplexCoord_apply] at h1; rw [secondComplexCoord_apply, secondComplexCoord_apply] at h2
  simp only [Complex.mk.injEq] at h1 h2
  ext i; fin_cases i
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2

theorem norm_sq_eq_add_norm_sq_complexCoords (v : RealFourSpace) : ‖v‖ ^ 2 = ‖firstComplexCoord v‖ ^ 2 + ‖secondComplexCoord v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), firstComplexCoord_apply, secondComplexCoord_apply,
    Complex.sq_norm, Complex.sq_norm, Fin.sum_univ_four]
  simp [Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

def projFirstPlane : RealFourSpace →L[ℝ] RealFourSpace := ofComplexCoords firstComplexCoord 0
def projSecondPlane : RealFourSpace →L[ℝ] RealFourSpace := ofComplexCoords 0 secondComplexCoord

theorem firstComplexCoord_projFirstPlane (v : RealFourSpace) : firstComplexCoord (projFirstPlane v) = firstComplexCoord v := firstComplexCoord_ofComplexCoords _ _ _
theorem secondComplexCoord_projFirstPlane (v : RealFourSpace) : secondComplexCoord (projFirstPlane v) = 0 := by simp [projFirstPlane, secondComplexCoord_ofComplexCoords]
theorem firstComplexCoord_projSecondPlane (v : RealFourSpace) : firstComplexCoord (projSecondPlane v) = 0 := by simp [projSecondPlane, firstComplexCoord_ofComplexCoords]
theorem secondComplexCoord_projSecondPlane (v : RealFourSpace) : secondComplexCoord (projSecondPlane v) = secondComplexCoord v := secondComplexCoord_ofComplexCoords _ _ _

theorem projFirstPlane_add_projSecondPlane (v : RealFourSpace) : projFirstPlane v + projSecondPlane v = v := by
  apply eq_of_complexCoords_eq
  · rw [map_add, firstComplexCoord_projFirstPlane, firstComplexCoord_projSecondPlane, add_zero]
  · rw [map_add, secondComplexCoord_projFirstPlane, secondComplexCoord_projSecondPlane, zero_add]

theorem norm_projSecondPlane (v : RealFourSpace) : ‖projSecondPlane v‖ = ‖secondComplexCoord v‖ := by
  have h := norm_sq_eq_add_norm_sq_complexCoords (projSecondPlane v)
  rw [firstComplexCoord_projSecondPlane, secondComplexCoord_projSecondPlane, norm_zero] at h
  have h' : ‖projSecondPlane v‖ ^ 2 = ‖secondComplexCoord v‖ ^ 2 := by simpa using h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

theorem secondComplexCoord_complexStructure_eq_zero (t : RealFourSpace) (ht : secondComplexCoord t = 0) : secondComplexCoord (complexStructure t) = 0 := by
  rw [secondComplexCoord_complexStructure, ht, mul_zero]

theorem isInvertible_of_injective_fourDim (T : RealFourSpace →L[ℝ] RealFourSpace) (h : Function.Injective T) : T.IsInvertible := by
  let e : RealFourSpace ≃ₗ[ℝ] RealFourSpace := LinearEquiv.ofInjectiveEndo T.toLinearMap h
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem inverse_apply_self_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (h : T.IsInvertible) (v : RealFourSpace) : T.inverse (T v) = v := by
  obtain ⟨e, rfl⟩ := h
  simp

theorem apply_inverse_self_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (h : T.IsInvertible) (v : RealFourSpace) : T (T.inverse v) = v := by
  obtain ⟨e, rfl⟩ := h
  simp

end MidRegionPositivity
end MonopoleEquations
