import MonopoleEquations.WeightedAnalysis.CylinderModelComponents
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ExponentialProductFixedVectors

theorem exp_add_pi_smul_prodComplexStructure_apply (θ a b : ℝ) (x : GaugeAlgebraPair) :
    NormedSpace.exp ((θ + Real.pi) • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) x =
      -(NormedSpace.exp (θ • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) x) := by
  have e : (θ + Real.pi) • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1 = Real.pi • prodComplexStructure + (θ • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) := by
    rw [add_smul]; abel
  have hc : Commute (Real.pi • prodComplexStructure) (θ • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) :=
    ((((Commute.refl prodComplexStructure).smul_left _).smul_right _).add_right (((commute_prodComplexStructure_rotationProdMap 0).smul_left _).smul_right _)).add_right
      (((commute_prodComplexStructure_rotationProdMap 1).smul_left _).smul_right _)
  rw [e, exp_add_of_commute hc, ContinuousLinearMap.mul_apply, exp_smul_apply_of_mul_self_eq_neg_one prodComplexStructure_mul_self, cosAddSinMul_apply, Real.cos_pi, Real.sin_pi]
  simp

theorem exp_pi_div_two_smul_imaginaryUnitAction_apply (z : MatterSpace) : NormedSpace.exp ((Real.pi / 2) • imaginaryUnitAction 1) z = imaginaryUnitAction 1 z := by
  rw [exp_smul_apply_of_mul_self_eq_neg_one imaginaryUnitAction_one_mul_self, cosAddSinMul_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

theorem cos_pi_mul_ne_one (t : ℝ) (h : ∀ n : ℤ, t ≠ 2 * n) : Real.cos (Real.pi * t) ≠ 1 := by
  intro hc
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  apply h n
  have hp := Real.pi_pos
  have : Real.pi * (t - 2 * n) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

theorem add_sign_mul_two_mul_ne_two_mul (y e c : ℝ) (m0 : ℤ) (he : e = 1 / 10 ∨ e = -(1 / 10)) (hc : c = 2 * m0 + 1 - e)
    (hr : ∀ n : ℤ, 2 * y = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y - (2 * n + 1)|) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∀ k : ℤ, c + ε * (2 * y) ≠ 2 * k := by
  intro k hk
  have hae : |e| = 1 / 10 := by rcases he with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  rcases hε with rfl | rfl
  · rcases hr (k - m0 - 1) with h | h
    · push_cast at h; rcases he with rfl | rfl <;> linarith
    · push_cast at h
      have : 2 * y - (2 * (↑k - ↑m0 - 1) + 1) = e := by linarith
      rw [this, hae] at h; norm_num at h
  · rcases hr (m0 - k) with h | h
    · push_cast at h; rcases he with rfl | rfl <;> linarith
    · push_cast at h
      have : 2 * y - (2 * (↑m0 - ↑k) + 1) = -e := by linarith
      rw [this, abs_neg, hae] at h; norm_num at h

theorem ne_two_mul_of_le_abs_add_two_mul (κ q : ℝ) (hκ : 0 < κ) (h : ∀ n : ℤ, κ ≤ |q + 2 * n|) : ∀ k : ℤ, q ≠ 2 * k := by
  intro k hk
  have := h (-k)
  push_cast at this
  rw [hk, show (2 : ℝ) * k + 2 * -k = 0 by ring, abs_zero] at this
  linarith

end ExponentialProductFixedVectors
end MonopoleEquations
