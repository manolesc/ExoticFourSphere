import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrames
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalFrame

theorem mul_star_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem star_mul_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem isTransition_comp_leftRightMulCLM [hA : Fact LeftRightMulIsDoubleCover] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {p q : ℍ} (he : e.IsSmoothOn U)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    IsTransition (r := r) (s := s) (fun y => e y ∘L leftRightMulCLM p q) U e U id fun _ => (star p, star q, 1) := by
  obtain ⟨hmul, hone, horth, -⟩ := hA.out
  have hc1 : (leftRightMulCLM p q).comp (leftRightMulCLM (star p) (star q)) = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [← ContinuousLinearMap.mul_def, ← hmul, mul_star_eq_one_of_norm_eq_one hp, mul_star_eq_one_of_norm_eq_one hq, hone]; rfl
  have hc2 : (leftRightMulCLM (star p) (star q)).comp (leftRightMulCLM p q) = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [← ContinuousLinearMap.mul_def, ← hmul, star_mul_eq_one_of_norm_eq_one hp, star_mul_eq_one_of_norm_eq_one hq, hone]; rfl
  have hinv : (leftRightMulCLM p q).IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hc1 hc2
  refine ⟨⟨⟨he.isOpen, he.contDiffOn.clm_comp contDiffOn_const, fun x hx => (he.isInvertible x hx).comp hinv⟩,
    he, contDiffOn_id, Set.mapsTo_id U, ?_, ?_⟩, contDiffOn_const, ?_⟩
  · intro x _ v
    simp only [SpinGaugeMonoid.frameChange, star_star]
    exact (horth p q hp hq).1 v
  · intro x _
    simp [SpinGaugeMonoid.frameChange, fderiv_id']
  · intro x _
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext <;>
      simp [mul_star_eq_one_of_norm_eq_one hp, mul_star_eq_one_of_norm_eq_one hq, star_mul_eq_one_of_norm_eq_one hp, star_mul_eq_one_of_norm_eq_one hq]

theorem isTransition_comp_affine [hA : Fact LeftRightMulIsDoubleCover] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} (L : RealFourSpace ≃L[ℝ] RealFourSpace) (z : RealFourSpace)
    (he : e.IsSmoothOn U) :
    IsTransition (r := r) (s := s) (fun y => (L.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L e (z + L y))
      ((fun y => z + L y) ⁻¹' U) e U (fun y => z + L y) fun _ => 1 := by
  obtain ⟨-, hone, -⟩ := hA.out
  have hψ : ContDiff ℝ ∞ (fun y : RealFourSpace => z + L y) := contDiff_const.add L.contDiff
  have hO : ∀ x, SpinGaugeMonoid.frameChange (r := r) (s := s) (fun _ => (1 : SpinGaugeMonoid r s)) x = 1 := by
    intro x; simp [SpinGaugeMonoid.frameChange, hone]
  refine ⟨⟨⟨he.isOpen.preimage hψ.continuous,
      contDiffOn_const.clm_comp (he.contDiffOn.comp hψ.contDiffOn fun x hx => hx),
      fun x hx => ContinuousLinearMap.isInvertible_equiv.comp (he.isInvertible _ hx)⟩,
    he, hψ.contDiffOn, fun x hx => hx, ?_, ?_⟩, contDiffOn_const, fun x _ => one_mem _⟩
  · intro x _ v
    rw [hO]; rfl
  · intro x _
    rw [hO, fderiv_const_add, ContinuousLinearEquiv.fderiv]
    ext v
    simp

end DiagonalFrame
end MonopoleEquations
