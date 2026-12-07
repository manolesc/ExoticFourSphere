import MonopoleEquations.NeckSplicingLimits.FrameQuantityContinuity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem leftRightMulCLM_mul (p q p' q' : ℍ) : leftRightMulCLM (p * p') (q * q') = leftRightMulCLM p q * leftRightMulCLM p' q' := by
  ext1 v
  rw [ContinuousLinearMap.mul_apply, leftRightMulCLM_apply, leftRightMulCLM_apply, leftRightMulCLM_apply,
    LinearIsometryEquiv.symm_apply_apply, star_mul]
  simp only [mul_assoc]

theorem leftRightMulCLM_one : leftRightMulCLM 1 1 = 1 := by
  ext1 v; rw [leftRightMulCLM_apply, star_one, mul_one, one_mul, LinearIsometryEquiv.apply_symm_apply]; rfl

theorem mul_star_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 ∧ star p * p = 1 := by
  have h : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp]; norm_num
  refine ⟨?_, ?_⟩
  · rw [Quaternion.self_mul_star, h]; simp
  · rw [Quaternion.star_mul_self, h]; simp

theorem leftRightMulCLM_isInvertible {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := leftRightMulCLM (star p) (star q)) ?_ ?_
  · have := leftRightMulCLM_mul p q (star p) (star q)
    rw [(mul_star_eq_one_of_norm_eq_one hp).1, (mul_star_eq_one_of_norm_eq_one hq).1, leftRightMulCLM_one] at this
    exact this.symm
  · have := leftRightMulCLM_mul (star p) (star q) p q
    rw [(mul_star_eq_one_of_norm_eq_one hp).2, (mul_star_eq_one_of_norm_eq_one hq).2, leftRightMulCLM_one] at this
    exact this.symm

theorem continuous_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : Continuous (rescalingMap e z lam pq) := by
  unfold rescalingMap; fun_prop

theorem norm_rescalingMap_sub_le (e : Frame) (z : RealFourSpace) {lam : ℝ} {pq : ℍ × ℍ} (hu : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1)
    (hlam : 0 ≤ lam) (y : RealFourSpace) : ‖rescalingMap e z lam pq y - z‖ ≤ lam * (‖e z‖ * ‖y‖) := by
  simp only [rescalingMap, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam]
  gcongr
  calc ‖e z (leftRightMulCLM (star pq.1) (star pq.2) y)‖ ≤ ‖e z‖ * ‖leftRightMulCLM (star pq.1) (star pq.2) y‖ :=
        (e z).le_opNorm _
    _ = ‖e z‖ * ‖y‖ := by rw [norm_leftRightMulCLM (by rw [norm_star]; exact hu.1) (by rw [norm_star]; exact hu.2)]

theorem blowUpConfiguration_eq_blowUp (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (z : RealFourSpace) (lam : ℝ)
    (pq : ℍ × ℍ) : (blowUpConfiguration e A U z lam pq : LocalConfiguration r s V) = (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).blowUp P z lam pq := by
  simp only [blowUpConfiguration, LocalConfiguration.blowUp]
  congr 1
  funext y; simp

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem jetNormSq_mk (P : QuaternionicRepresentation r s V) (U : Set RealFourSpace) (e : Frame) (A : GaugePotential r s) (k : ℕ) (x : RealFourSpace) :
    (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).jetNormSq P k x =
      ∑ i, ∑ j, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y i j) x := by
  simp only [LocalConfiguration.jetNormSq, covariantDerivNormSq_zero, add_zero]; rfl

theorem fieldStrengthNormSq_mk_eq_jetNormSq_zero (P : QuaternionicRepresentation r s V) (U : Set RealFourSpace) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).fieldStrengthNormSq x = (LocalConfiguration.mk U e A 0 : LocalConfiguration r s V).jetNormSq P 0 x := by
  rw [jetNormSq_mk]; simp only [LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent, iteratedCovariantDerivNormSq_zero]

theorem fieldStrengthNormSq_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x := by
  unfold LocalConfiguration.fieldStrengthNormSq; positivity

end BlowUpFamily
end MonopoleEquations
