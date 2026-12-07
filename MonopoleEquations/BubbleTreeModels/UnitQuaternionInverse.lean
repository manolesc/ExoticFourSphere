import MonopoleEquations.BubbleTreeModels.LocalModelDensityAtomDecomposition
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

section
variable [hA : Fact LeftRightMulIsDoubleCover]
theorem star_mul_self_and_mul_star_of_norm_eq_one {p : ℍ} (h : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]
  simp
theorem leftRightMulCLM_comp_star_eq_id {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = .id ℝ RealFourSpace ∧ leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = .id ℝ RealFourSpace := by
  obtain ⟨hm, h1, -⟩ := hA.out
  constructor
  · change leftRightMulCLM p q * _ = 1
    rw [← hm, (star_mul_self_and_mul_star_of_norm_eq_one hp).2, (star_mul_self_and_mul_star_of_norm_eq_one hq).2, h1]
  · change leftRightMulCLM _ _ * leftRightMulCLM p q = 1
    rw [← hm, (star_mul_self_and_mul_star_of_norm_eq_one hp).1, (star_mul_self_and_mul_star_of_norm_eq_one hq).1, h1]
theorem norm_quaternionComponent_eq_one (h : GaugeGroup 1 0) : ‖h.1.1 0‖ = 1 := BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one h
theorem inverse_linearPart_apply {r s k : ℕ} {V : Type} (Λ : ChartPotentialData r s V k) (ξ : BubbleParameters r s) (h0 : ξ.2.1 ≠ 0)
    (hi : (Λ.frame ξ.1).IsInvertible) (u : RealFourSpace) :
    (Λ.linearPart ξ).inverse u = ξ.2.1⁻¹ • leftRightMulCLM (star (ξ.2.2.1.1.1 0)) 1 ((Λ.frame ξ.1).inverse u) := by
  have hn := norm_quaternionComponent_eq_one ξ.2.2.1
  have hc := leftRightMulCLM_comp_star_eq_id hn (norm_one (α := ℍ))
  rw [star_one] at hc
  obtain ⟨E, hE⟩ := hi
  have : (Λ.linearPart ξ).inverse =
      ξ.2.1⁻¹ • (leftRightMulCLM (star (ξ.2.2.1.1.1 0)) 1 ∘L (Λ.frame ξ.1).inverse) := by
    apply ContinuousLinearMap.inverse_eq
    · ext1 v
      have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (E.symm v)) hc.1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
    · ext1 v
      have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) hc.2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
  rw [this]; rfl
theorem norm_leftRightMulCLM_star_one_le_one (h : GaugeGroup 1 0) : ‖leftRightMulCLM (star (h.1.1 0)) 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [(hA.out.2.2.1 _ 1 (by rw [norm_star]; exact norm_quaternionComponent_eq_one h) norm_one).1 v, one_mul]
end

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}
theorem boundedWithLinearDistBoundWhere_of_forall_not {W : Type} [SeminormedAddCommGroup W] {f : A → Θ → W} (h : ∀ θ, ∀ x ∈ U, ¬ G x θ) :
    BoundedWithLinearDistBoundWhere U G f := ⟨0, 0, le_rfl, le_rfl, fun θ x hx _ _ q _ => absurd q (h θ x hx)⟩

end MonopoleEquations.WeightDistControl
