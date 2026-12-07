import MonopoleEquations.NeckMetricEstimates.PotentialFrameComplexStructure
import MonopoleEquations.NeckMetricEstimates.UniformDerivBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open UniformDerivBounds

theorem nearPotentialFrameBounds_of_uniformBounds [Fact PotentialFrameConnectionForm] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt]
    [Fact FrameBoundsOfUniformBounds] [Fact FrameConditionStableUnderTwoJetPerturbation] : NearPotentialFrameBounds := by
  intro ι k S w θ H c hc hθ hH hθl hHp
  have hθi := hasUniformDerivBounds_inverse hc hθ hθl
  obtain ⟨hHi, c1, hc1, hHil⟩ := hasUniformDerivBounds_inverseSqrt hc hH hHp
  obtain ⟨Cθ, hCθ, hθb⟩ := exists_norm_le_of_hasUniformDerivBounds hθ
  have hF : HasUniformDerivBounds k S 1 (fun i => frameOfMetric (θ i) (H i)) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_of_weight_le (hasUniformDerivBounds_bilinear (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) hθi hHi) 1 zero_le_one
      (fun i => by simp)) (fun i x => rfl)
  have hc1' : 0 < c1 / (Cθ + 1) := by positivity
  have hFl : ∀ i, ∀ x ∈ S i, ∀ v, c1 / (Cθ + 1) * ‖v‖ ≤ ‖frameOfMetric (θ i) (H i) x v‖ := by
    intro i x hx v
    have h1 := norm_le_mul_norm_inverse_apply hc (hθl i x hx) (hθb i x hx) (inverseSqrt (H i x) v)
    have h2 := hHil i x hx v
    show _ ≤ ‖(θ i x).inverse (inverseSqrt (H i x) v)‖
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hFB, -⟩ := frameBoundedOn_and_hasUniformDerivBounds_log_volumeDensity hc1' hF hFl
  refine ⟨hF, ⟨_, hc1', hFl⟩, hFB, ?_⟩
  intro u f a hk hsu hlev hlevl hf hua hθw hHw hfw
  have hc0 : 0 < min c 1 := lt_min hc one_pos
  have hLp : ∀ i, ∀ x ∈ S i, complexSecondDeriv (u i) x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (u i) x v, v⟫ :=
    fun i x hx => ⟨⟨((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear (hsu i x hx)).1, fun v hv =>
      lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)) (hlevl i x hx v)⟩, hlevl i x hx⟩
  obtain ⟨hLi, c2, hc2, hLil⟩ := hasUniformDerivBounds_inverseSqrt hc hlev hLp
  have hθ2 := hasUniformDerivBounds_of_le_order hθ hk
  have hH2 := hasUniformDerivBounds_of_le_order hH hk
  have hd1 : HasUniformDerivBounds 2 S w (fun i x => (θ i x).inverse - (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse) :=
    hasUniformDerivBounds_inverse_sub (F' := fun _ _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) hc0 hθ2
      (fun i x hx v => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        (hθl i x hx v)) (hasUniformDerivBounds_const 1)
      (fun i x hx v => by
        rw [ContinuousLinearMap.one_apply]; exact mul_le_of_le_one_left (norm_nonneg v) (min_le_right c 1))
      hθw
  have hd2 := hasUniformDerivBounds_of_weight_le (w' := w) (hasUniformDerivBounds_bilinear (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) hd1 (hasUniformDerivBounds_of_le_order hHi hk)) 1 zero_le_one
    (fun i => by simp)
  have hd3 := hasUniformDerivBounds_inverseSqrt_sub hc hH2 hHp hlev hLp hHw
  have hd : HasUniformDerivBounds 2 S w (fun i y => potentialFrame (u i) y - frameOfMetric (θ i) (H i) y) := by
    refine hasUniformDerivBounds_congr (hasUniformDerivBounds_neg (hasUniformDerivBounds_add hd2 hd3)) (fun i y => ?_)
    ext1 v
    simp only [potentialFrame, frameOfMetric, inverse_one, ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_apply]
    abel
  obtain ⟨-, hlv⟩ := frameBoundedOn_and_hasUniformDerivBounds_log_volumeDensity (e := fun i => potentialFrame (u i)) hc2 hLi hLil
  have hfe : HasUniformDerivBounds 2 S 1 (fun i y => Real.log ((potentialFrame (u i)).volumeDensity y) - u i y + a i) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_sub hlv hua) (fun i y => by ring)
  have hff : HasUniformDerivBounds 2 S w (fun i y => (Real.log ((potentialFrame (u i)).volumeDensity y) - u i y + a i) - f i y) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_neg hfw) (fun i y => by ring)
  obtain ⟨KL0⟩ := (inferInstance : Fact FrameConditionStableUnderTwoJetPerturbation)
  unfold FrameConditionStableUnderTwoJetPerturbation at KL0
  obtain ⟨C, hC, hK⟩ := KL0 (ι := Σ i, S i) (fun p => p.2.1) (fun p => w p.1) (fun _ => 0)
    (fun p => potentialFrame (u p.1)) (fun p => frameOfMetric (θ p.1) (H p.1))
    (fun p y => Real.log ((potentialFrame (u p.1)).volumeDensity y) - u p.1 y + a p.1) (fun p => f p.1)
    (min c2 (c1 / (Cθ + 1))) (lt_min hc2 hc1') (hasUniformDerivBounds_two_singleton hLi le_rfl) (hasUniformDerivBounds_two_singleton hF hk)
    (fun p v => ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v))
        (hLil p.1 p.2.1 p.2.2 v),
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)) (hFl p.1 p.2.1 p.2.2 v)⟩)
    (hasUniformDerivBounds_two_singleton hfe le_rfl) (hasUniformDerivBounds_two_singleton hf le_rfl) (hasUniformDerivBounds_two_singleton hd le_rfl) (hasUniformDerivBounds_two_singleton hff le_rfl)
    (fun p => potentialFrameParallelComplexStructure (u p.1) p.2.1 (a p.1) (hsu _ _ p.2.2) (hLp _ _ p.2.2).1)
  refine ⟨C, hC, fun i x hx => ?_⟩
  have := hK ⟨i, x, hx⟩
  simp only [zero_add] at this
  exact this

instance instFactNearPotentialFrameBounds
    [Fact PotentialFrameConnectionForm] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact FrameConditionStableUnderTwoJetPerturbation] :
    Fact NearPotentialFrameBounds := ⟨nearPotentialFrameBounds_of_uniformBounds⟩

end MonopoleEquations
