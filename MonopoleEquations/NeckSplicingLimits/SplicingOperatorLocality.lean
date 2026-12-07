import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleSplicingSum
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem eventually_affineMap_image_subset_ball {ι : Type} {l : Filter ι} {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace}
    {z₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : ShrinkingAffineChart l z lam L z₀ L₀) {Q : Set RealFourSpace} (hQ : IsCompact Q)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, affineRescale (z n) (lam n) (L n) '' Q ⊆ ball z₀ δ := by
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  have ht : Tendsto (fun n => ‖z n - z₀‖ + |lam n| * (‖L n‖ * R)) l
      (𝓝 (‖z₀ - z₀‖ + |(0 : ℝ)| * (‖L₀‖ * R))) :=
    ((h.tendsto_center.sub_const z₀).norm).add ((h.tendsto_scale_zero.abs).mul ((h.tendsto_linearPart.norm).mul_const R))
  simp only [sub_self, norm_zero, abs_zero, zero_mul, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_ball, dist_eq_norm]
  have e1 : affineRescale (z n) (lam n) (L n) y - z₀ = (z n - z₀) + lam n • L n y := by
    simp only [affineRescale]; abel
  rw [e1]
  refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt (add_le_add le_rfl ?_) hn)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((L n).le_opNorm_of_le (hR y hy)) (abs_nonneg _)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem firstOrderOperator_congr_of_eventuallyEq {e : Frame} {Γ : Connection W} {γ : Fin 4 → W →L[ℝ] W'} {u u' : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ u' x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]
theorem firstOrderOperator_const_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
end

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A u' x := by
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] (fun y => (u' y).fst) := h.mono fun y hy => by simp only [hy]
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] (fun y => (u' y).snd) := h.mono fun y hy => by simp only [hy]
  simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq h1, firstOrderOperator_congr_of_eventuallyEq h2]

theorem adjointChiralCodiffOperator_const_zero (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (fun _ => (0 : DeformationTargetFiber r s V)) x = 0 := by
  simp [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, firstOrderOperator_const_zero, orthogonalSumMk]

end BubbleSplicingSum
end MonopoleEquations
