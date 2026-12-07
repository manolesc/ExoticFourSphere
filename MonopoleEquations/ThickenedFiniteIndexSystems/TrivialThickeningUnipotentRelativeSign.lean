import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningInvertibleDeformation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem relativeSign_prodMap_add_unipotent_eq_one (hC : ApproximableIsClosedIdeal) {n : ℕ} (T : E →L[ℝ] F) (hT : T.IsInvertible) (Dm : RealCoordinateSpace n →L[ℝ] F) :
    relativeSign (T.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)) (T.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) +
      (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n) ∘L Dm) ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace n)) = 1 := by
  set Ti := T.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) with hTidef
  have hTi : Ti.IsInvertible := isInvertible_prodMap hT isInvertible_one
  set K := Ti.inverse ∘L ((ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n) ∘L Dm) ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace n))
    with hKdef
  have hW : Ti.inverse ∘L (Ti + (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n) ∘L Dm) ∘L
      ContinuousLinearMap.snd ℝ E (RealCoordinateSpace n)) = 1 + K := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [hKdef, hTi.inverse_apply_self]
  have hsnd : ∀ y : F, (Ti.inverse (y, 0)).2 = 0 := by
    intro y
    have h2 := congrArg Prod.snd (hTi.self_apply_inverse (y, 0))
    simpa [hTidef] using h2
  have hKK : ∀ z, K (K z) = 0 := by
    intro z
    have : (K z).2 = 0 := by simp [hKdef, hsnd]
    simp only [hKdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this ⊢
    rw [this]; simp only [map_zero]
  unfold relativeSign compactPerturbationSign
  rw [hW, if_pos]
  refine JoinedIn.ofLine (f := fun s : ℝ => 1 + s • K)
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (by simp) (by simp) ?_
  rintro _ ⟨s, -, rfl⟩
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse (g := 1 - s • K) ?_ ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    simp [hKK]
  · refine ContinuousLinearMap.ext fun z => ?_
    simp [hKK]
  · show IsFiniteRankLimit (1 + s • K - 1)
    rw [add_sub_cancel_left]
    exact isFiniteRankLimit_smul hC s (isFiniteRankLimit_clm_comp hC _ (isFiniteRankLimit_comp_clm hC _ (isFiniteRankLimit_of_finiteDimensional_domain hC _)))

end

end TrivialThickeningValidity
end MonopoleEquations
