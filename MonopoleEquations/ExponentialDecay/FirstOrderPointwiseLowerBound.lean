import MonopoleEquations.ExponentialDecay.ImaginaryUnitMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace AdjointMatterCovariantDeriv
open PlanarFieldEquations

theorem pointwise_lowerBound_of_firstOrder_eq (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (H : bifundamentalDoubletFirstRep.BracketIdentities) {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f)
    (v : MatterSpace) (a₁ a₃ : GaugeAlgebra) (n₁ n₂ : MatterSpace) {e P Q : ℝ} (he : 0 < e) (hP : 0 < P) (hQ : 0 < Q)
    (dP₁ dP₂ dg₁ dg₂ L₁ L₂ : ℝ)
    (hg₁ : dg₁ * P = e * Q * (L₁ * P - dP₁)) (hg₂ : dg₂ * P = e * Q * (L₂ * P - dP₂))
    (hD : n₁ - imaginaryUnitAction 1 n₂ = -(1 / 2 : ℝ) • (L₁ • v - L₂ • imaginaryUnitAction 1 v) + e • (imaginaryUnitAction 0 (infinitesimalRepresentation a₁ v) + imaginaryUnitAction 2 (infinitesimalRepresentation a₃ v))) :
    -(Q / P * (dP₁ ^ 2 + dP₂ ^ 2) * ‖v‖ ^ 2) / 8 ≤
      -couplingWeightedInner t (P • a₁) (InfinitesimalGaugeAlgebra.bracket (-(e ^ 2) • (InfinitesimalGaugeAlgebra.bracket a₃ a₁ - scaledPolarizedMomentMap t v v 1)) (Q • a₃)) +
      (dg₁ * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (P • a₁) v), v⟫ + 2 * (e * Q) * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (P • a₁) v), n₁⟫) -
      (dg₂ * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (P • a₁) v), v⟫ + 2 * (e * Q) * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (P • a₁) v), n₂⟫) := by
  have ht0 : ∀ f, t f ≠ 0 := fun f => (ht f).ne'
  set y := infinitesimalRepresentation a₁ v with hy_def
  set w₃ := infinitesimalRepresentation a₃ v with hw_def
  set C := InfinitesimalGaugeAlgebra.bracket a₃ a₁ with hC_def
  have hy : infinitesimalRepresentation (P • a₁) v = P • y := by simp [y, map_smul]
  have hF : -couplingWeightedInner t (P • a₁) (InfinitesimalGaugeAlgebra.bracket (-(e ^ 2) • (C - scaledPolarizedMomentMap t v v 1)) (Q • a₃)) =
      e ^ 2 * Q * P * (couplingWeightedInner t C C - ⟪imaginaryUnitAction 1 (infinitesimalRepresentation C v), v⟫) := by
    rw [couplingWeightedInner_bracket_right_cyclic, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_smul, ← hC_def]
    rw [couplingWeightedInner_smul_left, couplingWeightedInner_smul_right, couplingWeightedInner_sub_left, couplingWeightedInner_comm t (scaledPolarizedMomentMap t v v 1) C, couplingWeightedInner_scaledPolarizedMomentMap ht0]
    ring
  have hinner : ⟪imaginaryUnitAction 1 (infinitesimalRepresentation C v), v⟫ = -2 * ⟪imaginaryUnitAction 1 y, w₃⟫ := by
    rw [hC_def, gaugeAction_bracket_apply hV H, map_sub, inner_sub_left, ← gaugeAction_imaginaryUnitAction_comm hV H, inner_gaugeAction_left hV H,
      inner_imaginaryUnitAction_gaugeAction_symm hV H 1 a₁ w₃ v]
    ring
  have hn : ⟪imaginaryUnitAction 0 y, n₁⟫ - ⟪imaginaryUnitAction 2 y, n₂⟫ =
      -(1 / 2) * (L₁ * ⟪imaginaryUnitAction 0 y, v⟫ - L₂ * ⟪imaginaryUnitAction 2 y, v⟫) + e * (‖y‖ ^ 2 - ⟪imaginaryUnitAction 1 y, w₃⟫) := by
    have h1 : ⟪imaginaryUnitAction 0 y, n₁ - imaginaryUnitAction 1 n₂⟫ = ⟪imaginaryUnitAction 0 y, n₁⟫ - ⟪imaginaryUnitAction 2 y, n₂⟫ := by
      rw [inner_sub_right, inner_imaginaryUnitAction_right hV 1, imaginaryUnitAction_one_zero_apply hV, inner_neg_left]; ring
    rw [← h1, hD, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_add_right, inner_imaginaryUnitAction_right hV 1 (imaginaryUnitAction 0 y), imaginaryUnitAction_one_zero_apply hV, inner_neg_left, inner_imaginaryUnitAction_imaginaryUnitAction hV,
      inner_imaginaryUnitAction_right hV 2 (imaginaryUnitAction 0 y), imaginaryUnitAction_two_zero_apply hV, real_inner_self_eq_norm_sq]
    ring
  set X₀ := ⟪imaginaryUnitAction 0 y, v⟫ with hX₀
  set X₂ := ⟪imaginaryUnitAction 2 y, v⟫ with hX₂
  set K := ⟪imaginaryUnitAction 1 y, w₃⟫ with hK
  have hIC : 0 ≤ couplingWeightedInner t C C := couplingWeightedInner_self_nonneg ht C
  set A := e ^ 2 * Q * P with hA_def
  have hA : 0 < A := by positivity
  have key : 0 ≤ 16 * A ^ 2 * ‖y‖ ^ 2 + 8 * A * (e * Q * (-dP₁ * X₀ + dP₂ * X₂)) +
      (e * Q) ^ 2 * (dP₁ ^ 2 + dP₂ ^ 2) * ‖v‖ ^ 2 := by
    have h0 := real_inner_self_nonneg (x := (4 * A) • y + (e * Q) • (dP₁ • imaginaryUnitAction 0 v - dP₂ • imaginaryUnitAction 2 v))
    have e0 : ⟪y, imaginaryUnitAction 0 v⟫ = -X₀ := by rw [hX₀, inner_imaginaryUnitAction_left hV]; ring
    have e2 : ⟪y, imaginaryUnitAction 2 v⟫ = -X₂ := by rw [hX₂, inner_imaginaryUnitAction_left hV]; ring
    have o1 := inner_imaginaryUnitAction_zero_two_self hV v
    have o2 : ⟪imaginaryUnitAction 2 v, imaginaryUnitAction 0 v⟫ = 0 := by rw [real_inner_comm]; exact o1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, RCLike.conj_to_real, inner_imaginaryUnitAction_imaginaryUnitAction hV, o1, o2] at h0
    rw [real_inner_comm y (imaginaryUnitAction 0 v), real_inner_comm y (imaginaryUnitAction 2 v), e0, e2, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h0
    nlinarith [h0]
  have hid : 8 * A * (A * couplingWeightedInner t C C + 2 * A * ‖y‖ ^ 2 + e * Q * (-dP₁ * X₀ + dP₂ * X₂) +
      Q / P * (dP₁ ^ 2 + dP₂ ^ 2) * ‖v‖ ^ 2 / 8) = 8 * A ^ 2 * couplingWeightedInner t C C +
      (16 * A ^ 2 * ‖y‖ ^ 2 + 8 * A * (e * Q * (-dP₁ * X₀ + dP₂ * X₂)) +
      (e * Q) ^ 2 * (dP₁ ^ 2 + dP₂ ^ 2) * ‖v‖ ^ 2) := by
    rw [hA_def]; field_simp; ring
  have hpos : 0 ≤ A * couplingWeightedInner t C C + 2 * A * ‖y‖ ^ 2 + e * Q * (-dP₁ * X₀ + dP₂ * X₂) +
      Q / P * (dP₁ ^ 2 + dP₂ ^ 2) * ‖v‖ ^ 2 / 8 := by
    refine (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * A)).1 ?_
    rw [hid]; positivity
  have hZ : -couplingWeightedInner t (P • a₁) (InfinitesimalGaugeAlgebra.bracket (-(e ^ 2) • (C - scaledPolarizedMomentMap t v v 1)) (Q • a₃)) +
      (dg₁ * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (P • a₁) v), v⟫ + 2 * (e * Q) * ⟪imaginaryUnitAction 0 (infinitesimalRepresentation (P • a₁) v), n₁⟫) -
      (dg₂ * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (P • a₁) v), v⟫ + 2 * (e * Q) * ⟪imaginaryUnitAction 2 (infinitesimalRepresentation (P • a₁) v), n₂⟫) =
      A * couplingWeightedInner t C C + 2 * A * ‖y‖ ^ 2 + e * Q * (-dP₁ * X₀ + dP₂ * X₂) := by
    rw [hF, hy, map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, hinner, hA_def]
    linear_combination X₀ * hg₁ - X₂ * hg₂ + 2 * e * Q * P * hn
  rw [hZ]; linarith

end AdjointMatterCovariantDeriv
end MonopoleEquations
