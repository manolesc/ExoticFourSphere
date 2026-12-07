import MonopoleEquations.RadialAndCylinderGauges.WeightedVariationComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedVariationComponents
open PlanarFieldEquations

lemma ne_zero_and_norm_le_of_mem_puncturedDisc {ρ : ℝ} (h : ρ ≤ 1 / 4) {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) : z ≠ 0 ∧ ‖z‖ ≤ 1 / 2 := by
  rcases hz with ⟨h1, h2⟩
  refine ⟨h2, ?_⟩
  have := mem_ball_zero_iff.mp h1
  linarith

lemma exp_logConformalFactor_eq_norm_rpow (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ ≤ 1 / 2) :
    Real.exp ((warpedMetric τ).logConformalFactor z) = ‖z‖ ^ (coneExponent τ - 1) :=
  (((hM.2.2.2.2.2.1 τ hτ).2.2.2.2 z).2.2.1) h0 h1

lemma coneExponent_mem_Icc {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 2 / 3 ≤ coneExponent τ ∧ coneExponent τ ≤ 1 := by
  unfold coneExponent; constructor <;> linarith [hτ.1, hτ.2]

lemma allDerivsWeightedL2AwayFromOrigin_of_weightedVariation {τ : ℝ} {v : ℂ → FieldSpace} (hv : WeightedVariation τ v) : AllDerivsWeightedL2AwayFromOrigin v := fun j =>
  let ⟨C, hb⟩ := hv.exists_weightedBounds j; ⟨C, hb.bound_away_from_origin⟩

lemma scaledDerivBigO_components_of_weightedVariation (hO : ScaledDerivBigOCalculus) (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {v : ℂ → FieldSpace} (hv : WeightedVariation τ v) :
    ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (potentialRe (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (potentialIm (warpedMetric τ) v) ∧
    ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (firstFiberPotential v) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (secondFiberPotential v) ∧
    ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) (1 / 4) (spinorField v) := by
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  have one : (0 : ℝ) < 1 := one_pos
  have hsA : ContDiffOn ℝ ∞ (fun z => evenConnectionComponents (v z)) puncturedPlane := evenConnectionComponents.contDiff.comp_contDiffOn hv.contDiffOn
  have hsB : ContDiffOn ℝ ∞ (fun z => oddConnectionComponents (v z)) puncturedPlane := oddConnectionComponents.contDiff.comp_contDiffOn hv.contDiffOn
  have hsP : ContDiffOn ℝ ∞ (fun z => spinorComponent (v z)) puncturedPlane := spinorComponent.contDiff.comp_contDiffOn hv.contDiffOn
  have tA : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10 - coneExponent τ) j C (fun z => evenConnectionComponents (v z)) := fun j => by
    obtain ⟨C, hb⟩ := hv.exists_weightedBounds j
    have := hb.base_bound_near_origin; rw [add_zero] at this; exact ⟨C, this⟩
  have tB : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (-(1 / 10)) j C (fun z => oddConnectionComponents (v z)) := fun j => by
    obtain ⟨C, hb⟩ := hv.exists_weightedBounds j
    have := hb.fibre_bound_near_origin; rw [add_zero] at this; exact ⟨C, this⟩
  have tP : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (-(coneExponent τ / 2)) j C (fun z => spinorComponent (v z)) := fun j => by
    obtain ⟨C, hb⟩ := hv.exists_weightedBounds j
    have := hb.spinor_bound_near_origin; rw [zero_sub] at this; exact ⟨C, this⟩
  have oA := scaledDerivBigONearOrigin_of_radius_le hO one (scaledDerivBigONearOrigin_of_forall_bound hO one le_rfl hsA tA) q (by norm_num)
  have oB := scaledDerivBigONearOrigin_of_radius_le hO one (scaledDerivBigONearOrigin_of_forall_bound hO one le_rfl hsB tB) q (by norm_num)
  have oP := scaledDerivBigONearOrigin_of_radius_le hO one (scaledDerivBigONearOrigin_of_forall_bound hO one le_rfl hsP tP) q (by norm_num)
  have r := scaledDerivBigONearOrigin_norm_rpow hO q (coneExponent τ - 1)
  have p0 := scaledDerivBigONearOrigin_bilinear hO q r (scaledDerivBigONearOrigin_clm_apply hO q oA (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have p2 := scaledDerivBigONearOrigin_bilinear hO q r (scaledDerivBigONearOrigin_clm_apply hO q oA (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO q p0 ?_) (by ring), scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO q p2 ?_) (by ring),
    scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_clm_apply hO q oB (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)) (fun z _ => rfl),
    scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_clm_apply hO q oB (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)) (fun z _ => rfl),
    scaledDerivBigONearOrigin_congr hO q oP (fun z _ => rfl)⟩
  · intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc le_rfl hz
    show _ = Real.exp ((warpedMetric τ).logConformalFactor z) • (v z).fst 0
    rw [exp_logConformalFactor_eq_norm_rpow hM hτ h0 h1]; rfl
  · intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc le_rfl hz
    show _ = Real.exp ((warpedMetric τ).logConformalFactor z) • (v z).fst 2
    rw [exp_logConformalFactor_eq_norm_rpow hM hτ h0 h1]; rfl

lemma norm_rpow_smul_exp_logConformalFactor_smul (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ ≤ 1 / 2)
    (x : GaugeAlgebra) : ‖z‖ ^ (1 - coneExponent τ) • (Real.exp ((warpedMetric τ).logConformalFactor z) • x) = x := by
  rw [exp_logConformalFactor_eq_norm_rpow hM hτ h0 h1, smul_smul, ← Real.rpow_add (norm_pos_iff.mpr h0),
    show 1 - coneExponent τ + (coneExponent τ - 1) = 0 by ring, Real.rpow_zero, one_smul]

lemma weightedVariation_of_scaledDerivBigO_components (hO : ScaledDerivBigOCalculus) (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {v : ℂ → FieldSpace}
    (hs : ContDiffOn ℝ ∞ v puncturedPlane) (he : ∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialRe (warpedMetric τ) v)) (h2 : ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialIm (warpedMetric τ) v))
    (h3 : ScaledDerivBigONearOrigin (-(1 / 10)) ρ (firstFiberPotential v)) (h4 : ScaledDerivBigONearOrigin (-(1 / 10)) ρ (secondFiberPotential v)) (h5 : ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) ρ (spinorField v))
    (hf : AllDerivsWeightedL2AwayFromOrigin v) : WeightedVariation τ v := by
  have hρ' : 0 < min ρ (1 / 4) := lt_min hρ (by norm_num)
  have hρ4 : min ρ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hρρ : min ρ (1 / 4) ≤ ρ := min_le_left _ _
  have r := scaledDerivBigONearOrigin_norm_rpow hO hρ' (1 - coneExponent τ)
  have p0 := scaledDerivBigONearOrigin_bilinear hO hρ' r (scaledDerivBigONearOrigin_of_radius_le hO hρ h1 hρ' hρρ) (ContinuousLinearMap.lsmul ℝ ℝ)
  have p2 := scaledDerivBigONearOrigin_bilinear hO hρ' r (scaledDerivBigONearOrigin_of_radius_le hO hρ h2 hρ' hρρ) (ContinuousLinearMap.lsmul ℝ ℝ)
  have q0 : ScaledDerivBigONearOrigin (1 / 10 - coneExponent τ) (min ρ (1 / 4)) (fun z => (v z).fst 0) := by
    refine scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO hρ' p0 ?_) (by ring)
    intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc hρ4 hz
    exact norm_rpow_smul_exp_logConformalFactor_smul hM hτ h0 h1 _
  have q2 : ScaledDerivBigONearOrigin (1 / 10 - coneExponent τ) (min ρ (1 / 4)) (fun z => (v z).fst 2) := by
    refine scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO hρ' p2 ?_) (by ring)
    intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc hρ4 hz
    exact norm_rpow_smul_exp_logConformalFactor_smul hM hτ h0 h1 _
  have tA := exists_scaledDerivBound_of_scaledDerivBigO hO hρ' (scaledDerivBigONearOrigin_prodMk hO hρ' q0 q2) (evenConnectionComponents.contDiff.comp_contDiffOn hs)
  have tB := exists_scaledDerivBound_of_scaledDerivBigO hO hρ (scaledDerivBigONearOrigin_prodMk hO hρ h3 h4) (oddConnectionComponents.contDiff.comp_contDiffOn hs)
  have tP := exists_scaledDerivBound_of_scaledDerivBigO hO hρ h5 (spinorComponent.contDiff.comp_contDiffOn hs)
  refine ⟨hs, he, fun j => ?_⟩
  obtain ⟨C1, hC1⟩ := tA j
  obtain ⟨C2, hC2⟩ := tB j
  obtain ⟨C3, hC3⟩ := tP j
  obtain ⟨C4, hC4⟩ := hf j
  refine ⟨max (max C1 C2) (max C3 C4), ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [add_zero]; exact scaledDerivBoundNearOrigin_mono_const hC1 (le_max_of_le_left (le_max_left _ _))
  · rw [add_zero]; exact scaledDerivBoundNearOrigin_mono_const hC2 (le_max_of_le_left (le_max_right _ _))
  · rw [zero_sub]; exact scaledDerivBoundNearOrigin_mono_const hC3 (le_max_of_le_right (le_max_left _ _))
  · exact weightedL2BoundAwayFromOrigin_mono_const hC4 (le_max_of_le_right (le_max_right _ _))

lemma weightedVariation_iff (hO : ScaledDerivBigOCalculus) (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (v : ℂ → FieldSpace) :
    WeightedVariation τ v ↔ ContDiffOn ℝ ∞ v puncturedPlane ∧ (∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) ∧
    (∃ ρ > 0, ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialRe (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialIm (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) ρ (firstFiberPotential v) ∧
      ScaledDerivBigONearOrigin (-(1 / 10)) ρ (secondFiberPotential v) ∧ ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) ρ (spinorField v)) ∧ AllDerivsWeightedL2AwayFromOrigin v := by
  constructor
  · intro hv
    exact ⟨hv.contDiffOn, hv.eq_act_apply_neg, ⟨1 / 4, by norm_num, scaledDerivBigO_components_of_weightedVariation hO hM hτ hv⟩, allDerivsWeightedL2AwayFromOrigin_of_weightedVariation hv⟩
  · rintro ⟨hs, he, ⟨ρ, hρ, h1, h2, h3, h4, h5⟩, hf⟩
    exact weightedVariation_of_scaledDerivBigO_components hO hM hτ hs he hρ h1 h2 h3 h4 h5 hf

lemma weightedVariation_of_scaledDerivBigO_zero (hO : ScaledDerivBigOCalculus) (hM : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (v : ℂ → FieldSpace)
    (hs : ContDiffOn ℝ ∞ v puncturedPlane) (he : ∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) (h0 : ∃ ρ > 0, ScaledDerivBigONearOrigin 0 ρ v)
    (hf : AllDerivsWeightedL2AwayFromOrigin v) : WeightedVariation τ v := by
  obtain ⟨ρ, hρ, h0⟩ := h0
  have hρ' : 0 < min ρ (1 / 4) := lt_min hρ (by norm_num)
  have hρ4 : min ρ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have h0' := scaledDerivBigONearOrigin_of_radius_le hO hρ h0 hρ' (min_le_left _ _)
  obtain ⟨k1, k2⟩ := coneExponent_mem_Icc hτ
  have r := scaledDerivBigONearOrigin_norm_rpow hO hρ' (coneExponent τ - 1)
  have p0 := scaledDerivBigONearOrigin_bilinear hO hρ' r (scaledDerivBigONearOrigin_clm_apply hO hρ' h0' (connectionComponent 0)) (ContinuousLinearMap.lsmul ℝ ℝ)
  have p2 := scaledDerivBigONearOrigin_bilinear hO hρ' r (scaledDerivBigONearOrigin_clm_apply hO hρ' h0' (connectionComponent 2)) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine weightedVariation_of_scaledDerivBigO_components hO hM hτ hs he hρ' (scaledDerivBigONearOrigin_of_exponent_le hO hρ' (scaledDerivBigONearOrigin_congr hO hρ' p0 ?_) (by linarith))
    (scaledDerivBigONearOrigin_of_exponent_le hO hρ' (scaledDerivBigONearOrigin_congr hO hρ' p2 ?_) (by linarith))
    (scaledDerivBigONearOrigin_of_exponent_le hO hρ' (scaledDerivBigONearOrigin_congr hO hρ' (scaledDerivBigONearOrigin_clm_apply hO hρ' h0' (connectionComponent 1)) (fun z _ => rfl)) (by norm_num))
    (scaledDerivBigONearOrigin_of_exponent_le hO hρ' (scaledDerivBigONearOrigin_congr hO hρ' (scaledDerivBigONearOrigin_clm_apply hO hρ' h0' (connectionComponent 3)) (fun z _ => rfl)) (by norm_num))
    (scaledDerivBigONearOrigin_of_exponent_le hO hρ' (scaledDerivBigONearOrigin_congr hO hρ' (scaledDerivBigONearOrigin_clm_apply hO hρ' h0' spinorComponent) (fun z _ => rfl)) (by linarith)) hf
  · intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc hρ4 hz
    show _ = Real.exp ((warpedMetric τ).logConformalFactor z) • (v z).fst 0
    rw [exp_logConformalFactor_eq_norm_rpow hM hτ h0 h1]; rfl
  · intro z hz
    obtain ⟨h0, h1⟩ := ne_zero_and_norm_le_of_mem_puncturedDisc hρ4 hz
    show _ = Real.exp ((warpedMetric τ).logConformalFactor z) • (v z).fst 2
    rw [exp_logConformalFactor_eq_norm_rpow hM hτ h0 h1]; rfl

end WeightedVariationComponents
end MonopoleEquations
