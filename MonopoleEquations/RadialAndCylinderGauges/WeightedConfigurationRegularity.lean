import MonopoleEquations.RadialAndCylinderGauges.WeightedConfigurationComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedVariationComponents
open PlanarFieldEquations

lemma scaledDerivBigO_im_div_normSq_smul_torusVector (hO : ScaledDerivBigOCalculus) (y : Fin 4 → ℝ) : ScaledDerivBigONearOrigin (-1) (1 / 4) (fun z : ℂ => (z.im / ‖z‖ ^ 2) • torusVector y) := by
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  refine scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_clm_apply hO q (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_im hO q) (scaledDerivBigONearOrigin_norm_rpow hO q (-2))
    (ContinuousLinearMap.mul ℝ ℝ)) (ContinuousLinearMap.toSpanSingleton ℝ (torusVector y))) ?_) (by norm_num)
  intro z _
  simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.mul_apply']
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]

lemma scaledDerivBigO_neg_re_div_normSq_smul_torusVector (hO : ScaledDerivBigOCalculus) (y : Fin 4 → ℝ) :
    ScaledDerivBigONearOrigin (-1) (1 / 4) (fun z : ℂ => (-(z.re / ‖z‖ ^ 2)) • torusVector y) := by
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  refine scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_clm_apply hO q (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_re hO q) (scaledDerivBigONearOrigin_norm_rpow hO q (-2))
    (ContinuousLinearMap.mul ℝ ℝ)) (ContinuousLinearMap.toSpanSingleton ℝ (-torusVector y))) ?_) (by norm_num)
  intro z _
  simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.mul_apply']
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv, smul_neg, neg_smul]

lemma weightedConfiguration_regularity (hO : ScaledDerivBigOCalculus) (hF : AwayFromOriginCalculus) (hP : ScaledDerivBigOIffExpBound) (hM : InterpolatedMetricFamilyProperties) (hS : SeedReferenceProperties) (hZ : CylinderCoverProperties)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (hc : WeightedConfiguration τ y c) :
    ContDiffOn ℝ ∞ c puncturedPlane ∧ (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) ∧ AllDerivsWeightedL2AwayFromOrigin (c - hyperbolicProductSeed) ∧ AllDerivsBoundedAwayFromOrigin c ∧
    AllDerivsWeightedL2AwayFromOrigin (potentialRe (warpedMetric τ) c) ∧ AllDerivsWeightedL2AwayFromOrigin (potentialIm (warpedMetric τ) c) ∧ Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) ∧
    ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialRe (warpedMetric τ) c) ∧ ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialIm (warpedMetric τ) c) ∧
    ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialRe (warpedMetric τ) c z - (z.im / ‖z‖ ^ 2) • torusVector y) ∧
    ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialIm (warpedMetric τ) c z + (z.re / ‖z‖ ^ 2) • torusVector y) ∧
    ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (firstFiberPotential c) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (secondFiberPotential c) ∧ ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) (1 / 4) (spinorField c) ∧
    ∃ C, ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C (potentialRe (cylinderMetric τ) (toCylinderFrame c)) ∧ ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C fun w => potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y := by
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  set v : ℂ → FieldSpace := c - referenceConfiguration τ y with hvdef
  have hv : WeightedVariation τ v := hc
  have hcv : ∀ z, c z = v z + referenceConfiguration τ y z := fun z => (sub_add_cancel (c z) (referenceConfiguration τ y z)).symm
  have hSc := hS.2.2.2.2.2.1 τ hτ y
  have hMτ := hM.2.2.2.2.2.1 τ hτ
  have hfar := allDerivsWeightedL2AwayFromOrigin_of_weightedVariation hv
  obtain ⟨fA, fAh, fa1, fa3, fph⟩ := scaledDerivBigO_components_of_weightedVariation hO hM hτ hv
  have hcs : ContDiffOn ℝ ∞ c puncturedPlane := by
    have : c = v + referenceConfiguration τ y := funext hcv
    rw [this]; exact hv.contDiffOn.add hSc.1
  have hce : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)) := by
    intro z hz
    rw [hcv z, hcv (-z), map_add, ← hv.eq_act_apply_neg z hz, ← (hSc.2.2 z hz).1]
  have hsm : ContDiffOn ℝ ∞ (c - hyperbolicProductSeed) puncturedPlane := hcs.sub hS.1.contDiffOn
  have hR : ∀ j, ∃ R' C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C v := fun j => let ⟨C, h⟩ := hfar j; ⟨1 / 2, C, h⟩
  have hfcs : AllDerivsWeightedL2AwayFromOrigin (c - hyperbolicProductSeed) := by
    refine (hF FieldSpace FieldSpace FieldSpace).2.1 (c - hyperbolicProductSeed) v 1 0 hsm le_rfl ?_ hR
    intro z hz
    show c z - hyperbolicProductSeed z = c z - referenceConfiguration τ y z
    rw [hSc.2.1 z hz.le]
  obtain ⟨hBcs, hTcs, -, -, -, -, -, -, -⟩ := (hF FieldSpace FieldSpace FieldSpace).1 (c - hyperbolicProductSeed) hsm hfcs
  have hBs : AllDerivsBoundedAwayFromOrigin hyperbolicProductSeed := fun j => let ⟨C, h⟩ := hS.2.1 j; ⟨C, fun z _ => h z⟩
  have hpair := ((hF FieldSpace FieldSpace FieldSpace).2.2.2.1 (c - hyperbolicProductSeed) hyperbolicProductSeed hsm hS.1.contDiffOn hBcs hBs).1
  have hpairS : ContDiffOn ℝ ∞ (fun z => ((c - hyperbolicProductSeed) z, hyperbolicProductSeed z)) puncturedPlane := hsm.prodMk hS.1.contDiffOn
  have hG := ((hF (FieldSpace × FieldSpace) FieldSpace FieldSpace).2.2.2.1 _ hyperbolicProductSeed hpairS hS.1.contDiffOn hpair hBs).2.2
    (fun p : FieldSpace × FieldSpace => p.1 + p.2) (contDiff_fst.add contDiff_snd)
  have hBc : AllDerivsBoundedAwayFromOrigin c := by
    have e : (fun z => ((c - hyperbolicProductSeed) z, hyperbolicProductSeed z).1 + ((c - hyperbolicProductSeed) z, hyperbolicProductSeed z).2) = c := by
      funext z; simp
    rw [e] at hG; exact hG
  have hσs : ContDiffOn ℝ ∞ (warpedMetric τ).logConformalFactor puncturedPlane := hMτ.1.contDiffOn_logConformalFactor
  have farComp : ∀ (i : Fin 4), (∀ z, (hyperbolicProductSeed z).fst i = 0) →
      AllDerivsWeightedL2AwayFromOrigin (fun z => Real.exp ((warpedMetric τ).logConformalFactor z) • (c z).fst i) := by
    intro i hi
    have hg := ((hF FieldSpace GaugeAlgebra FieldSpace).1 (c - hyperbolicProductSeed) hsm hfcs).2.2.2.2.2.2.1 (connectionComponent i)
    refine (hF GaugeAlgebra GaugeAlgebra GaugeAlgebra).2.1 _ (fun z => connectionComponent i ((c - hyperbolicProductSeed) z)) 1 0 ?_ le_rfl ?_
      (fun j => let ⟨C, h⟩ := hg j; ⟨1 / 2, C, h⟩)
    · exact (Real.contDiff_exp.comp_contDiffOn hσs).smul ((connectionComponent i).contDiff.comp_contDiffOn hcs)
    · intro z hz
      have h0 : (warpedMetric τ).logConformalFactor z = 0 := ((hMτ.2.2.2.2 z).1 hz.le).1
      show Real.exp ((warpedMetric τ).logConformalFactor z) • (c z).fst i = connectionComponent i (c z - hyperbolicProductSeed z)
      rw [h0, Real.exp_zero, one_smul, map_sub, connectionComponent_apply, connectionComponent_apply, hi z, sub_zero]
  have hFAt : AllDerivsWeightedL2AwayFromOrigin (potentialRe (warpedMetric τ) c) := farComp 0 hyperbolicProductSeed_fst_zero
  have hFAh : AllDerivsWeightedL2AwayFromOrigin (potentialIm (warpedMetric τ) c) := farComp 2 hyperbolicProductSeed_fst_two
  have near : ∀ z ∈ puncturedDisc (2 * (1 / 4 : ℝ)), z ≠ 0 ∧ ‖z‖ ≤ 1 / 2 := fun z hz => ne_zero_and_norm_le_of_mem_puncturedDisc le_rfl hz
  have tAt : ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialRe (warpedMetric τ) c) := by
    refine scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_add hO q (scaledDerivBigONearOrigin_of_exponent_le hO q fA (by norm_num)) (scaledDerivBigO_im_div_normSq_smul_torusVector hO y)) ?_
    intro z hz
    obtain ⟨h0, h1⟩ := near z hz
    exact (potentialRe_eq_add_torusVector hM hS hτ y hcv h0 h1).symm
  have tAh : ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialIm (warpedMetric τ) c) := by
    refine scaledDerivBigONearOrigin_congr hO q (scaledDerivBigONearOrigin_add hO q (scaledDerivBigONearOrigin_of_exponent_le hO q fAh (by norm_num)) (scaledDerivBigO_neg_re_div_normSq_smul_torusVector hO y)) ?_
    intro z hz
    obtain ⟨h0, h1⟩ := near z hz
    exact (potentialIm_eq_sub_torusVector hM hS hτ y hcv h0 h1).symm
  have dAt : ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialRe (warpedMetric τ) c z - (z.im / ‖z‖ ^ 2) • torusVector y) := by
    refine scaledDerivBigONearOrigin_congr hO q fA ?_
    intro z hz
    obtain ⟨h0, h1⟩ := near z hz
    dsimp only
    rw [potentialRe_eq_add_torusVector hM hS hτ y hcv h0 h1, add_sub_cancel_right]
  have dAh : ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialIm (warpedMetric τ) c z + (z.re / ‖z‖ ^ 2) • torusVector y) := by
    refine scaledDerivBigONearOrigin_congr hO q fAh ?_
    intro z hz
    obtain ⟨h0, h1⟩ := near z hz
    dsimp only
    rw [potentialIm_eq_sub_torusVector hM hS hτ y hcv h0 h1, neg_smul]; abel
  have ta1 : ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (firstFiberPotential c) :=
    scaledDerivBigONearOrigin_congr hO q fa1 (fun z hz => let h := near z hz; (firstFiberPotential_eq hM hS hτ y hcv h.1 h.2).symm)
  have ta3 : ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (secondFiberPotential c) :=
    scaledDerivBigONearOrigin_congr hO q fa3 (fun z hz => let h := near z hz; (secondFiberPotential_eq hM hS hτ y hcv h.1 h.2).symm)
  have tph : ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) (1 / 4) (spinorField c) :=
    scaledDerivBigONearOrigin_congr hO q fph (fun z hz => let h := near z hz; (spinorField_eq hM hS hτ y hcv h.1 h.2).symm)
  have F1 : ScaledDerivBigONearOrigin (1 / 10) (1 / 4) (fun z : ℂ => z.re • potentialRe (warpedMetric τ) v z + z.im • potentialIm (warpedMetric τ) v z) :=
    scaledDerivBigONearOrigin_add hO q (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_re hO q) fA (ContinuousLinearMap.lsmul ℝ ℝ)) (by norm_num))
      (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_im hO q) fAh (ContinuousLinearMap.lsmul ℝ ℝ)) (by norm_num))
  have F2 : ScaledDerivBigONearOrigin (1 / 10) (1 / 4) (fun z : ℂ => -z.im • potentialRe (warpedMetric τ) v z + z.re • potentialIm (warpedMetric τ) v z) :=
    scaledDerivBigONearOrigin_add hO q (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_neg hO q (scaledDerivBigONearOrigin_im hO q)) fA (ContinuousLinearMap.lsmul ℝ ℝ)) (by norm_num))
      (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilinear hO q (scaledDerivBigONearOrigin_re hO q) fAh (ContinuousLinearMap.lsmul ℝ ℝ)) (by norm_num))
  have e2 : 0 < Real.exp (-2) := Real.exp_pos _
  have cyl : ∀ f : ℂ → GaugeAlgebra, ScaledDerivBigONearOrigin (1 / 10) (1 / 4) f → ∃ C, ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C (fun w => f (Complex.exp w)) := by
    intro f hf
    have hf' := scaledDerivBigONearOrigin_of_radius_le hO q hf e2 exp_neg_two_lt.le
    obtain ⟨C, hC⟩ := (hP GaugeAlgebra (1 / 10) (Real.exp (-2)) f e2 hf'.1).mp hf'
    rw [Real.log_exp] at hC
    exact ⟨C, hC⟩
  have wnear : ∀ w : ℂ, w.re < -1 → Complex.exp w ≠ 0 ∧ ‖Complex.exp w‖ ≤ 1 / 2 := by
    intro w hw
    refine ⟨Complex.exp_ne_zero w, ?_⟩
    rw [Complex.norm_exp]
    exact ((Real.exp_lt_exp.mpr hw).trans exp_neg_one_lt).le
  obtain ⟨C1, hC1⟩ := cyl _ F1
  obtain ⟨C2, hC2⟩ := cyl _ F2
  have hZc := (hZ.2.1 c).2.2.2.1 τ
  have k1 : ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C1 (potentialRe (cylinderMetric τ) (toCylinderFrame c)) := by
    refine expBoundedOnLeftHalfPlane_congr (s₁ := -1) (by norm_num) hC1 ?_
    intro w hw
    obtain ⟨h0, h1⟩ := wnear w hw
    dsimp only
    rw [(hZc w).1, radial_potential_combination_eq hM hS hτ y hcv h0 h1]
  have k2 : ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C2 (fun w => potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y) := by
    refine expBoundedOnLeftHalfPlane_congr (s₁ := -1) (by norm_num) hC2 ?_
    intro w hw
    obtain ⟨h0, h1⟩ := wnear w hw
    dsimp only
    rw [(hZc w).2, angular_potential_combination_add_torusVector_eq hM hS hτ y hcv h0 h1]
  exact ⟨hcs, hce, hfcs, hBc, hFAt, hFAh, hTcs, tAt, tAh, dAt, dAh, ta1, ta3, tph,
    fun j => max (C1 j) (C2 j), expBoundedOnLeftHalfPlane_mono_const k1 (fun j => le_max_left _ _), expBoundedOnLeftHalfPlane_mono_const k2 (fun j => le_max_right _ _)⟩

end WeightedVariationComponents
end MonopoleEquations
