import MonopoleEquations.RoundFourSphere.SimilarityPullbackPotentials
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityPullback
variable {r s : ℕ} {v : TwoChartConnection r s} {c : RealFourSpace} {q : ℍ}

theorem contDiffOn_regaugedPulledPotential [Fact ConstantCurvatureModels] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual) (hq : q ≠ 0) :
    ContDiffOn ℝ ∞ (regaugedPulledPotential v c q) {0}ᶜ := by
  haveI : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩
  exact ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (pullbackSimilarity v.potential c q) (fun y => star (pulledClutchingMap v c q y))
    (flat_isSmoothOn isOpen_compl_singleton) (contDiff_pullbackSimilarity_potential hv).contDiffOn
    ⟨contDiffOn_star (isClutchingMap_pulledClutchingMap hv hq).1, fun y hy => Unitary.star_mem ((isClutchingMap_pulledClutchingMap hv hq).2 y hy)⟩).1

theorem contDiffOn_invertedRegaugedPotential [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual)
    (hq : q ≠ 0) : ContDiffOn ℝ ∞ (invertedRegaugedPotential v c q) {0}ᶜ :=
  ((Fact.out : NegInvPullbackIsConformal) r s (regaugedPulledPotential v c q) {0}ᶜ isOpen_compl_singleton (contDiffOn_regaugedPulledPotential hv hq)).2.1.mono
    fun _ hw => ⟨quaternionNegInv_ne_zero hw, hw⟩

theorem contDiffOn_pulledPotentialAtInfinity [Fact FieldStrengthPullbackNaturality] (hv : v.IsSmoothAntiSelfDual) (hq : q ≠ 0) :
    ContDiffOn ℝ ∞ (pulledPotentialAtInfinity v c q) (ball 0 (reciprocalRadius c q)) :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat (ball 0 (reciprocalRadius c q)) univ (inversionConjAffineMap c q)
    (fderiv ℝ (inversionConjAffineMap c q)) v.potentialAtInfinity (flat_isSmoothOn isOpen_ball) (flat_isSmoothOn isOpen_univ)
    (contDiffOn_inversionConjAffineMap hq) (mapsTo_univ _ _) (fun x _ => by simp [Frame.flat])
    hv.contDiff_potentialAtInfinity.contDiffOn).1

theorem contDiff_gluedPotentialAtInfinity [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    (hv : v.IsSmoothAntiSelfDual) (hq : q ≠ 0) : ContDiff ℝ ∞ (gluedPotentialAtInfinity v c q) := by
  rw [contDiff_iff_contDiffAt]; intro w
  by_cases hw : w = 0
  · subst hw
    have hb : ball (0 : RealFourSpace) (reciprocalRadius c q) ∈ 𝓝 (0 : RealFourSpace) := isOpen_ball.mem_nhds (mem_ball_self (reciprocalRadius_pos c q))
    refine ((contDiffOn_pulledPotentialAtInfinity (c := c) hv hq).contDiffAt hb).congr_of_eventuallyEq ?_
    filter_upwards [hb] with z hz
    simp only [gluedPotentialAtInfinity, if_pos (mem_ball_zero_iff.1 hz)]
  · have hb : ({0}ᶜ : Set RealFourSpace) ∈ 𝓝 w := isOpen_compl_singleton.mem_nhds hw
    refine ((contDiffOn_invertedRegaugedPotential (c := c) hv hq).contDiffAt hb).congr_of_eventuallyEq ?_
    filter_upwards [hb] with z hz
    exact gluedPotentialAtInfinity_eq_invertedRegaugedPotential hv hq hz

theorem pullbackSimilarity_eq_gaugeTransform [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (hv : v.IsSmoothAntiSelfDual)
    (hq : q ≠ 0) {y : RealFourSpace} (hy : y ≠ 0) : pullbackSimilarity v.potential c q y =
      gaugeTransform Frame.flat (pulledClutchingMap v c q) (pullbackPotential (gluedPotentialAtInfinity v c q) quaternionNegInv (fderiv ℝ quaternionNegInv)) y := by
  haveI : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩
  have h1 : pullbackPotential (gluedPotentialAtInfinity v c q) quaternionNegInv (fderiv ℝ quaternionNegInv) y = regaugedPulledPotential v c q y := by
    have : pullbackPotential (gluedPotentialAtInfinity v c q) quaternionNegInv (fderiv ℝ quaternionNegInv) y = pullbackPotential (invertedRegaugedPotential v c q) quaternionNegInv (fderiv ℝ quaternionNegInv) y := by
      simp only [pullbackPotential]; rw [gluedPotentialAtInfinity_eq_invertedRegaugedPotential hv hq (quaternionNegInv_ne_zero hy)]
    rw [this]
    exact ((Fact.out : NegInvPullbackIsConformal) r s (regaugedPulledPotential v c q) {0}ᶜ isOpen_compl_singleton
      (contDiffOn_regaugedPulledPotential hv hq)).2.2.2.1 y ⟨hy, hy⟩
  rw [gaugeTransform_congr_potential h1]
  have h2 := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (pullbackSimilarity v.potential c q)
    (fun y => star (pulledClutchingMap v c q y)) (flat_isSmoothOn isOpen_compl_singleton) (contDiff_pullbackSimilarity_potential hv).contDiffOn
    ⟨contDiffOn_star (isClutchingMap_pulledClutchingMap hv hq).1,
      fun y hy => Unitary.star_mem ((isClutchingMap_pulledClutchingMap hv hq).2 y hy)⟩).2.2.2.2.1 (show y ∈ ({0}ᶜ : Set RealFourSpace) from hy)
  simp only [star_star] at h2
  exact h2.symm

theorem selfDualFieldStrength_pullbackSimilarity [Fact SimilarityPullbackLaws] (hv : v.IsSmoothAntiSelfDual) (y : RealFourSpace) : selfDualFieldStrength Frame.flat (pullbackSimilarity v.potential c q) y = 0 := by
  have h := (((Fact.out : SimilarityPullbackLaws) r s v.potential c q).2.2.2.1 univ isOpen_univ
    hv.contDiff_potential.contDiffOn).2.1 y (mem_univ _)
  rw [h.2, hv.selfDualFieldStrength_eq_zero, map_zero]

theorem transportFromInfinity_pullbackSimilarity [Fact ConstantCurvatureModels] [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties] (hv : v.IsSmoothAntiSelfDual) (hq : q ≠ 0) {Y θ : RealFourSpace}
    (hθ : θ ≠ 0) : (TwoChartConnection.mk (pulledClutchingMap v c q) (pullbackSimilarity v.potential c q) (gluedPotentialAtInfinity v c q)).transportFromInfinity Y θ =
      v.transportFromInfinity (quaternionAffineMap c q Y) (leftRightMulCLM q 1 θ) := by
  have hθ' : leftRightMulCLM q 1 θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_leftRightMulCLM_one]
    exact mul_ne_zero (norm_ne_zero_iff.2 hq) (norm_ne_zero_iff.2 hθ)
  have hT := (((Fact.out : FramingAtInfinityProperties) r s v hv).1 (quaternionAffineMap c q Y) (leftRightMulCLM q 1 θ) hθ').2.1
  have hth : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  unfold TwoChartConnection.transportFromInfinity
  apply Filter.Tendsto.limUnder_eq
  refine hT.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨(nonvanishingRadius c q + 3 + ‖Y‖) / ‖θ‖, fun R hR => ?_⟩
  have h1 : nonvanishingRadius c q + 3 + ‖Y‖ ≤ R * ‖θ‖ := (div_le_iff₀ hth).1 hR
  have h2 : ‖R • θ‖ ≤ ‖Y + R • θ‖ + ‖Y‖ := by
    have := norm_sub_le (Y + R • θ) Y; simpa using this
  have h3 : R * ‖θ‖ ≤ ‖R • θ‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self R) hth.le
  have hfar : nonvanishingRadius c q + 2 < ‖Y + R • θ‖ := by linarith
  have haff : quaternionAffineMap c q (Y + R • θ) = quaternionAffineMap c q Y + R • leftRightMulCLM q 1 θ := by
    simp only [quaternionAffineMap_apply, map_add, map_smul]; abel
  dsimp only
  rw [((Fact.out : SimilarityPullbackLaws) r s v.potential c q).1, pulledClutchingMap, radialPushoff_eq_self_of_lt_norm hfar, haff]

end SimilarityPullback
open SimilarityPullback

theorem existsSimilarityPullbackConnection [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    [Fact ConstantCurvatureModels] : ExistsSimilarityPullbackConnection := by
  intro r s v hv c q hq
  exact ⟨⟨pulledClutchingMap v c q, pullbackSimilarity v.potential c q, gluedPotentialAtInfinity v c q⟩,
    ⟨isClutchingMap_pulledClutchingMap hv hq, contDiff_pullbackSimilarity_potential hv, contDiff_gluedPotentialAtInfinity hv hq, fun y hy => pullbackSimilarity_eq_gaugeTransform hv hq hy,
      fun y => selfDualFieldStrength_pullbackSimilarity hv y⟩, rfl, fun Y θ hθ => transportFromInfinity_pullbackSimilarity hv hq hθ⟩

instance instFactTwoChartConnectionPullback
    [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties] [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    [Fact ConstantCurvatureModels] : Fact ExistsSimilarityPullbackConnection := ⟨existsSimilarityPullbackConnection⟩

end MonopoleEquations
