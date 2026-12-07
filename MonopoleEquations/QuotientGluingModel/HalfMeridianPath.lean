import MonopoleEquations.QuotientGluingModel.MeridianReflectionSymmetry
open scoped ComplexConjugate Real Topology
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {θ₀ r : ℝ}

lemma involution_tube_ne_self {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (y : CircleProdCircle) (z : ℂ)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) : c.involution (c.tube (y, z)) ≠ c.tube (y, z) := by
  rw [c.involution_tube_eq_tube_neg y z hz]
  intro h
  have m1 : (y, -z) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1 := by simp [hz]
  have m2 : (y, z) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1 := by simp [hz]
  have e : -z = z := congrArg Prod.snd (c.tube_injOn m1 m2 h)
  exact hz0 (by linear_combination -e / 2)

lemma hasCoverCoords_coverPointNormalizedCoord (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    g.HasCoverCoords (C.coverCoords 1 θ₀ z) ((.middle, false), g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z)) := by
  refine Or.inr ⟨rfl, coverPointNormalizedCoord C θ₀ z, coverPointNormalizedCoord_mem_tubeStrip hy hz, 0, 0, rfl, ?_, ?_, ?_⟩
  · simp only [FixedCurveCollar.coverCoords, GluingData.torusLattice, Int.cast_zero, zero_mul, add_zero, sub_zero]
    exact lt_trans (hy.norm_collarMap_lt_of_abs_le _ (abs_re_le_of_norm_le hz)).1 (by norm_num)
  · simp [FixedCurveCollar.coverCoords, GluingData.torusLattice, coverPointNormalizedCoord]
  · simp only [FixedCurveCollar.coverCoords, coverPointNormalizedCoord, Circle.coe_one, mul_one, Complex.conj_ofReal]

lemma closedPieceMap_coverPointNormalizedCoord [Fact CoverCoordsPropertiesHold] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (M : QuotientModel g C X)
    (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z)) = M.tubularInvolution.tube ((1, Circle.exp θ₀), -z) := by
  have hZ := hasCoverCoords_coverPointNormalizedCoord hy hz
  have hMt : g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ z) ∈ g.middleDomain := (((Fact.out : CoverCoordsPropertiesHold) g hy.isAdmissible).mem_middleDomain _ _ hZ).1
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hy.radius_lt_one
  have ha := M.tube_eq_pieceMap 1 θ₀ z _ hz1 hZ
  have hτ := M.involution_pieceMap (.middle, false) _ hMt
  unfold QuotientModel.closedPieceMap; rw [if_pos hMt]
  rw [← M.tubularInvolution.involution_tube_eq_tube_neg (1, Circle.exp θ₀) z hz1, ha]; exact hτ.symm

lemma arg_neg_conj_eq_arg_neg_inv (w : ℂ) (hw : w ≠ 0) :
    arg (-conj w) - arg (-w⁻¹) = 0 ∧ arg ((-conj w) / (-w⁻¹)) = 0 := by
  have hn : 0 < (normSq w)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 hw)
  constructor
  · rw [Complex.inv_def, ← neg_mul, Complex.arg_mul_real hn]; ring
  · rw [neg_div_neg_eq, div_inv_eq_mul, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg w)

end MonopoleEquations.MeridianConstruction

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.MeridianConstruction in
theorem existsHalfMeridianPath [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold] [Fact TubeStripPropertiesHold] [Fact ParameterBoundsHold] : ExistsHalfMeridianPath := by
  intro g hg C X _ _ _ M
  obtain ⟨θ₀, h0⟩ := exists_collarMap_eq_zero C
  have q0 : 0 < g.expNegDepth := Real.exp_pos _
  obtain ⟨r, rp, r1, hsm⟩ := exists_radius_collarMap_small C h0 (a := g.expNegDepth ^ 2 / 100) (by positivity)
  have hr0 : 100 ≤ g.heightUnit := by
    have := ((Fact.out : ParameterBoundsHold) g hg).depth_ge; unfold GluingData.heightUnit; linarith
  have hsmk := hg.1.isSmall
  have hy : MeridianConstructionConditions g C θ₀ r := ⟨hg, hr0, q0, hsmk.1, hsmk.2.1, h0, rp, r1, hsm⟩
  have sa := (Fact.out : TubeStripPropertiesHold) g hg
  have hz : ∀ s : ℝ, ‖meridianTubeCoord r s‖ ≤ r := fun s => (norm_meridianTubeCoord rp s).le
  have him : ∀ s : I, 0 ≤ (meridianTubeCoord r s).im := fun s => by
    rw [im_meridianTubeCoord]
    exact mul_nonneg rp.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, s.2.1]) (by nlinarith [Real.pi_pos, s.2.2]))
  have hmem : ∀ s : I, coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s) ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)) ∈ g.setOfLogRadiusGe 0 :=
    fun s => coverPointNormalizedCoord_mem_domain_and_logRadius_nonneg hy (hz s) (him s)
  have hm : ∀ s : ℝ, M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s))) =
      M.tubularInvolution.tube ((1, Circle.exp θ₀), (r : ℂ) * (Circle.exp (0 - π * s) : ℂ)) := fun s => by
    rw [closedPieceMap_coverPointNormalizedCoord M hy (hz s), neg_meridianTubeCoord_eq_mul_circleExp]
  have nf : ∀ s : ℝ, M.tubularInvolution.involution (M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)))) ≠
      M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s))) := fun s => by
    rw [closedPieceMap_coverPointNormalizedCoord M hy (hz s)]
    apply involution_tube_ne_self
    · rw [norm_neg, norm_meridianTubeCoord rp]; exact r1
    · intro h; have := norm_meridianTubeCoord rp s; rw [neg_eq_zero.1 h, norm_zero] at this; linarith
  have cont : Continuous fun s : I => g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have tc : ContinuousAt (g.normalizedTubeChart .horizontalNeg) (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)) :=
      (sa.isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalNeg _ (hmem s).1).contMDiffAt.continuousAt
    exact tc.comp (f := fun s : I => coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s))
      ((continuousAt_coverPointNormalizedCoord_meridianTubeCoord hy s).comp continuous_subtype_val.continuousAt)
  let β : C(I, ComplexTwoSpace) := ⟨fun s => g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (meridianTubeCoord r s)), cont⟩
  have hzm : ‖(-(r : ℂ))‖ ≤ r := by simp [abs_of_pos rp]
  have hzp : ‖(r : ℂ)‖ ≤ r := by simp [abs_of_pos rp]
  have b0 : β 0 = g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (-(r : ℂ))) := by simp [β, meridianTubeCoord_zero]
  have b1 : β 1 = g.normalizedTubeChart .horizontalNeg (coverPointNormalizedCoord C θ₀ (r : ℂ)) := by simp [β, meridianTubeCoord_one]
  have Pc0 := coverPointNormalizedCoord_mem_middlePieceAwayFromCorners hy hzm (by simp)
  have bt0 := radialTwist_logNorm_coverPointNormalizedCoord_snd hy hzm
  have nf0 : M.tubularInvolution.involution (M.closedPieceMap (β 0)) ≠ M.closedPieceMap (β 0) := nf (0 : I)
  have thc : Continuous fun s : I => arg (β s).1 := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hs : (β s).1 ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (re_normalizedTubeChart_coverPointNormalizedCoord_pos hy (hz s)))
    exact (Complex.continuousAt_arg hs).comp (f := fun s : I => (β s).1)
      (continuous_fst.comp β.continuous).continuousAt
  let θ : C(I, ℝ) := ⟨fun s => arg (β s).1, thc⟩
  refine ⟨(1, Circle.exp θ₀), r, 0, β, β 0, β 1,
    -2 * g.twists.radialTwist (logNorm (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2) + arg ((β 1).1 / (β 0).1 *
      exp ((2 * g.twists.radialTwist (logNorm (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2) : ℝ) * Complex.I)), rp, r1, ?_, ?_, fun s => hm s⟩
  · refine ⟨coverPointNormalizedCoord C θ₀ (-(r : ℂ)), Pc0.1, norm_coverPointNormalizedCoord_fst_of_im_eq_zero (by simp), one_lt_norm_coverPointNormalizedCoord_neg_snd hy, ⟨?_, nf0⟩, b0, ?_, rfl⟩
    · rw [b0]; exact Pc0.2
    · rw [b1, horizontalNegFoldingMap_coverPointNormalizedCoord_neg hy]
  · refine ⟨fun s => ⟨(hmem s).2, nf s⟩, rfl, rfl, θ, fun s => rfl, ?_⟩
    show arg (β 1).1 - arg (β 0).1 = _
    have hw0 : (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2 ≠ 0 := (coverPointNormalizedCoord_mem_tubeStrip hy hzm).2.1
    have hw1 : (coverPointNormalizedCoord C θ₀ (r : ℂ)).2 = (conj (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2)⁻¹ := by
      rw [coverPointNormalizedCoord_neg_snd_eq_inv_conj hy]; simp only [map_inv₀, Complex.conj_conj, inv_inv]
    rw [bt0, b1, b0, normalizedTubeChart_coverPointNormalizedCoord_fst hy hzp, normalizedTubeChart_coverPointNormalizedCoord_fst hy hzm, hw1, inv_inv]
    have := arg_neg_conj_eq_arg_neg_inv _ hw0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_add]
    rw [this.2]; linarith [this.1]

instance instFactExistsHalfMeridianPath
    [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold] [Fact TubeStripPropertiesHold] [Fact ParameterBoundsHold] : Fact ExistsHalfMeridianPath := ⟨existsHalfMeridianPath⟩

end MonopoleEquations.BubbleGluing
