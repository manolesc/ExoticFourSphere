import MonopoleEquations.ExponentialDecay.LiftedSpinorFirstDerivativeBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem exists_invariant_spinorField_le_of_le_defectDensity [Fact RepresentationBracketIdentities] (hMZ : InterpolatedMetricFamilyProperties) {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (U₀ T : ℝ)
    {f : MatterSpace → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, f (bifundamentalDoubletFirstRep.groupAction g v) = f v) {κ : ℝ} (hκ : 0 < κ)
    (hfd : ∀ c z, f (spinorField c z) ≤ κ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ z₀ c e, SmallDefectDiscSolution t₀ t' U₀ b z₀ c e → (localConfigurationOnDisc z₀ c).IsSmooth →
      (∀ x, planeComplexCoord x ∈ ball z₀ 4 → (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) → f (spinorField c z₀) ≤ ε := by
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBall (0 : MatterSpace) |T|).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  set K := |Cf| * T ^ 2 + 1 with hK
  obtain ⟨b, hb, H⟩ := exists_le_of_integral_le_of_deriv_bounded (η := ε) (K := K) hε (by positivity)
  refine ⟨b / κ, by positivity, fun z₀ c e hD hok hjet => ?_⟩
  have hU := isOpen_preimage_complexCoord_ball z₀
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have hfdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hsub : ball z₀ 1 ⊆ ball z₀ 5 := ball_subset_ball (by norm_num)
  have key := H z₀ (fun x => f (liftedSpinor c x)) (fun w => κ * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c w) z₀
    (mem_ball_self one_pos) ?_ ((hD.integrableOn_defectDensity.mono_set hsub).const_mul κ) ?_ ?_
  · change f ((c (planeComplexCoord (complexEmbedding z₀))).snd) ≤ ε at key
    rwa [complexCoord_complexEmbedding] at key
  · intro w hw
    have hw5 : complexEmbedding w ∈ planeComplexCoord ⁻¹' ball z₀ 5 := complexCoord_complexEmbedding_mem_ball (ball_subset_ball (by norm_num) hw)
    have hw4 : planeComplexCoord (complexEmbedding w) ∈ ball z₀ 4 := complexCoord_complexEmbedding_mem_ball (ball_subset_ball (by norm_num) hw)
    have hd := differentiableAt_of_contDiffOn hU hΦ hw5
    obtain ⟨j0, j1, -, -⟩ := norm_covariantDerivs_le_of_fieldJetBound (hjet _ hw4)
    have hbd : ∀ k, |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv k (fun x => f (liftedSpinor c x)) (complexEmbedding w)| ≤ K := by
      intro k
      rw [directionalDeriv_comp_of_invariant QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary (Fact.out : UnitaryChartSmoothLocalInverse) hfdiff hinv _ _ k hd, ← Real.norm_eq_abs]
      have h1 := hCf (liftedSpinor c (complexEmbedding w)) (by
        rw [mem_closedBall, dist_zero_right]; exact j0.trans (le_abs_self T))
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h2 := mul_le_mul (h1.trans (le_abs_self Cf)) (j1 k) (norm_nonneg _) (abs_nonneg _)
      linarith
    exact ⟨hfdiff.differentiableAt.comp _ hd, hbd 0, hbd 2⟩
  · intro w hw
    refine ⟨mul_nonneg hκ.le (defectDensity_lower_bounds hMZ h₀ h' c w).1, ?_⟩
    change f ((c (planeComplexCoord (complexEmbedding w))).snd) ≤ _
    rw [complexCoord_complexEmbedding]
    exact hfd c w
  · rw [integral_const_mul]
    have : ∫ w in ball z₀ 1, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c w ≤ b / κ := by
      refine le_trans ?_ hD.integral_defectDensity_le
      refine setIntegral_mono_set hD.integrableOn_defectDensity ?_ (Eventually.of_forall hsub)
      exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w _ =>
        (defectDensity_lower_bounds hMZ h₀ h' c w).1)
    calc κ * ∫ w in ball z₀ 1, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c w ≤ κ * (b / κ) := by gcongr
      _ = b := by field_simp

theorem one_one_mk_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩ <;> simp [Prod.ext_iff, Unitary.star_mul_self_of_mem hg, Unitary.mul_star_self_of_mem hg]

theorem doubletFirstDefect_groupAction (hAA : FrameChangeActionProperties) (t₀ t' : ℝ) : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v,
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.groupAction g v) = doubletFirstDefect t₀ t' v := by
  intro g hg v
  have h := (hAA.1 _ _ (one_one_mk_mem_unitary hg) (one_one_mk_mem_unitary hg)).2.2.2.2.2.2.2.2 t₀ t' v
  simpa [QuaternionicRepresentation.positiveAction, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one] using h

theorem contDiff_weightedMomentMapNormSq (t : GaugeFactor 2 2 → ℝ) : ContDiff ℝ ∞ (bifundamentalDoubletFirstRep.weightedMomentMapNormSq t) := by
  have h1 : ∀ a α, ContDiff ℝ ∞ (fun v : MatterSpace => bifundamentalDoubletFirstRep.momentMap v a α) := by
    intro a α
    have : ContDiff ℝ ∞ (fun v : MatterSpace => bifundamentalDoubletFirstRep.polarizedMomentMap a v v) :=
      (bifundamentalDoubletFirstRep.polarizedMomentMap a).contDiff.clm_apply contDiff_id
    exact (EuclideanSpace.proj α).contDiff.comp this
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  exact ContDiff.sum fun a _ => ContDiff.sum fun α _ => contDiff_const.mul ((h1 a α).pow 2)

theorem contDiff_doubletFirstDefect (t₀ t' : ℝ) : ContDiff ℝ 1 (doubletFirstDefect t₀ t') := by
  have e : doubletFirstDefect t₀ t' = fun v => bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3 := by
    funext v; rw [(QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v).1]; ring
  rw [e]
  have h4 : ContDiff ℝ ∞ (fun v : MatterSpace => ‖v‖ ^ 4) := by
    have : (fun v : MatterSpace => ‖v‖ ^ 4) = fun v => (‖v‖ ^ 2) ^ 2 := by funext v; ring
    rw [this]; exact contDiff_norm_sq ℝ |>.pow 2
  exact ((contDiff_weightedMomentMapNormSq _).sub (h4.div_const 3)).of_le (by exact_mod_cast le_top)

theorem contDiff_sq_norm_sq_sub_three : ContDiff ℝ 1 (fun v : MatterSpace => (‖v‖ ^ 2 - 3) ^ 2) :=
  (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2).of_le (by exact_mod_cast le_top)

theorem sq_norm_sq_sub_three_groupAction : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v : MatterSpace,
    (fun v : MatterSpace => (‖v‖ ^ 2 - 3) ^ 2) (bifundamentalDoubletFirstRep.groupAction g v) = (fun v : MatterSpace => (‖v‖ ^ 2 - 3) ^ 2) v := by
  intro g hg v
  simp only [norm_groupAction_of_mem_unitary QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary hg]

end SpinConnectionCoefficientBounds
end MonopoleEquations
