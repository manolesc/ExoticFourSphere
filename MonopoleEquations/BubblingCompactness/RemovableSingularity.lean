import MonopoleEquations.BubblingCompactness.PuncturedBallJetExtension
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetExtension

theorem exists_ball_norm_iteratedFDeriv_le_of_uniformContDiffBound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace}
    (hU : IsOpen U) (q : RealFourSpace) (f : RealFourSpace → W) (h : ∀ k, UniformContDiffBound ⊤ (fun _ : Unit => U \ negRay q) k (fun _ => f)) :
    ∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ negRay q, ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  intro x hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨ρ, hρ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h k
  exact ⟨C, fun y hy => (eventually_top.1 hC ()).2.2 k le_rfl y ⟨hsub hy.1, hy.2⟩⟩

end PuncturedBallJetExtension

open PuncturedBallJetExtension in
theorem removableSingularity [Fact PuncturedJetBounded] [Fact StarShapedRadialGauge] [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformBoundIff]
    [Fact CurvatureGaugeCovariant] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact FactorwiseNormalizeIsSmoothRetraction] : RemovablePointSingularity := by
  intro r s V _ _ _ P τ hP D R hD
  have hR := hD.radius_pos
  set q := axisBasePoint R with hq
  have hq0 : q ≠ 0 := by
    intro h; have := norm_axisBasePoint hR; rw [← hq, h, norm_zero] at this; linarith
  set Om := ball (0 : RealFourSpace) (R / 4) \ negRay q with hOm
  have hOmo : IsOpen Om := isOpen_ball.sdiff (ExtensionAcrossLine.isClosed_negRay q)
  have hUo : IsOpen D.domain := by rw [hD.domain_eq]; exact isOpen_ball.sdiff isClosed_singleton
  set U0 := ball (0 : RealFourSpace) (R / 4) \ {0} with hU0
  have hU0o : IsOpen U0 := isOpen_ball.sdiff isClosed_singleton
  have hU0U : U0 ⊆ D.domain := by
    rw [hD.domain_eq]; exact sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hOmU0 : Om ⊆ U0 := fun y hy => ⟨hy.1, fun h => hy.2 (by
    rw [mem_singleton_iff.1 h]; exact zero_mem_negRay q)⟩
  have hOmU : Om ⊆ D.domain := hOmU0.trans hU0U
  have hKc : IsCompact (closedBall (0 : RealFourSpace) (R / 4)) := isCompact_closedBall _ _
  have hKB : closedBall (0 : RealFourSpace) (R / 4) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hFrS : ∀ S : Set RealFourSpace, IsOpen S → S ⊆ closedBall 0 (R / 4) →
      UniformlyBoundedFrames ⊤ (fun _ : Unit => S) (fun _ => D.frame) := fun S hS hSK =>
    uniformlyBoundedFrames_const_of_subset_isCompact isOpen_ball hD.frame_isSmoothOn hKc hKB hS hSK
  have hOmK : Om ⊆ closedBall 0 (R / 4) := fun y hy => ball_subset_closedBall hy.1
  have hqB : q ∈ ball (0 : RealFourSpace) (R / 4) := by
    rw [mem_ball_zero_iff, norm_axisBasePoint hR]; linarith
  have hstar : StarConvex ℝ q Om := starConvex_ball_diff_negRay hq0 hqB
  have hOmq : Om ⊆ ball q R := by
    intro y hy
    have h1 : dist y 0 < R / 4 := hy.1
    have h2 : dist (0 : RealFourSpace) q = R / 8 := by rw [dist_zero_left, norm_axisBasePoint hR]
    show dist y q < R
    linarith [dist_triangle y 0 q]
  obtain ⟨g0, hg0u, hg0b⟩ := (Fact.out : StarShapedRadialGauge) r s V P τ hP Unit ⊤
    (fun _ => D.restrict Om) (fun _ => q) R (hFrS Om hOmo hOmK)
    (eventually_top.2 fun _ => ⟨⟨isSmoothOn_mono hD.isSmooth.frame_isSmoothOn hOmo hOmU, hD.isSmooth.potential_contDiffOn.mono hOmU,
      hD.isSmooth.spinor_contDiffOn.mono hOmU⟩, hstar, hOmq⟩)
    (fun d => by
      obtain ⟨t, ht⟩ := exists_fieldJetBound_of_onPuncturedBall P τ hP D R hD d
      refine ⟨t, eventually_top.2 fun _ x hx => ?_⟩
      have h := ht x ⟨ball_subset_ball (by linarith) (hOmU0 hx).1, (hOmU0 hx).2⟩
      exact ⟨h.fieldStrength_jetLe, h.spinor_jetLe⟩)
  set g := g0 () with hg
  have hgU : IsSmoothUnitaryOn g Om := eventually_top.1 hg0u ()
  have hAb : ∀ k, UniformContDiffBound ⊤ (fun _ : Unit => Om) k (fun _ => gaugeTransform D.frame g D.potential) := fun k => (hg0b k).1
  have hΦb : ∀ k, UniformContDiffBound ⊤ (fun _ : Unit => Om) k (fun _ x => P.groupAction (g x) (D.spinor x)) :=
    fun k => (hg0b k).2
  have hAb' : ∀ k, UniformContDiffBound ⊤ (fun _ : Unit => ball (0 : RealFourSpace) (R / 4) \ negRay q) k
      (fun _ => gaugeTransform D.frame g D.potential) := hAb
  have hΦb' : ∀ k, UniformContDiffBound ⊤ (fun _ : Unit => ball (0 : RealFourSpace) (R / 4) \ negRay q) k
      (fun _ x => P.groupAction (g x) (D.spinor x)) := hΦb
  obtain ⟨Ab, hAbs, hAbe⟩ := (Fact.out : SmoothExtensionAcrossRay) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ball (0 : RealFourSpace) (R / 4)) q
    (gaugeTransform D.frame g D.potential) isOpen_ball (eventually_top.1 (hAb 0).choose_spec ()).2.1
    (exists_ball_norm_iteratedFDeriv_le_of_uniformContDiffBound isOpen_ball q _ hAb')
  obtain ⟨Φb, hΦbs, hΦbe⟩ := (Fact.out : SmoothExtensionAcrossRay) V (ball (0 : RealFourSpace) (R / 4)) q
    (fun x => P.groupAction (g x) (D.spinor x)) isOpen_ball (eventually_top.1 (hΦb 0).choose_spec ()).2.1
    (exists_ball_norm_iteratedFDeriv_le_of_uniformContDiffBound isOpen_ball q _ hΦb')
  have hgloc : ∀ x ∈ U0, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ negRay q,
      ‖iteratedFDeriv ℝ k g y‖ ≤ C := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU0o x hx
    refine ⟨ε / 2, by positivity, fun k => ?_⟩
    have hV'o : IsOpen (ball x (ε / 2) \ negRay q) :=
      isOpen_ball.sdiff (ExtensionAcrossLine.isClosed_negRay q)
    have hcl : closedBall x (ε / 2) ⊆ U0 := (closedBall_subset_ball (by linarith)).trans hsub
    have hV'O : ball x (ε / 2) \ negRay q ⊆ Om := fun y hy =>
      ⟨(hcl (ball_subset_closedBall hy.1)).1, hy.2⟩
    have hFr' := hFrS _ hV'o (hV'O.trans hOmK)
    have hUA : UniformContDiffBound ⊤ (fun _ : Unit => ball x (ε / 2) \ negRay q) k (fun _ => D.potential) :=
      ((Fact.out : UniformContDiffBoundComp) Unit RealFourSpace ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ⊤ (fun _ => ball x (ε / 2) \ negRay q) k
        (fun _ _ => (0 : ℝ))).2.2 D.domain (closedBall x (ε / 2)) D.potential hUo (isCompact_closedBall _ _)
        (hcl.trans hU0U) hD.isSmooth.potential_contDiffOn
        (eventually_top.2 fun _ => ⟨hV'o, fun y hy => ball_subset_closedBall hy.1⟩)
    have hUg : UniformContDiffBound ⊤ (fun _ : Unit => ball x (ε / 2) \ negRay q) k
        (fun _ => gaugeTransform D.frame g D.potential) :=
      ((Fact.out : UniformContDiffBoundClosure) Unit RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ⊤
        (fun _ => Om)).2.1 k k (fun _ => ball x (ε / 2) \ negRay q) _ (hAb k) le_rfl
        (eventually_top.2 fun _ => ⟨hV'o, hV'O⟩)
    have hT := ((Fact.out : GaugeTransformBoundIff) r s Unit ⊤ (fun _ => ball x (ε / 2) \ negRay q)
      (fun _ => D.frame) (fun _ => D.potential) (fun _ => g) k hFr'
      (eventually_top.2 fun _ => ⟨hgU.contDiffOn.mono hV'O, fun y hy => hgU.mem_unitary y (hV'O hy)⟩)
      hUA).1 hUg
    obtain ⟨C, hC⟩ := hT
    exact ⟨C, fun y hy => (eventually_top.1 hC ()).2.2 k (Nat.le_succ k) y hy⟩
  obtain ⟨gb, hgbs, hgbe⟩ := (Fact.out : SmoothExtensionAcrossRay) (GaugeAmbientAlgebra r s) U0 q g hU0o
    (hgU.contDiffOn.mono fun y hy => ⟨hy.1.1, hy.2⟩) hgloc
  have hnear : ∀ y ∈ Om, gb =ᶠ[𝓝 y] g := fun y hy =>
    Filter.eventually_of_mem (hOmo.mem_nhds hy) fun z hz => hgbe ⟨hOmU0 hz, hz.2⟩
  have hgbU : IsSmoothUnitaryOn gb U0 := ⟨hgbs, forall_mem_of_forall_mem_diff_negRay q hU0o
    ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.isClosed hgbs.continuousOn fun x hx => by
      rw [hgbe hx]; exact hgU.mem_unitary x ⟨hx.1.1, hx.2⟩⟩
  have heU0 : D.frame.IsSmoothOn U0 := isSmoothOn_mono hD.frame_isSmoothOn hU0o fun y hy =>
    ball_subset_ball (by linarith) hy.1
  refine ⟨gb, Ab, Φb, hgbU, hAbs, hΦbs, ?_, ?_⟩
  · show EqOn Ab (gaugeTransform D.frame gb D.potential) U0
    refine eqOn_of_eqOn_diff_negRay q hU0o (hAbs.continuousOn.mono fun y hy => hy.1)
      ((Fact.out : CurvatureGaugeCovariant) r s D.frame U0 D.potential gb heU0 (hD.isSmooth.potential_contDiffOn.mono hU0U) hgbU).1.continuousOn
      fun y hy => ?_
    have hyO : y ∈ Om := ⟨hy.1.1, hy.2⟩
    rw [hAbe hyO]
    exact gaugeTransform_apply_congr D.frame D.potential (hnear y hyO).symm
  · show EqOn Φb (fun x => P.groupAction (gb x) (D.spinor x)) U0
    refine eqOn_of_eqOn_diff_negRay q hU0o (hΦbs.continuousOn.mono fun y hy => hy.1)
      ((hP.contDiff_groupAction.continuous.comp_continuousOn hgbs.continuousOn).clm_apply
        (hD.isSmooth.spinor_contDiffOn.continuousOn.mono hU0U)) fun y hy => ?_
    have hyO : y ∈ Om := ⟨hy.1.1, hy.2⟩
    rw [hΦbe hyO]
    simp only [hgbe hy]

instance instFactRemovableSingularity
    [Fact PuncturedJetBounded] [Fact StarShapedRadialGauge] [Fact SmoothExtensionAcrossRay] [Fact GaugeTransformBoundIff] [Fact CurvatureGaugeCovariant]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact RemovablePointSingularity := ⟨removableSingularity⟩

end MonopoleEquations
