import MonopoleEquations.ControlledCharts.ControlledChartFamilyFrameBound
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ControlledHolomorphicCharts
open BubbleGluing

def chosenControlledChart (c : ConstantChoice) (C ε L : ℝ) (u : ComplexTwoSpace) : ComplexTwoSpace → ComplexTwoSpace :=
  open Classical in if h : ∃ Φ, IsControlledHolomorphicChart c L u Φ C ε then h.choose else id

theorem chosenControlledChart_spec {c : ConstantChoice} {C ε L : ℝ} {u : ComplexTwoSpace} (h : ∃ Φ, IsControlledHolomorphicChart c L u Φ C ε) : IsControlledHolomorphicChart c L u (chosenControlledChart c C ε L u) C ε := by
  unfold chosenControlledChart; rw [dif_pos h]; exact h.choose_spec

theorem frameBound_mono {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hK : K ≤ K') :
    FrameBoundedOn e S k K' := fun x hx => ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j hj).trans hK⟩

theorem functionBound_mono {f : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn f S k K) (hK : K ≤ K') :
    IteratedFDerivBoundedOn f S k K' := fun x hx j hj => (h x hx j hj).trans hK

theorem tendsto_errorZoneDepth_atTop : Tendsto errorZoneDepth atTop atTop := by
  unfold errorZoneDepth; exact tendsto_rpow_atTop (by norm_num)

theorem eventually_mul_exp_neg_errorZoneDepth_lt (K a : ℝ) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, K * Real.exp (-(a * errorZoneDepth L)) < δ := by
  have h1 : Tendsto (fun L => -(a * errorZoneDepth L)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_errorZoneDepth_atTop.const_mul_atTop ha)
  have h2 : Tendsto (fun L => K * Real.exp (-(a * errorZoneDepth L))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_atBot.comp h1).const_mul K
  rw [mul_zero] at h2
  exact h2.eventually_lt_const hδ

end ControlledHolomorphicCharts

open ControlledHolomorphicCharts BubbleGluing

theorem gluedStructureControlledByCharts [Fact ExistsChartEverywhere] [Fact GluedFrameSmoothOnPotentialDomain] [Fact MiddleDomainDepthStable] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds]
    [Fact NearPotentialFrameBounds] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] : BubbleGluing.MiddlePieceQuasiCharts := by
  have hCh : ExistsChartEverywhere := Fact.out
  have hGS : GluedFrameSmoothOnPotentialDomain := Fact.out
  have hMN : MiddleDomainDepthStable := Fact.out
  unfold ExistsChartEverywhere at hCh
  unfold GluedFrameSmoothOnPotentialDomain at hGS
  unfold MiddleDomainDepthStable at hMN
  unfold MiddlePieceQuasiCharts
  filter_upwards [hCh, hGS, hMN] with c hCh hGS hMN
  obtain ⟨C, hC1, hL⟩ := hCh
  obtain ⟨CG, -, hGL⟩ := hGS
  have hC0 : 0 < C := by linarith
  set ε : ℝ → ℝ := fun L => C * Real.exp (-(errorZoneDepth L / 4)) with hεdef
  let P : ℝ × ComplexTwoSpace → Prop := fun q => IsControlledHolomorphicChart c q.1 q.2 (chosenControlledChart c C (ε q.1) q.1 q.2) C (ε q.1) ∧
    ε q.1 ≤ 1 / (2 * C) ∧ ∀ x ∈ ball (0 : RealFourSpace) 1,
      pullbackGluedMetricOperator c q.1 (chosenControlledChart c C (ε q.1) q.1 q.2) x ∈ posDefComplexLinearOperators ∧ (pullbackGluedStructureMap c q.1 (chosenControlledChart c C (ε q.1) q.1 q.2) x).IsInvertible
  obtain ⟨C', hC'1, hfam⟩ := exists_uniform_frameBoundedOn_of_chart_family c C hC1 (ι := {q // P q}) (fun i => i.1.1) (fun i => i.1.2)
    (fun i => chosenControlledChart c C (ε i.1.1) i.1.1 i.1.2) (fun i => ε i.1.1) (fun i => by positivity)
    (fun i => i.2.2.1) (fun i => i.2.1) (fun i => i.2.2.2)
  refine ⟨max C C', le_trans hC1 (le_max_left _ _), ?_⟩
  have hsmall : ∀ᶠ L in atTop, ε L ≤ 1 / (2 * C) := by
    filter_upwards [eventually_mul_exp_neg_errorZoneDepth_lt C (1 / 4) (by norm_num) (1 / (2 * C)) (by positivity)] with L hL
    show C * Real.exp (-(errorZoneDepth L / 4)) ≤ _
    have : -(errorZoneDepth L / 4) = -(1 / 4 * errorZoneDepth L) := by ring
    rw [this]; exact hL.le
  have hkv : ∀ᶠ L in atTop, C' * ε L ≤ Real.exp (-(errorZoneDepth L / 10)) := by
    filter_upwards [eventually_mul_exp_neg_errorZoneDepth_lt (C' * C) (3 / 20) (by norm_num) 1 one_pos] with L hL
    have he : C' * ε L = C' * C * Real.exp (-(3 / 20 * errorZoneDepth L)) * Real.exp (-(errorZoneDepth L / 10)) := by
      show C' * (C * Real.exp (-(errorZoneDepth L / 4))) = _
      rw [mul_assoc (C' * C), ← Real.exp_add]; ring_nf
    rw [he]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hL.le
  filter_upwards [hL, hGL, hMN, hsmall, hkv] with L hL hGL hMN hsmall hkv
  intro g hgk hgL u hu hsh
  subst hgL
  obtain ⟨-, -, hMN2⟩ := hMN g hgk rfl
  have huMp : u ∈ genericLocus := hu.1.1
  have huR := hMN2 u hu hsh u huMp (fun D => by simp)
  have hex : ∃ Φ, IsControlledHolomorphicChart c g.depth u Φ C (ε g.depth) := hL u huR.2
  have hPh := chosenControlledChart_spec hex
  set Φ := chosenControlledChart c C (ε g.depth) g.depth u with hΦdef
  have himg : ∀ x ∈ ball (0 : RealFourSpace) 1, Φ (realFourSpaceToComplexPair x) ∈ g.middleDomain ∧ Φ (realFourSpaceToComplexPair x) ∈ c.potentialDomain (scaleParameter c g.depth) := by
    intro x hx
    refine hMN2 u hu hsh _ (hPh.analyticAt_complexDerivDet_ne_zero x hx).2.2.1 (fun D => ?_)
    have key := (convex_ball (0 : RealFourSpace) 1).norm_image_sub_le_of_norm_fderiv_le (f := logDepth c D ∘ realMapOfComplexPairMap Φ)
      (fun y hy => (hPh.depth_deriv_bounded D y hy).1.self_of_nhds.differentiableAt (by simp))
      (fun y hy => (hPh.depth_deriv_bounded D y hy).2.1) (mem_ball_self one_pos) hx
    simp only [Function.comp_apply, logDepth, realFourSpaceToComplexPair_realMapOfComplexPairMap, realFourSpaceToComplexPair_zero, hPh.map_zero, sub_zero,
      Real.norm_eq_abs] at key
    have hx1 : ‖x‖ < 1 := by simpa using hx
    calc _ ≤ 1 / 10 ^ 5 * ‖x‖ := key
      _ ≤ 1 / 10 ^ 5 := by nlinarith [norm_nonneg x]
  have hR : ∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric (pullbackGluedStructureMap c g.depth Φ) (pullbackGluedMetricOperator c g.depth Φ)) (c.gluedFrame g.depth) (realMapOfComplexPairMap Φ) x)
      True ∧ pullbackGluedMetricOperator c g.depth Φ x ∈ posDefComplexLinearOperators ∧ (pullbackGluedStructureMap c g.depth Φ x).IsInvertible := by
    intro x hx
    obtain ⟨han, hj, -⟩ := hPh.analyticAt_complexDerivDet_ne_zero x hx
    obtain ⟨-, hHC, hth, -⟩ := hGL.2.2 _ (himg x hx).2
    exact isOrientedOrthogonal_frameChange_and_pullback_posDef c g.depth Φ x han hj hHC hth
  have hP : P (g.depth, u) := ⟨hPh, hsmall, fun x hx => (hR x hx).2⟩
  obtain ⟨hsm, hFB, hfB, hKV⟩ := hfam ⟨(g.depth, u), hP⟩
  refine ⟨realMapOfComplexPairMap Φ, frameOfMetric (pullbackGluedStructureMap c g.depth Φ) (pullbackGluedMetricOperator c g.depth Φ), ?_, ?_, ?_, hsm, fun x hx => (hR x hx).1,
    frameBound_mono hFB (le_max_right _ _), functionBound_mono hfB (le_max_right _ _), ?_, ?_, ?_⟩
  · rw [realMapOfComplexPairMap_zero, hPh.map_zero]
  · intro x hx
    exact ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (hPh.analyticAt_complexDerivDet_ne_zero x hx).1).1.self_of_nhds.contDiffWithinAt
  · intro x hx
    show realFourSpaceToComplexPair (realMapOfComplexPairMap Φ x) ∈ g.middleDomain ∩ c.potentialDomain (scaleParameter c g.depth)
    rw [realFourSpaceToComplexPair_realMapOfComplexPairMap]; exact himg x hx
  · exact ⟨hKV.1.trans hkv, hKV.2.1.trans hkv, hKV.2.2.trans hkv⟩
  · obtain ⟨n, hn, hnle⟩ := hPh.multiplicity_bounded
    refine ⟨n, hn, hnle.trans ?_⟩
    have h0 : 0 ≤ C * ∏ D, (c.lengthOffset + c.depth D u) := (Nat.cast_nonneg n).trans hnle
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ((mul_nonneg_iff_of_pos_left hC0).1 h0)
  · intro D
    exact ⟨fun x hx => (hPh.depth_deriv_bounded D x hx).1.self_of_nhds.contDiffWithinAt,
      fun x hx j hj => ((hPh.depth_deriv_bounded D x hx).2.2 j hj).trans (le_max_left _ _),
      fun x hx => ((hPh.depth_deriv_bounded D x hx).2.1).trans (by norm_num)⟩

instance instFactGluedStructureControlledCharts
    [Fact ExistsChartEverywhere] [Fact GluedFrameSmoothOnPotentialDomain] [Fact MiddleDomainDepthStable] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds]
    [Fact NearPotentialFrameBounds] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] : Fact BubbleGluing.MiddlePieceQuasiCharts :=
  ⟨gluedStructureControlledByCharts⟩

end MonopoleEquations
