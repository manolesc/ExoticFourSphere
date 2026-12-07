import MonopoleEquations.BubbleTreeModels.RescalingMapSmoothness
import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem coordinatePotential_flat (A : GaugePotential r s) : coordinatePotential Frame.flat A = A := by
  funext x
  ext1 i
  simp [coordinatePotential, pullbackPotential, pullbackTensorMap, Frame.coframe, Frame.flat]

theorem tendsto_evalSampleFunctional_vertexPairing_of_eq_some [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] [Fact LeftRightMulIsDoubleCover]
    [Fact BlowUpFrameTendstoFlat] (h𝒜 : 𝒜.IsAdmissible)
    (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
    {ε₀ : ℝ} {k : ℕ} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
    {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
    {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hAC : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜)
    {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hgood : T.IsGenericParameter σ as θ₀)
    (hwt : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (j : Fin k) (i : Fin σ.numNodes) {w : Fin T.numVertices} (hi : as i = some w)
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).evalSampleFunctional 𝒟.metric C σ (fun _ => none) (θ n) j (.vertexPairing i φ v))
      l (𝓝 (T.evalSampleFunctional 𝒟.metric C σ as θ₀ j (.vertexPairing i φ v))) := by
  classical
  set a := σ.chartIndex i with ha
  have hN := hΘ.2 i
  rw [hi] at hN
  obtain ⟨hpt, hpos, Y, hYeq, hYc, hgc⟩ := hN
  have hTC := hAC.tendsto_changeCharts a
  have hchw : ch a w = a := (hAC.chartChoice_spec a).2 w hpt
  set Sp : ℍ × ℍ := (T.changeCharts (ch a)).spinFrame w with hSpdef
  have hSp : Sp = ((T.spinFrame w).1 * (T.chartTransition a w).1, (T.spinFrame w).2 * (T.chartTransition a w).2.1) := by
    simp [hSpdef, BubbleTree.changeCharts, BubbleTree.chartTransition, hchw]
  have hov : 𝒜.chart (T.chartIndex w) (T.basePoint w) ∈ 𝒜.overlap (T.chartIndex w) a :=
    ⟨(𝒜.chart (T.chartIndex w)).map_source (hAC.tree_isAdmissible.basePoint_mem_chart_source w).1, by
      simp only [mem_preimage, (𝒜.chart (T.chartIndex w)).left_inv (hAC.tree_isAdmissible.basePoint_mem_chart_source w).1]; exact hpt⟩
  have hk := ChartCutoffEstimates.norm_eq_one_of_mem_unitary_spinGaugeMonoid (T.bundle.1.liftedTransition_mem_unitary (T.chartIndex w) a _ hov)
  have hsp := hAC.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary w
  have hS1 : ‖Sp.1‖ = 1 := by rw [hSp]; simp only [BubbleTree.chartTransition, norm_mul, hsp.1, hk.1, mul_one]
  have hS2 : ‖Sp.2‖ = 1 := by rw [hSp]; simp only [BubbleTree.chartTransition, norm_mul, hsp.2.1, hk.2.1, mul_one]
  set ξ₀ := θ₀.2 i with hξ₀
  set P0 : RealFourSpace × ℝ × GaugeGroup 1 0 := (ξ₀.1, ξ₀.2.1, ξ₀.2.2.1)
  have hY : Tendsto Y l (𝓝 ξ₀.1) :=
    (Continuous.tendsto (continuous_fst (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0)) P0).comp hYc
  have hc' : Tendsto (fun n => ((θ n).2 i).2.1 / lam w n) l (𝓝 ξ₀.2.1) :=
    (Continuous.tendsto ((continuous_fst (X := ℝ) (Y := GaugeGroup 1 0)).comp
      (continuous_snd (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0))) P0).comp hYc
  have hq : Tendsto (fun n => ((θ n).2 i).2.2.1) l (𝓝 ξ₀.2.2.1) :=
    (Continuous.tendsto ((continuous_snd (X := ℝ) (Y := GaugeGroup 1 0)).comp
      (continuous_snd (X := RealFourSpace) (Y := ℝ × GaugeGroup 1 0))) P0).comp hYc
  obtain ⟨hlpos, hlam0, hzv'⟩ := hTC.scale_pos_and_tendsto w
  have hzv : Tendsto (zv a w) l (𝓝 (𝒜.chart a (T.basePoint w))) := by
    simpa [BubbleTree.changeCharts, hchw] using hzv'
  set z₀ := 𝒜.chart a (T.basePoint w) with hz₀
  have hz₀U : z₀ ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hpt
  have hU : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
  have hρ := (ChartCutoffEstimates.cutoffs_ne_zero_of_weightDensity_ne_zero T 𝒟.metric C σ as θ₀ ε₀ hwt).2 i
  rw [hi] at hρ
  simp only [BubbleTree.localModel, if_pos hpt] at hρ
  obtain ⟨δ, hδ, hδU, hδrt⟩ : ∃ δ > 0, ball z₀ δ ⊆ 𝒜.chartTarget a ∧ ∀ x ∈ ball z₀ δ, C.outerCutoff a x = 1 := by
    have h1 : ∀ᶠ x in 𝓝 z₀, C.outerCutoff a x = 1 :=
      ((C.outerCutoff_eventually_eq_one a).filter_mono (nhds_le_nhdsSet (subset_tsupport _ hρ)))
    have h2 : ∀ᶠ x in 𝓝 z₀, x ∈ 𝒜.chartTarget a := hU.mem_nhds hz₀U
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨δ, hδ, fun x hx => (hδs hx).2, fun x hx => (hδs hx).1⟩
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := hTC.tendsto_base.tendsto_time
  have hSC : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric T.configuration.time).frame a) :=
    tendstoSmoothLocally_of_tendsto_param (F := fun t x => (𝒟.metric t).frame a x) hU (𝒟.isSmoothFamily_metric a) ht
  have hOiso : ∀ (_ : ι) (u : RealFourSpace), ‖leftRightMulCLM (star Sp.1) (star Sp.2) u‖ = ‖u‖ := fun _ u =>
    (((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (by rw [norm_star, hS1]) (by rw [norm_star, hS2])).1 u)
  have hBF := (Fact.out : BlowUpFrameTendstoFlat).1 ι l (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric T.configuration.time).frame a) (𝒜.chartTarget a)
    (zv a w) z₀ (lam w) (fun _ => leftRightMulCLM (star Sp.1) (star Sp.2)) ((𝒟.metric T.configuration.time).frame_isSmoothOn a) hz₀U hSC hzv hlam0
    hOiso
  set E₀ := (𝒟.metric T.configuration.time).frame a z₀ with hE₀def
  have hE₀ : E₀.IsInvertible := ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible z₀ hz₀U
  have he_cont : ∀ {x : ι → RealFourSpace}, Tendsto x l (𝓝 z₀) →
      Tendsto (fun n => (𝒟.metric (z n).time).frame a (x n)) l (𝓝 E₀) := by
    intro x hx
    have hc : ContinuousAt (fun w : ℝ × RealFourSpace => (𝒟.metric w.1).frame a w.2) (T.configuration.time, z₀) :=
      ((𝒟.isSmoothFamily_metric a).continuousOn.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz₀U⟩))
    exact hc.tendsto.comp (ht.prodMk_nhds hx)
  set O : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star Sp.1) (star Sp.2) with hOdef
  have hrm : ∀ n, rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp (Y n) =
      zv a w n + (lam w n • ((𝒟.metric (z n).time).frame a (zv a w n) ∘L O)) (Y n) := fun n => rescalingMap_apply _ _ _ _ _
  have hξ1 : Tendsto (fun n => ((θ n).2 i).1) l (𝓝 z₀) := by
    have h1 : Tendsto (fun n => zv a w n + (lam w n • ((𝒟.metric (z n).time).frame a (zv a w n) ∘L O)) (Y n)) l
        (𝓝 (z₀ + ((0 : ℝ) • (E₀ ∘L O)) ξ₀.1)) :=
      hzv.add (tendsto_apply_of_tendsto_baseSpace (hlam0.smul ((he_cont hzv).mul tendsto_const_nhds)) hY)
    rw [zero_smul, ContinuousLinearMap.zero_apply, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hYeq] with n hn
    rw [hn, hrm]
  set qq : ι → ℍ := fun n => ((θ n).2 i).2.2.1.1.1 0
  set L' : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => (((θ n).2 i).2.1 / lam w n) • (leftRightMulCLM Sp.1 Sp.2 ∘L
    (((𝒟.metric (z n).time).frame a (zv a w n)).inverse ∘L ((𝒟.metric (z n).time).frame a ((θ n).2 i).1 ∘L leftRightMulCLM (qq n) 1)))
    with hL'def
  set L₀ : RealFourSpace →L[ℝ] RealFourSpace := ξ₀.2.1 • (leftRightMulCLM Sp.1 Sp.2 ∘L leftRightMulCLM (ξ₀.2.2.1.1.1 0) 1) with hL₀def
  have hL' : Tendsto L' l (𝓝 L₀) := by
    have h1 : Tendsto (fun n => ((𝒟.metric (z n).time).frame a (zv a w n)).inverse) l (𝓝 E₀.inverse) :=
      ((hE₀.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto).comp (he_cont hzv)
    have h3 : Tendsto (fun n => leftRightMulCLM (qq n) 1) l (𝓝 (leftRightMulCLM (ξ₀.2.2.1.1.1 0) 1)) :=
      (continuous_leftRightMulCLM_one.tendsto _).comp ((continuous_gaugeGroup_coe_apply_zero.tendsto _).comp hq)
    have h4 := hc'.smul ((tendsto_const_nhds (x := leftRightMulCLM Sp.1 Sp.2)).mul (h1.mul ((he_cont hξ1).mul h3)))
    have e1 : E₀.inverse * (E₀ * leftRightMulCLM (ξ₀.2.2.1.1.1 0) 1) = leftRightMulCLM (ξ₀.2.2.1.1.1 0) 1 := by
      rw [← mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hE₀.inverse_comp_self]; rfl
    rw [e1] at h4
    exact h4
  have hL₀ : L₀.IsInvertible :=
    isInvertible_smul ((isInvertible_leftRightMulCLM hS1 hS2).comp (isInvertible_leftRightMulCLM (ChartCutoffEstimates.norm_gaugeGroup_one_zero_eq_one _) norm_one)) hpos.ne'
  obtain ⟨Rφ, hRφ⟩ := hφ.2.isCompact.isBounded.exists_norm_le
  set R₀ : ℝ := ‖ξ₀.1‖ + ‖L₀‖ * max Rφ 0 + 2 with hR₀
  have hR₀2 : 2 ≤ R₀ := by
    have h1 := norm_nonneg ξ₀.1
    have h2 : 0 ≤ ‖L₀‖ * max Rφ 0 := mul_nonneg (norm_nonneg L₀) (le_max_right _ _)
    linarith
  set β : RealFourSpace → ℝ := fun y => max 0 (min 1 (R₀ + 1 - ‖y‖)) with hβdef
  have hβc : Continuous β := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1 := fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hβ1 : ∀ y, ‖y‖ ≤ R₀ → β y = 1 := fun y hy => by
    simp only [hβdef]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hβsupp : tsupport β ⊆ closedBall 0 (R₀ + 1) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    apply hy
    simp only [hβdef]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hβcs : HasCompactSupport β := (isCompact_closedBall 0 (R₀ + 1)).of_isClosed_subset (isClosed_tsupport _) hβsupp
  have hβU : tsupport β ⊆ ball 0 (R₀ + 2) := hβsupp.trans (closedBall_subset_ball (by linarith))
  have hlim₀ : ∀ z ∈ tsupport φ, ‖ξ₀.1 + L₀ z‖ ≤ R₀ - 2 := by
    intro z hz
    have h1 := norm_add_le ξ₀.1 (L₀ z)
    have h2 := L₀.le_opNorm z
    have h3 : ‖z‖ ≤ max Rφ 0 := (hRφ z hz).trans (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg L₀)
    linarith
  set ct : ι → RealFourSpace → V := fun n y => lam w n ^ 2 • P.quaternionMul Sp.2
    ((χ n j).1 a (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp y)) with hctdef
  have hYR : ∀ᶠ n in (l : Filter ι), ‖Y n‖ < R₀ := by
    have h0 : ‖ξ₀.1‖ < R₀ := by
      have := hlim₀
      have h2 : 0 ≤ ‖L₀‖ * max Rφ 0 := mul_nonneg (norm_nonneg L₀) (le_max_right _ _)
      linarith
    exact ((continuous_norm.tendsto _).comp hY).eventually (gt_mem_nhds h0)
  have hEV := hBF.2 δ hδ (R₀ + 2)
  have hAF := eventually_forall_mem_dist_affine_lt hφ.2.isCompact hY hL' one_pos
  have hEq : ∀ᶠ n in (l : Filter ι),
      (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).evalSampleFunctional 𝒟.metric C σ (fun _ => none) (θ n) j (.vertexPairing i φ v) =
      ∫ x, φ x * ((((θ n).2 i).2.1 / lam w n) ^ 2 * β (Y n + L' n x) *
        ⟪P.quaternionMul Sp.2 v, P.groupAction (star (segmentParallelTransport (coordinatePotential (rescaledFrame ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp)
          (rescaledPotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (zv a w n) (lam w n) Sp)) (Y n) (Y n + L' n x) *
            ((θ n).2 i).2.2.2.1)) (ct n (Y n + L' n x))⟫) := by
    filter_upwards [hYeq, hEV, hAF, hYR] with n hn1 hn2 hn3 hn4
    obtain ⟨hinv, hball⟩ := hn2
    simp only [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, ChartPotentialData.radialGauge, ChartPotentialData.affineChart, ChartPotentialData.linearPart, BubbleTree.ofStabilizedConfiguration]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : φ x = 0
    · simp [hx]
    have hxK : x ∈ tsupport φ := subset_tsupport _ hx
    have hY' : ‖Y n + L' n x‖ < R₀ := by
      have h1 := hn3 x hxK
      have h2 := hlim₀ x hxK
      have h3 := norm_le_norm_add_norm_sub' (Y n + L' n x) (ξ₀.1 + L₀ x)
      rw [dist_eq_norm] at h1
      linarith
    have hseg : ∀ y ∈ segment ℝ (Y n) (Y n + L' n x),
        ((𝒟.metric (z n).time).frame a (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp y)).IsInvertible := by
      intro y hy
      have hyB : y ∈ ball (0 : RealFourSpace) (R₀ + 2) :=
        (convex_ball (0 : RealFourSpace) (R₀ + 2)).segment_subset (mem_ball_zero_iff.2 (by linarith))
          (mem_ball_zero_iff.2 (by linarith)) hy
      have h1 : rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp y ∈ ball z₀ δ := hball y hyB
      exact ((𝒟.metric (z n).time).frame_isSmoothOn a).isInvertible _ (hδU h1)
    have hrtβ : C.outerCutoff a (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp (Y n + L' n x)) =
        β (Y n + L' n x) := by
      have h1 : rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp (Y n + L' n x) ∈ ball z₀ δ :=
        hball _ (mem_ball_zero_iff.2 (by linarith))
      rw [hδrt _ h1, hβ1 _ hY'.le]
    have hOinv : ∀ u, leftRightMulCLM (star Sp.1) (star Sp.2) (leftRightMulCLM Sp.1 Sp.2 u) = u := fun u =>
      congrArg (fun F : RealFourSpace →L[ℝ] RealFourSpace => F u) (leftRightMulCLM_comp_star_eq_id hS1 hS2).2
    have hk : ((θ n).2 i).1 + (((θ n).2 i).2.1 • ((𝒟.metric (z n).time).frame a ((θ n).2 i).1 ∘L
        leftRightMulCLM (((θ n).2 i).2.2.1.1.1 0) 1)) x =
        rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp (Y n + L' n x) := by
      rw [rescalingMap_apply, map_add, ← add_assoc, ← rescalingMap_apply, ← hn1]
      congr 1
      simp only [hL'def, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul,
        hOinv, hinv.self_apply_inverse]
      congr 1
      have := hlpos n
      field_simp
    rw [hk, hn1]
    exact integrand_eq_rescaled_integrand P hP ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (zv a w n) (hlpos n) Sp hS1 hS2 hinv (Y n)
      (Y n + L' n x) hseg ((χ n j).1 a) _ _ _ _ _ hrtβ v
  set kF : Finset RealFourSpace := (Finset.univ.filter fun c => T.parent c = some w).image T.attachingPoint with hkF
  have hkids : (T.changeCharts (ch a)).childAttachPoints w = ↑kF := by
    ext u
    simp only [BubbleTree.childAttachPoints, BubbleTree.changeCharts, hkF, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp [hc]⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp [hc]⟩
  have hsubF : ball (0 : RealFourSpace) (R₀ + 2) \ ↑kF ⊆ ((T.changeCharts (ch a)).childAttachPoints w)ᶜ := by
    rw [hkids]; exact fun u hu => hu.2
  have hOF : IsOpen (ball (0 : RealFourSpace) (R₀ + 2) \ ↑kF) := isOpen_ball.sdiff kF.finite_toSet.isClosed
  have hTn : ∀ᶠ n in (l : Filter ι), (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).IsAdmissible 𝒟 ε₀ := hAC.eventually_trivialTree_isAdmissible
  have hch' : (T.changeCharts (ch a)).chartIndex w = a := hchw
  have hAw := hTC.tendsto_rescaled_potential w
  rw [hch'] at hAw
  have hχw := hTC.tendsto_bubble_sections j w
  rw [hch'] at hχw
  have hχw' : TendstoSmoothLocally (l : Filter ι) (ball (0 : RealFourSpace) (R₀ + 2) \ ↑kF) (fun n x => P.groupAction (gv a w n x) (ct n x))
      (T.bubbleComponent j w) := by
    have e1 : (fun n x => P.groupAction (gv a w n x) (ct n x)) = fun n y => lam w n ^ 2 • P.groupAction (gv a w n y)
        (P.quaternionMul Sp.2 ((χ n j).1 a (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp y))) := by
      funext n x; simp only [hctdef, map_smul]
    rw [e1]; exact tendstoSmoothLocally_mono hχw hOF hsubF
  obtain ⟨D, Vb, hD, hVb, hvol, hest⟩ := ChartCutoffEstimates.exists_bound_integral_sq_cutoff_mul_norm_sq (V := V) h𝒜 𝒟 C a (|T.configuration.time| + 1)
  have htR : ∀ᶠ n in (l : Filter ι), |(z n).time| ≤ |T.configuration.time| + 1 := by
    have := (continuous_abs.tendsto _).comp ht
    exact (this.eventually (gt_mem_nhds (by linarith : |T.configuration.time| < |T.configuration.time| + 1))).mono fun n hn => hn.le
  have hzvδ : ∀ᶠ n in (l : Filter ι), zv a w n ∈ ball z₀ δ := hzv (ball_mem_nhds z₀ hδ)
  have hL2 : ∀ᶠ n in (l : Filter ι), ∫ y, β y ^ 2 * ‖ct n y‖ ^ 2 ≤ max (Vb * D) 1 := by
    filter_upwards [htR, hTn, hEV, hzvδ] with n hn hT hn2 hn3
    have hip := ChartCutoffEstimates.baseComponent_norm_sq_le_one 𝒟 _ hT j
    have hχs : (χ n j).1 ∈ B.negativeActionCocycle.smoothSections := (hT.component_mem j).1.1
    obtain ⟨hI, hle⟩ := hest ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).bundle.metric 𝒟.metric (z n).time).frameGeometry (z n).time hn rfl
      (χ n j).1 ((hχs.1.1 a).continuousOn) (ChartCutoffEstimates.isContinuous_inner_self_of_mem_smoothSections hP hχs) hip.1
    have hmap : MapsTo (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp) (ball (0 : RealFourSpace) (R₀ + 2)) (𝒜.chartTarget a) :=
      fun y hy => hδU (hn2.2 y hy)
    have hct : ContinuousOn (fun y => ct n y) (ball (0 : RealFourSpace) (R₀ + 2)) :=
      continuousOn_smul_quaternionMul_comp_rescalingMap P hP ((hχs.1.1 a).continuousOn) hmap (χ := (χ n j).1 a)
    have hs2 : tsupport (fun y => β y ^ 2) ⊆ ball (0 : RealFourSpace) (R₀ + 2) :=
      (tsupport_comp_subset (g := fun x : ℝ => x ^ 2) (by norm_num) β).trans hβU
    have hβ2 : HasCompactSupport (fun y => β y ^ 2) := hβcs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
    have hn2' : ContinuousOn (fun y => ‖ct n y‖ ^ 2) (ball (0 : RealFourSpace) (R₀ + 2)) :=
      (continuous_norm.comp_continuousOn hct).pow 2
    have hint : Integrable (fun y => β y ^ 2 * ‖ct n y‖ ^ 2) :=
      (continuous_mul_of_tsupport_subset isOpen_ball (hβc.pow 2) hs2 hn2').integrable_of_hasCompactSupport
        (hβ2.mul_right (f' := fun y => ‖ct n y‖ ^ 2))
    have hr := integral_sq_norm_rescaled_le P hP ((𝒟.metric (z n).time).frame a) (zv a w n) (hlpos n) Sp hS1 hS2 hn2.1 hI hβ01
      (fun y hy => hδrt _ (hn2.2 y (hβU (subset_tsupport _ hy)))) hint
    have hv : |((𝒟.metric (z n).time).frame a (zv a w n)).det|⁻¹ ≤ Vb :=
      hvol (z n).time hn (zv a w n) (subset_tsupport _ (show C.outerCutoff a (zv a w n) ≠ 0 by rw [hδrt _ hn3]; exact one_ne_zero))
    have hH0 : 0 ≤ ∫ x, C.outerCutoff a x ^ 2 * ‖(χ n j).1 a x‖ ^ 2 := integral_nonneg fun x => by positivity
    calc ∫ y, β y ^ 2 * ‖ct n y‖ ^ 2 ≤ |((𝒟.metric (z n).time).frame a (zv a w n)).det|⁻¹ *
          ∫ x, C.outerCutoff a x ^ 2 * ‖(χ n j).1 a x‖ ^ 2 := hr
      _ ≤ Vb * D := mul_le_mul hv hle hH0 hVb
      _ ≤ _ := le_max_left _ _
  have hL2₀ : ∫ y, β y ^ 2 * ‖T.bubbleComponent j w y‖ ^ 2 ≤ max (Vb * D) 1 := by
    have hO := (hAC.tree_isAdmissible.component_mem j).2 w
    have hI : Integrable (fun y => ‖T.bubbleComponent j w y‖ ^ 2) := hO.2.2
    have hpt : ∀ y, β y ^ 2 * ‖T.bubbleComponent j w y‖ ^ 2 ≤ ‖T.bubbleComponent j w y‖ ^ 2 := fun y => by
      have := hβ01 y
      have : β y ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖T.bubbleComponent j w y‖]
    have hint : Integrable (fun y => β y ^ 2 * ‖T.bubbleComponent j w y‖ ^ 2) :=
      hI.mono' ((((hβc.pow 2).mul ((continuous_norm.comp hO.1.continuous).pow 2))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt y)
    calc ∫ y, β y ^ 2 * ‖T.bubbleComponent j w y‖ ^ 2 ≤ ∫ y, ‖T.bubbleComponent j w y‖ ^ 2 := integral_mono hint hI hpt
      _ ≤ 1 := (ChartCutoffEstimates.baseComponent_norm_sq_le_one 𝒟 T hAC.tree_isAdmissible j).2.2.2 w
      _ ≤ _ := le_max_right _ _
  have hflat : Frame.flat.IsSmoothOn (ball (0 : RealFourSpace) (R₀ + 2)) :=
    ⟨isOpen_ball, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have hy₀B : ξ₀.1 ∈ ball (0 : RealFourSpace) (R₀ + 2) := by
    rw [mem_ball_zero_iff]
    have h2 : 0 ≤ ‖L₀‖ * max Rφ 0 := mul_nonneg (norm_nonneg L₀) (le_max_right _ _)
    linarith
  have hy₀F : ξ₀.1 ∉ kF := by
    have h := hgood.2.1 i
    rw [hi] at h
    intro hm
    apply h
    simp only [hkF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨c, hc, hce⟩ := hm
    exact ⟨c, hc, hce⟩
  have key := tendsto_integral_transported_section_comp_affine P hP l isOpen_ball (convex_ball (0 : RealFourSpace) (R₀ + 2)) kF
    (e := fun n => rescaledFrame ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) Sp) (e₀ := Frame.flat)
    (A := fun n => rescaledPotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (zv a w n) (lam w n) Sp) (A₀ := (T.bubble w).potential)
    (h := gv a w) (χ := ct) (χ₀ := T.bubbleComponent j w) (rt := β) (y := Y) (g := fun n => ((θ n).2 i).2.2.2.1)
    (b := Y) (L := L') (c := fun n => (((θ n).2 i).2.1 / lam w n) ^ 2)
    hflat (tendstoSmoothLocally_mono hBF.1 isOpen_ball (subset_univ _))
    (hEV.mono fun n hn => rescaledFrame_isSmoothOn ((𝒟.metric (z n).time).frame_isSmoothOn a) isOpen_ball hS1 hS2 hn.1
      (fun y hy => hδU (hn.2 y hy)))
    ((hEV.and hTn).mono fun n hn => contDiffOn_rescaledPotential (hn.2.isSolution.isSmoothConfiguration.isConnection.smooth a) (fun y hy => hδU (hn.1.2 y hy)))
    ((hAC.tree_isAdmissible.bubble_isInstanton w).contDiff_potential.contDiffOn)
    (fun x hx => hTC.gauge_unitNear w x (hsubF hx)) (tendstoSmoothLocally_mono hAw hOF hsubF)
    ((hEV.and hTn).mono fun n hn => continuousOn_smul_quaternionMul_comp_rescalingMap P hP (((hn.2.component_mem j).1.1.1.1 a).continuousOn)
      (fun y hy => hδU (hn.1.2 y hy)))
    (((hAC.tree_isAdmissible.component_mem j).2 w).1.continuous.continuousOn) hχw' hβc hβcs hβU (fun y => (hβ01 y).1)
    hL2 hL2₀ hy₀B hy₀F hY (fun n => ((θ n).2 i).2.2.2.2) ξ₀.2.2.2.2 hgc hY hL₀ hL' (hc'.pow 2)
    hφ.1.continuous hφ.2 (P.quaternionMul Sp.2 v)
  have key2 := key.congr' (hEq.mono fun n hn => hn.symm)
  convert key2 using 2
  simp only [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, ChartPotentialData.radialGauge, ChartPotentialData.affineChart, ChartPotentialData.linearPart, hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : φ x = 0
  · simp [hx]
  have hxK : x ∈ tsupport φ := subset_tsupport _ hx
  have hb1 : β (ξ₀.1 + L₀ x) = 1 := hβ1 _ (by linarith [hlim₀ x hxK])
  rw [hb1, coordinatePotential_flat]
  have e1 : (T.spinFrame w).2 * (T.chartTransition (σ.chartIndex i) w).2.1 = Sp.2 := by rw [hSp]
  have e2 : (T.spinFrame w).1 * (T.chartTransition (σ.chartIndex i) w).1 = Sp.1 := by rw [hSp]
  rw [e1, e2, inner_groupAction_quaternionMul_star P hP]

end SampleFunctionalConvergence
end MonopoleEquations
