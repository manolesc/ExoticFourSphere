import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology NNReal
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartChangeAttachingPoint

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem tendstoSmoothLocally_mono {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) (hU' : IsOpen U')
    (hs : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩

theorem isTransition_of_mapsTo {r s : ℕ} {e e' : Frame} {U U' U'' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} (h : IsTransition e U e' U' ψ k) (he : e'.IsSmoothOn U'') (hm : MapsTo ψ U U'') :
    IsTransition e U e' U'' ψ k :=
  ⟨⟨h.isLocalIsometry.source_smoothOn, he, h.isLocalIsometry.contDiffOn, hm, h.isLocalIsometry.norm_frameChange_apply, h.isLocalIsometry.fderiv_comp_frame_eq⟩, h.contDiffOn, h.mem_unitary⟩

theorem exists_bilipschitz_ball_of_fderiv_isInvertible {χ : RealFourSpace → RealFourSpace} {O : Set RealFourSpace} {x₀ : RealFourSpace} (hO : IsOpen O) (hx : x₀ ∈ O)
    (hχ : ContDiffOn ℝ ∞ χ O) (hinv : (fderiv ℝ χ x₀).IsInvertible) :
    ∃ τ > 0, ball x₀ τ ⊆ O ∧ ∃ c > 0, ∃ C ≥ (1 : ℝ), ∀ x ∈ ball x₀ τ, ∀ y ∈ ball x₀ τ,
      c * ‖x - y‖ ≤ ‖χ x - χ y‖ ∧ ‖χ x - χ y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨L, hL⟩ := hinv
  have hd : HasStrictFDerivAt χ (L : RealFourSpace →L[ℝ] RealFourSpace) x₀ := by
    rw [hL]; exact (hχ.contDiffAt (hO.mem_nhds hx)).hasStrictFDerivAt (by simp)
  set K : ℝ := ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  have hc0 : (0 : ℝ) < 1 / (2 * K) := by positivity
  obtain ⟨s, hs, hap⟩ := hd.approximates_deriv_on_nhds (c := ⟨1 / (2 * K), hc0.le⟩)
    (Or.inr (by exact_mod_cast hc0))
  obtain ⟨τ, hτ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs (hO.mem_nhds hx))
  refine ⟨τ, hτ, fun y hy => (hball hy).2, 1 / (2 * K), hc0, ‖(L : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1,
    by linarith [norm_nonneg (L : RealFourSpace →L[ℝ] RealFourSpace)], ?_⟩
  intro x hx' y hy'
  have ha : ‖χ x - χ y - (L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ ≤ 1 / (2 * K) * ‖x - y‖ :=
    hap x (hball hx').1 y (hball hy').1
  have h1 : ‖x - y‖ ≤ K * ‖(L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ := by
    calc ‖x - y‖ = ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace) ((L : RealFourSpace →L[ℝ] RealFourSpace) (x - y))‖ := by simp
    _ ≤ ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖(L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * _ := by gcongr; linarith
  have h1' : ‖x - y‖ / K ≤ ‖(L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ := by
    rw [div_le_iff₀ hKpos]; linarith
  have h2 : ‖(L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ ≤ ‖(L : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖x - y‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖(L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ - ‖χ x - χ y‖ ≤ ‖χ x - χ y - (L : RealFourSpace →L[ℝ] RealFourSpace) (x - y)‖ := by
    rw [norm_sub_rev (χ x - χ y)]; exact norm_sub_norm_le _ _
  have h4 := norm_sub_norm_le (χ x - χ y) ((L : RealFourSpace →L[ℝ] RealFourSpace) (x - y))
  have h5 : 1 / (2 * K) * ‖x - y‖ = ‖x - y‖ / K - 1 / (2 * K) * ‖x - y‖ := by
    field_simp; ring
  have hc1 : 1 / (2 * K) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [norm_nonneg (L.symm : RealFourSpace →L[ℝ] RealFourSpace)]
  have h6 : 1 / (2 * K) * ‖x - y‖ ≤ ‖x - y‖ := mul_le_of_le_one_left (norm_nonneg _) hc1
  constructor
  · linarith
  · nlinarith

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
theorem changeCharts_attachingPoint_of_parent_ne_none (T : BubbleTree B p.numWords k) (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (h : T.parent v ≠ none) : (T.changeCharts ch').attachingPoint v = T.attachingPoint v := by
  simp [BubbleTree.changeCharts, h]
theorem changeCharts_attachingPoint_of_parent_eq_none (T : BubbleTree B p.numWords k) (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (h : T.parent v = none) : (T.changeCharts ch').attachingPoint v = 𝒜.chart (ch' v) (T.basePoint v) := by
  simp [BubbleTree.changeCharts, h]
end

end ChartChangeAttachingPoint


open ChartChangeAttachingPoint in
theorem changeChartsPreservesTreeScales_holds [Fact RescaledConvergenceChartInvariant] [Fact BubbleTreeCombinatorics] [Fact NeckEstimates] [Fact AtlasPropertiesHold] : ChangeChartsPreservesTreeScales := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv H ch' hch
  have hadm : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have CT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv H
  have hsrc : ∀ v, T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source := fun v => (H.basePoint_mem_source v).1
  have hx₀ : ∀ v, T.chartBasePoint v ∈ 𝒜.overlap (T.chartIndex v) (ch' v) := fun v =>
    ⟨(𝒜.chart (T.chartIndex v)).map_source (hsrc v), by
      show (𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ (𝒜.chart (ch' v)).source
      rw [(𝒜.chart (T.chartIndex v)).left_inv (hsrc v)]; exact (hch v).1⟩
  have hbase : ∀ v, 𝒜.transition (T.chartIndex v) (ch' v) (T.chartBasePoint v) = 𝒜.chart (ch' v) (T.basePoint v) := fun v => by
    show 𝒜.chart (ch' v) ((𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v))) = _
    rw [(𝒜.chart (T.chartIndex v)).left_inv (hsrc v)]
  have hsp : ∀ v, (T.changeCharts ch').spinFrame v = ((T.spinFrame v).1 * (B.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).1,
      (T.spinFrame v).2 * (B.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).2.1) := fun v => by
    have h := T.bundle.2.1 (T.chartIndex v) (ch' v) _ (hx₀ v)
    show ((T.spinFrame v).1 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).1,
      (T.spinFrame v).2 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).2.1) = _
    rw [h.1, h.2]
  have hkids : ∀ v, (T.changeCharts ch').childAttachPoints v = T.childAttachPoints v := fun v => by
    show (T.changeCharts ch').attachingPoint '' _ = T.attachingPoint '' _
    exact Set.image_congr fun c hc => changeCharts_attachingPoint_of_parent_ne_none T ch' c
      (by rw [show T.parent c = some v from hc]; exact Option.some_ne_none v)
  have hrg : ∀ v, T.changeChartsGauge 𝒟 z ch' zv lam gv v = fun n => rescaledGaugeChange (frameSeq 𝒟 z (T.chartIndex v) n)
      (frameSeq 𝒟 z (ch' v) n) (zv v n) (𝒜.transition (T.chartIndex v) (ch' v) (zv v n)) (lam v n) (T.spinFrame v)
      ((T.spinFrame v).1 * (B.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).1,
        (T.spinFrame v).2 * (B.liftedTransition (T.chartIndex v) (ch' v) (T.chartBasePoint v)).2.1)
      (𝒜.transition (ch' v) (T.chartIndex v)) (SpinGaugeMonoid.gaugePart (B.liftedTransition (T.chartIndex v) (ch' v))) (gv v n) := fun v => by
    funext n; unfold BubbleTree.changeChartsGauge; rw [hsp v]; rfl
  have hchartInv := fun v => (Fact.out : RescaledConvergenceChartInvariant) r s V P 0 hS.isAdmissible ι l (𝒜.overlap (T.chartIndex v) (ch' v))
    (𝒜.overlap (ch' v) (T.chartIndex v)) (𝒜.transition (T.chartIndex v) (ch' v)) (𝒜.transition (ch' v) (T.chartIndex v)) (B.liftedTransition (T.chartIndex v) (ch' v))
    (frameSeq 𝒟 z (T.chartIndex v)) (frameSeq 𝒟 z (ch' v)) ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame (ch' v))
    (potentialSeq z (T.chartIndex v)) (potentialSeq z (ch' v)) (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v) (hx₀ v)
    (isSmoothOn_mono ((𝒟.metric T.configuration.time).frame_isSmoothOn _) (hadm.isOpen_overlap _ _) (hadm.overlap_subset _ _))
    (isSmoothOn_mono ((𝒟.metric T.configuration.time).frame_isSmoothOn _) (hadm.isOpen_overlap _ _) (hadm.overlap_subset _ _))
    (tendstoSmoothLocally_mono (CT.2.1 _) (hadm.isOpen_overlap _ _) (hadm.overlap_subset _ _))
    (tendstoSmoothLocally_mono (CT.2.1 _) (hadm.isOpen_overlap _ _) (hadm.overlap_subset _ _))
    (hadm.contDiffOn_transition _ _) (fun x hx => hadm.transition_mem_overlap _ _ x hx)
    (fun x hx => by rw [hadm.transition_transition _ _ _ x hx, hadm.transition_self _ x (hadm.overlap_subset _ _ hx)])
    (fun x hx => by rw [hadm.transition_transition _ _ _ x hx, hadm.transition_self _ x (hadm.overlap_subset _ _ hx)])
    (H.eventually_time_mem_and_isSmoothConfiguration.mono fun n h => ⟨isTransition_of_mapsTo ((𝒟.metric (z n).time).isTransition _ _)
      (isSmoothOn_mono ((𝒟.metric (z n).time).frame_isSmoothOn _) (hadm.isOpen_overlap _ _) (hadm.overlap_subset _ _))
      (fun x hx => hadm.transition_mem_overlap _ _ x hx), (h.2.isConnection.smooth _).mono (hadm.overlap_subset _ _),
      h.2.isConnection.eq_transitionPotential _ _⟩)
    (H.isBlowUpSequenceAt v)
  refine ⟨⟨H.tendstoModGaugeOffFinite, H.energyConcentration, H.mem_iff_exists_basePoint, H.eventually_time_mem_and_isSmoothConfiguration,
    fun v u h => ⟨(H.parent_lt_and_basePoint_eq v u h).1, (H.parent_lt_and_basePoint_eq v u h).2.1, (hch v).2 u h⟩,
    fun v => ⟨(hch v).1, fun h => changeCharts_attachingPoint_of_parent_eq_none T ch' v h⟩,
    fun v w hvw hp => ⟨(H.siblings_distinct v w hvw hp).1, fun hn =>
      (changeCharts_attachingPoint_of_parent_ne_none T ch' v hn).trans_ne (((H.siblings_distinct v w hvw hp).2 hn).trans_eq
        (changeCharts_attachingPoint_of_parent_ne_none T ch' w (hp ▸ hn)).symm)⟩,
    H.bubble_isSmoothAntiSelfDual, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro (v : Fin T.numVertices)
    obtain ⟨hScl, -, -, -, -, -⟩ := hchartInv v
    rw [hsp v]
    show IsBlowUpSequenceAt _ _ _ _ (𝒜.chart (ch' v) (T.basePoint v))
    rw [← hbase v]; exact hScl
  · intro (v : Fin T.numVertices) (u : Fin T.numVertices) hvu
    obtain ⟨hr, y, hy, hev⟩ := H.scale_ratio_tendsto_zero v u hvu
    obtain ⟨-, -, -, -, hY, -⟩ := hchartInv u
    obtain ⟨y₂, hy₂, hev₂⟩ := hY y (T.attachingPoint v) hy
    have hc : T.chartIndex v = T.chartIndex u := (H.parent_lt_and_basePoint_eq v u hvu).2.2
    have hc' := (hch v).2 u hvu
    have hne : T.parent v ≠ none := by rw [show T.parent v = some u from hvu]; exact Option.some_ne_none u
    refine ⟨hr, y₂, (changeCharts_attachingPoint_of_parent_ne_none T ch' v hne).symm ▸ hy₂, ?_⟩
    show ∀ᶠ n in (l : Filter ι), 𝒜.transition (T.chartIndex v) (ch' v) (zv v n) = rescalingMap ((𝒟.metric (z n).time).frame (ch' v))
      (𝒜.transition (T.chartIndex u) (ch' u) (zv u n)) (lam u n) ((T.changeCharts ch').spinFrame u) (y₂ n)
    rw [hsp u, hc, hc']
    filter_upwards [hev, hev₂] with n h1 h2
    rw [hc] at h1
    rw [h1]; exact h2
  · intro (v : Fin T.numVertices)
    obtain ⟨-, -, -, -, -, hvc⟩ := hchartInv v
    rw [hsp v, hrg v, hkids v]
    exact (hvc (gv v) (T.childAttachPoints v) (T.bubble v).potential (H.tendstoRescaledPotentialAwayFrom v)).1
  · intro (v : Fin T.numVertices)
    obtain ⟨hScl, -, hinv, hev2, -, -⟩ := hchartInv v
    rw [hbase v] at hScl hinv
    have hmem : 𝒜.chart (ch' v) (T.basePoint v) ∈ 𝒜.overlap (ch' v) (T.chartIndex v) :=
      hbase v ▸ hadm.transition_mem_overlap _ _ _ (hx₀ v)
    obtain ⟨τ, hτ, hτO, c, hc, C, hC, hbl⟩ :=
      exists_bilipschitz_ball_of_fderiv_isInvertible (hadm.isOpen_overlap (ch' v) (T.chartIndex v)) hmem (hadm.contDiffOn_transition _ _) hinv
    have hpl : ∀ n, 0 < parentScale T.parent lam v n := fun n => by
      unfold parentScale
      cases h : T.parent v with
      | none => exact one_pos
      | some u => exact (H.isBlowUpSequenceAt u).scale_pos n
    have hle1 : ∀ᶠ n in (l : Filter ι), parentScale T.parent lam v n ≤ 1 := by
      unfold parentScale
      cases h : T.parent v with
      | none => exact Filter.Eventually.of_forall fun n => le_rfl
      | some u => exact (H.isBlowUpSequenceAt u).tendsto_scale_zero.eventually (ge_mem_nhds one_pos)
    have hpos : ∀ᶠ n in (l : Filter ι), 0 < lam v n ∧ 0 < parentScale T.parent lam v n :=
      Filter.Eventually.of_forall fun n => ⟨(H.isBlowUpSequenceAt v).scale_pos n, hpl n⟩
    have hin : ∀ᶠ n in (l : Filter ι), zv v n ∈ 𝒜.overlap (T.chartIndex v) (ch' v) :=
      (H.isBlowUpSequenceAt v).tendsto_center.eventually ((hadm.isOpen_overlap _ _).mem_nhds (hx₀ v))
    have NC := ((Fact.out : NeckEstimates) ι (l : Filter ι) _ (zv v) (lam v) (parentScale T.parent lam v)
      hpos (H.neckPointwiseDecay_fieldStrength v)).2.2
    refine NC (fun n x => ‖fieldStrength (frameSeq 𝒟 z (ch' v) n) (potentialSeq z (ch' v) n) x‖) (T.changeChartsCentre ch' zv v) (lam v)
      (parentScale T.parent lam v) (𝒜.transition (ch' v) (T.chartIndex v)) (𝒜.chart (ch' v) (T.basePoint v)) τ c C hτ hc
      (by linarith) hbl hScl.tendsto_center ?_
    filter_upwards [hpos, hle1, hin, hev2] with n h1 h2 h3 h4
    refine ⟨h1.1, h1.2, le_mul_of_one_le_left h1.1.le hC, le_mul_of_one_le_left h1.2.le hC,
      h2.trans hC, ?_, fun x hx => ?_⟩
    · show ‖𝒜.transition (ch' v) (T.chartIndex v) (𝒜.transition (T.chartIndex v) (ch' v) (zv v n)) - zv v n‖ ≤ C * lam v n
      rw [hadm.transition_transition _ _ _ _ h3, hadm.transition_self _ _ (hadm.overlap_subset _ _ h3), sub_self, norm_zero]
      exact mul_nonneg (by linarith) h1.1.le
    · exact (h4.2.2 x (hτO hx)).trans_le (le_mul_of_one_le_left (norm_nonneg _) hC)
  · intro u ψb hu hb (v : Fin T.numVertices)
    obtain ⟨-, -, -, -, -, hvc⟩ := hchartInv v
    have h2 := (hvc (gv v) (T.childAttachPoints v) (T.bubble v).potential (H.tendstoRescaledPotentialAwayFrom v)).2 (fun n => u n (T.chartIndex v))
      (fun n => u n (ch' v)) (ψb v) (hu.mono fun n h x hx => h _ _ x hx) (hb v)
    show TendstoSmoothLocally _ ((T.changeCharts ch').childAttachPoints v)ᶜ _ _
    rw [hkids v, hsp v, hrg v]
    exact h2

instance instFactBubbleTreeRootRecharting
    [Fact RescaledConvergenceChartInvariant] [Fact BubbleTreeCombinatorics] [Fact NeckEstimates] [Fact AtlasPropertiesHold] : Fact ChangeChartsPreservesTreeScales :=
  ⟨changeChartsPreservesTreeScales_holds⟩

end MonopoleEquations
