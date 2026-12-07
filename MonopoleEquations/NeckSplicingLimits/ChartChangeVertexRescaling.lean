import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology Manifold Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartChangeRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ι : Type} {l : Ultrafilter ι}
  {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {zv : Fin T.numVertices → ι → RealFourSpace} {lam : Fin T.numVertices → ι → ℝ} {gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem tendstoSmoothLocally_mono [Fact TendstoSmoothLocallyProperties] {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {l : Filter ι}
    {U U' : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g) (hU : U' ⊆ U) (ho : IsOpen U') :
    TendstoSmoothLocally l U' f g := (((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).1 l h).2.2.2.2 U' hU ho

theorem eventually_norm_sub_lt_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {l : Filter ι}
    {U K : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g) (hK : K ⊆ U) (hc : IsCompact K) :
    ∀ η > 0, ∀ᶠ n in l, ∀ y ∈ K, ‖f n y - g y‖ < η := by
  intro η hη
  have hU := ((((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).1 l h).2.2.2.1 K hK hc).1
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU η hη] with n hn y hy
  rw [← dist_eq_norm, dist_comm]
  exact hn y hy

theorem chartBasePoint_mem_overlap [Fact AtlasPropertiesHold] (hC : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (hch : T.IsChartAssignment ch') (w : Fin T.numVertices) :
    T.chartBasePoint w ∈ 𝒜.overlap (T.chartIndex w) (ch' w) := by
  have hs : T.basePoint w ∈ (𝒜.chart (T.chartIndex w)).source := (hC.basePoint_mem_source w).1
  refine ⟨(𝒜.chart (T.chartIndex w)).map_source hs, ?_⟩
  show (𝒜.chart (T.chartIndex w)).symm (𝒜.chart (T.chartIndex w) (T.basePoint w)) ∈ (𝒜.chart (ch' w)).source
  rw [(𝒜.chart (T.chartIndex w)).left_inv hs]
  exact (hch w).1

theorem changeCharts_vertex_rescaling [Fact RescaledConvergenceChartInvariant] [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics]
    (hSet : StandingHypotheses 𝒟) (hC : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (hch : T.IsChartAssignment ch') (w : Fin T.numVertices) :
    (fderiv ℝ (𝒜.transition (ch' w) (T.chartIndex w)) (𝒜.transition (T.chartIndex w) (ch' w) (T.chartBasePoint w))).IsInvertible ∧
    Tendsto (T.changeChartsCentre ch' zv w) l (𝓝 (𝒜.transition (T.chartIndex w) (ch' w) (T.chartBasePoint w))) ∧
    (∀ᶠ n in (l : Filter ι), EqOn (coordinatePotentialSeq 𝒟 z (ch' w) n)
      (gaugeTransform Frame.flat (fun x => star (SpinGaugeMonoid.gaugePart (B.liftedTransition (T.chartIndex w) (ch' w)) (𝒜.transition (ch' w) (T.chartIndex w) x)))
        (pullbackPotential (coordinatePotentialSeq 𝒟 z (T.chartIndex w) n) (𝒜.transition (ch' w) (T.chartIndex w)) (fderiv ℝ (𝒜.transition (ch' w) (T.chartIndex w)))))
      (𝒜.overlap (ch' w) (T.chartIndex w))) ∧
    (∀ Q, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι), ∀ y ∈ Q, ∃ y', ‖y' - y‖ ≤ η ∧
      affineRescale (zv w n) (lam w n) (T.rescalingLinearSeq 𝒟 z zv w n) y' = 𝒜.transition (ch' w) (T.chartIndex w)
        (affineRescale (T.changeChartsCentre ch' zv w n) (lam w n) ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) w n) y) ∧
      T.changeChartsGauge 𝒟 z ch' zv lam gv w n y = gv w n y' * SpinGaugeMonoid.gaugePart (B.liftedTransition (T.chartIndex w) (ch' w)) (𝒜.transition (ch' w) (T.chartIndex w)
        (affineRescale (T.changeChartsCentre ch' zv w n) (lam w n) ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) w n) y))) := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hC
  set a := T.chartIndex w with ha
  set b := ch' w with hb
  have hx₀ := chartBasePoint_mem_overlap hC ch' hch w
  have hMa := (𝒟.metric T.configuration.time).frame_isSmoothOn a
  have hframe := (𝒟.metric T.configuration.time).frame_isSmoothOn b
  have hV := (Fact.out : RescaledConvergenceChartInvariant) r s V P (fun _ => 0) hSet.isAdmissible ι l (𝒜.overlap a b) (𝒜.overlap b a) (𝒜.transition a b) (𝒜.transition b a)
    (B.liftedTransition a b) (frameSeq 𝒟 z a) (frameSeq 𝒟 z b) ((𝒟.metric T.configuration.time).frame a) ((𝒟.metric T.configuration.time).frame b) (potentialSeq z a) (potentialSeq z b) (zv w) (lam w)
    (T.spinFrame w) (T.chartBasePoint w) hx₀
    ⟨hA.isOpen_overlap a b, hMa.contDiffOn.mono (hA.overlap_subset a b), fun x hx => hMa.isInvertible x (hA.overlap_subset a b hx)⟩
    ⟨hA.isOpen_overlap b a, hframe.contDiffOn.mono (hA.overlap_subset b a), fun x hx => hframe.isInvertible x (hA.overlap_subset b a hx)⟩
    (tendstoSmoothLocally_mono (hT.2.1 a) (hA.overlap_subset a b) (hA.isOpen_overlap a b))
    (tendstoSmoothLocally_mono (hT.2.1 b) (hA.overlap_subset b a) (hA.isOpen_overlap b a))
    (hA.contDiffOn_transition b a) (fun x hx => hA.transition_mem_overlap b a x hx)
    (fun x hx => by rw [hA.transition_transition a b a x hx, hA.transition_self a x (hA.overlap_subset a b hx)])
    (fun x hx => by rw [hA.transition_transition b a b x hx, hA.transition_self b x (hA.overlap_subset b a hx)])
    (by
      filter_upwards [hC.eventually_time_mem_and_isSmoothConfiguration] with n hn
      have I := ((𝒟.metric (z n).time).isTransition a b).isLocalIsometry
      refine ⟨⟨⟨I.source_smoothOn, ⟨hA.isOpen_overlap b a, I.target_smoothOn.contDiffOn.mono (hA.overlap_subset b a),
        fun x hx => I.target_smoothOn.isInvertible x (hA.overlap_subset b a hx)⟩, I.contDiffOn, fun x hx => hA.transition_mem_overlap a b x hx,
        I.norm_frameChange_apply, I.fderiv_comp_frame_eq⟩, ((𝒟.metric (z n).time).isTransition a b).contDiffOn, ((𝒟.metric (z n).time).isTransition a b).mem_unitary⟩,
        (hn.2.isConnection.smooth b).mono (hA.overlap_subset b a), hn.2.isConnection.eq_transitionPotential a b⟩)
    (hC.isBlowUpSequenceAt w)
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hV
  have hpq : (T.changeCharts ch').spinFrame w = ((T.spinFrame w).1 * (B.liftedTransition a b (T.chartBasePoint w)).1,
      (T.spinFrame w).2 * (B.liftedTransition a b (T.chartBasePoint w)).2.1) := by
    have hsib := T.bundle.2.1 a b (T.chartBasePoint w) hx₀
    show ((T.spinFrame w).1 * (T.bundle.1.liftedTransition a b (T.chartBasePoint w)).1, (T.spinFrame w).2 * (T.bundle.1.liftedTransition a b (T.chartBasePoint w)).2.1) = _
    rw [hsib.1, hsib.2]
  rw [← hpq] at h2 h4
  refine ⟨h3, h1.tendsto_center, h4.mono fun n hn => hn.2.1, fun Q hQ η hη => ?_⟩
  filter_upwards [eventually_norm_sub_lt_of_tendstoSmoothLocally h2 (subset_univ Q) hQ η hη, h4] with n hu hn y hy
  exact ⟨_, (hu y hy).le, hn.1 y, rfl⟩

theorem chart_basePoint_mem_overlap (hC : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (hch : T.IsChartAssignment ch') (w : Fin T.numVertices) :
    𝒜.chart (ch' w) (T.basePoint w) ∈ 𝒜.overlap (ch' w) (T.chartIndex w) := by
  have hs : T.basePoint w ∈ (𝒜.chart (ch' w)).source := (hch w).1
  refine ⟨(𝒜.chart (ch' w)).map_source hs, ?_⟩
  show (𝒜.chart (ch' w)).symm (𝒜.chart (ch' w) (T.basePoint w)) ∈ (𝒜.chart (T.chartIndex w)).source
  rw [(𝒜.chart (ch' w)).left_inv hs]
  exact (hC.basePoint_mem_source w).1

omit [FiniteDimensional ℝ V] in
theorem eventually_mem_unitary_on_compact {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {W0 K : Set RealFourSpace} (h : EventuallyUnitaryLocally l g W0)
    (hK : IsCompact K) (hKW : K ⊆ W0) : ∀ᶠ n in l, ∀ y ∈ K, g n y ∈ unitary (GaugeAmbientAlgebra r s) := by
  choose ρ hρ H using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (ρ x (hKW hx)))
    (fun x hx => ball_mem_nhds x (hρ x (hKW hx)))
  have hev : ∀ᶠ n in l, ∀ x ∈ t, IsSmoothUnitaryOn (g n) (ball (x : RealFourSpace) (ρ x (hKW x.2))) :=
    (Filter.eventually_all_finset t).2 fun x _ => H x (hKW x.2)
  filter_upwards [hev] with n hn y hy
  have hy' := ht hy
  simp only [mem_iUnion] at hy'
  obtain ⟨x, hx, hyx⟩ := hy'
  exact (hn x hx).mem_unitary y hyx

omit [FiniteDimensional ℝ V] in
theorem gaugeComponent_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun x : SpinGaugeMonoid r s => x.2.2) h.1, congrArg (fun x : SpinGaugeMonoid r s => x.2.2) h.2⟩

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

omit [FiniteDimensional ℝ V] in
theorem contDiff_star : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra r s => star a) := (starCLM (r := r) (s := s)).contDiff

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] in
theorem isSmoothUnitaryOn_star_gaugePart_transition (hA : 𝒜.IsAdmissible) (Bb : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) :
    IsSmoothUnitaryOn (fun x => star (SpinGaugeMonoid.gaugePart (Bb.liftedTransition a b) (𝒜.transition b a x))) (𝒜.overlap b a) := by
  refine ⟨?_, fun x hx => Unitary.star_mem (gaugeComponent_mem_unitary (Bb.liftedTransition_mem_unitary a b _ (hA.transition_mem_overlap b a x hx)))⟩
  have h1 : ContDiffOn ℝ ∞ (fun x => Bb.liftedTransition a b (𝒜.transition b a x)) (𝒜.overlap b a) :=
    (Bb.contDiffOn_liftedTransition a b).comp (hA.contDiffOn_transition b a) (fun x hx => hA.transition_mem_overlap b a x hx)
  have h2 : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => k.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_star.comp_contDiffOn (h2.comp_contDiffOn h1)

theorem eventually_affineRescale_mem_ball {ι : Type} {l : Filter ι} {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {z₀ : RealFourSpace}
    {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hz : Tendsto z l (𝓝 z₀)) (hl : Tendsto lam l (𝓝 0)) (hL : Tendsto L l (𝓝 L₀))
    {Q : Set RealFourSpace} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ y ∈ Q, affineRescale (z n) (lam n) (L n) y ∈ ball z₀ ε := by
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  set C := (‖L₀‖ + 1) * (|R| + 1) with hC
  have hCp : 0 < C := by positivity
  have h1 : ∀ᶠ n in l, ‖z n - z₀‖ < ε / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (gt_mem_nhds (half_pos hε))
    exact this
  have h2 : ∀ᶠ n in l, |lam n| < ε / 2 / C := by
    have := (hl.norm).eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < ε / 2 / C by simp; positivity))
    filter_upwards [this] with n hn
    simpa using hn
  have h3 : ∀ᶠ n in l, ‖L n‖ < ‖L₀‖ + 1 := (hL.norm).eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, h3] with n hz' hl' hL' y hy
  rw [mem_ball, dist_eq_norm]
  have hy' : ‖y‖ ≤ |R| + 1 := (hR y hy).trans (by linarith [le_abs_self R])
  have hb : ‖lam n • L n y‖ ≤ |lam n| * C := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖L n y‖ ≤ ‖L n‖ * ‖y‖ := (L n).le_opNorm y
      _ ≤ (‖L₀‖ + 1) * (|R| + 1) := mul_le_mul hL'.le hy' (norm_nonneg _) (by positivity)
  have hb2 : |lam n| * C < ε / 2 := by
    rw [lt_div_iff₀ hCp] at hl'
    exact hl'
  calc ‖affineRescale (z n) (lam n) (L n) y - z₀‖ = ‖(z n - z₀) + lam n • L n y‖ := by
        rw [affineRescale]; congr 1; abel
    _ ≤ ‖z n - z₀‖ + ‖lam n • L n y‖ := norm_add_le _ _
    _ < ε := by linarith

theorem exists_ball_compact_avoiding_finite {K : Set RealFourSpace} (hK : K.Finite) (att : RealFourSpace) {W : Set RealFourSpace} (hW : IsOpen W) (hat : att ∈ W) :
    ∃ δ₁ > 0, ball att δ₁ ⊆ W ∧ ∀ Q ⊆ ball att δ₁ \ {att}, IsCompact Q → ∃ ε > 0, ∃ Q' : Set RealFourSpace,
      IsCompact Q' ∧ Q' ⊆ W ∧ Q' ⊆ Kᶜ ∧ ∀ y ∈ Q, ∀ y', ‖y' - y‖ ≤ ε → y' ∈ Q' := by
  have hc : IsClosed (K \ {att}) := (hK.sdiff (s := K) (t := {att})).isClosed
  have ho : IsOpen ((K \ {att})ᶜ ∩ W) := hc.isOpen_compl.inter hW
  have hm : att ∈ (K \ {att})ᶜ ∩ W := ⟨fun h => h.2 rfl, hat⟩
  obtain ⟨δ₁, hδ, hball⟩ := Metric.isOpen_iff.1 ho att hm
  refine ⟨δ₁, hδ, fun x hx => (hball hx).2, fun Q hQ hQc => ?_⟩
  have hO : IsOpen (ball att δ₁ \ {att}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨ε, hε, hth⟩ := hQc.exists_thickening_subset_open hO hQ
  refine ⟨ε / 2, half_pos hε, cthickening (ε / 2) Q, hQc.cthickening, ?_, ?_, ?_⟩
  · intro x hx
    have := hth ((cthickening_subset_thickening' hε (half_lt_self hε) Q) hx)
    exact (hball this.1).2
  · intro x hx hxK
    have := hth ((cthickening_subset_thickening' hε (half_lt_self hε) Q) hx)
    exact (hball this.1).1 ⟨hxK, this.2⟩
  · intro y hy y' hy'
    exact mem_cthickening_of_dist_le y' y (ε / 2) Q hy (by rw [dist_eq_norm]; exact hy')

end ChartChangeRescaling
end MonopoleEquations
