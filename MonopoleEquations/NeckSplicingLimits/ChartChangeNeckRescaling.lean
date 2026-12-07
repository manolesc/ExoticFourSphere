import MonopoleEquations.NeckSplicingLimits.ChartChangeVertexRescaling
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

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] in
theorem affineRescale_zero_one_id (y : RealFourSpace) : affineRescale 0 1 (ContinuousLinearMap.id ℝ RealFourSpace) y = y := by simp [affineRescale]

theorem hasNeckAlmostFlatGauge_changeCharts_of_parent_eq_none [Fact RescaledConvergenceChartInvariant] [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact NeckGaugeCoordinateChange]
    (hSet : StandingHypotheses 𝒟) (hC : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (hch : T.IsChartAssignment ch') (hN : BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv)
    (hR : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z (T.changeCharts ch') S g m (T.changeChartsCentre ch' zv) lam
      (T.changeChartsGauge 𝒟 z ch' zv lam gv))
    (v : Fin T.numVertices) (hv : T.parent v = none) :
    HasNeckAlmostFlatGauge (l : Filter ι) (coordinatePotentialSeq 𝒟 z (ch' v)) (T.changeChartsCentre ch' zv v) (lam v)
      ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) v) (T.changeChartsGauge 𝒟 z ch' zv lam gv v) (T.bubble v).clutchingMap
      (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (fun n => g n (ch' v))
      (star (SpinGaugeMonoid.gaugePart (T.bundle.1.liftedTransition (T.chartIndex v) (ch' v)) (T.chartBasePoint v)) * T.gaugeIdentification v) := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hEv := ((Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hC v).2.2.2.1 hv
  have hE' := ((Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) hR v).2.2.2.1 hv
  obtain ⟨i1, i2, i3, i4⟩ := changeCharts_vertex_rescaling hSet hC ch' hch v
  set a := T.chartIndex v with ha
  set b := ch' v with hb
  have hatt : (T.changeCharts ch').attachingPoint v = 𝒜.chart b (T.basePoint v) := by simp [BubbleTree.changeCharts, hv, hb]
  have hbv := chart_basePoint_mem_overlap hC ch' hch v
  have hx₀ := chartBasePoint_mem_overlap hC ch' hch v
  have hχatt : 𝒜.transition b a ((T.changeCharts ch').attachingPoint v) = T.chartBasePoint v := by
    rw [hatt]
    show 𝒜.chart a ((𝒜.chart b).symm (𝒜.chart b (T.basePoint v))) = 𝒜.chart a (T.basePoint v)
    rw [(𝒜.chart b).left_inv (hch v).1]
  have hKf : (𝒜.chart b '' (↑S : Set X)).Finite := (S.finite_toSet).image _
  obtain ⟨δ₁, hδ₁, -, hpun⟩ := exists_ball_compact_avoiding_finite hKf (𝒜.chart b (T.basePoint v)) (hA.isOpen_overlap b a) hbv
  have hNT := (Fact.out : NeckGaugeCoordinateChange) r s ι l (coordinatePotentialSeq 𝒟 z a) (coordinatePotentialSeq 𝒟 z b) (zv v) (fun _ => 0)
    (T.changeChartsCentre ch' zv v) (fun _ => 0) (lam v) (fun _ => 1) (T.rescalingLinearSeq 𝒟 z zv v) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
    ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) v) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
    ((T.changeCharts ch').limitRescalingLinear 𝒟 v) (ContinuousLinearMap.id ℝ RealFourSpace) (gv v) (fun n => g n a)
    (T.changeChartsGauge 𝒟 z ch' zv lam gv v) (fun n => g n b) (T.bubble v).clutchingMap
    (fun x => star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) (𝒜.transition b a x))) (fun y => SpinGaugeMonoid.gaugePart (T.bundle.1.liftedTransition a b) (𝒜.transition b a y)) (T.gaugeIdentification v)
    (𝒜.transition b a) (𝒜.overlap b a) (𝒜.chartTarget a) (𝒜.chartTarget b) (𝒜.chartTarget b)
    (𝒜.transition a b (T.chartBasePoint v)) ((T.changeCharts ch').attachingPoint v)
    (hN.neckData_of_parent_eq_none v hv) (hN.gaugeIdentification_mem_unitary v) hE' (hA.isOpen_overlap _ _) (hA.transition_mem_overlap _ _ _ hx₀) (hA.isOpen_chartTarget _)
    (fun x hx => hA.overlap_subset _ _ (hA.transition_mem_overlap _ _ x hx)) (hA.contDiffOn_transition _ _) i1 (isSmoothUnitaryOn_star_gaugePart_transition hA B _ _) i2
    ?ev ((hC.bubble_isSmoothAntiSelfDual v).isClutchingMap.1.continuousOn) ?ct ?Q ?D
  · simp only [hχatt] at hNT
    exact hNT
  case ev =>
    have hz := (hC.isBlowUpSequenceAt v).tendsto_center
    filter_upwards [hz.eventually ((hA.isOpen_overlap _ _).mem_nhds hx₀), hEv.eventually_contDiffOn, i3] with n h1 h2 h3
    refine ⟨?_, h2, h3⟩
    show 𝒜.transition b a (𝒜.transition a b (zv v n)) = zv v n
    rw [hA.transition_transition _ _ _ _ h1, hA.transition_self _ _ (hA.overlap_subset _ _ h1)]
  case ct =>
    rw [hatt]
    have hc1 : ContinuousAt (𝒜.transition b a) (𝒜.chart b (T.basePoint v)) :=
      (hA.contDiffOn_transition b a).continuousOn.continuousAt ((hA.isOpen_overlap b a).mem_nhds hbv)
    have hc2 : ContinuousAt (T.bundle.1.liftedTransition a b) (𝒜.transition b a (𝒜.chart b (T.basePoint v))) :=
      (T.bundle.1.contDiffOn_liftedTransition a b).continuousOn.continuousAt ((hA.isOpen_overlap a b).mem_nhds (hA.transition_mem_overlap b a _ hbv))
    exact ((continuous_snd.comp continuous_snd).continuousAt).comp (hc2.comp hc1)
  case Q =>
    intro Q hQ η hη
    filter_upwards [i4 Q hQ η hη] with n hn y hy
    obtain ⟨y', h1, h2, h3⟩ := hn y hy
    refine ⟨y', h1, h2, ?_⟩
    rw [h3]
    simp only [star_star]
  case D =>
    refine ⟨δ₁, hδ₁, fun Q hQ hQc η hη => ?_⟩
    rw [hatt] at hQ
    obtain ⟨ε, hε, Q', -, hQ'W, hQ'K, hQQ'⟩ := hpun Q hQ hQc
    have hQW : Q ⊆ 𝒜.overlap b a := fun y hy => hQ'W (hQQ' y hy y (by simp [hε.le]))
    have hQK : ∀ y ∈ Q, y ∉ 𝒜.chart b '' (↑S : Set X) := fun y hy => hQ'K (hQQ' y hy y (by simp [hε.le]))
    have hsrc : ∀ y ∈ Q, (𝒜.chart b).symm y ∉ (↑S : Set X) := fun y hy hS' =>
      hQK y hy ⟨_, hS', (𝒜.chart b).right_inv (hQW hy).1⟩
    have hQb : Q ⊆ 𝒜.chartTargetOver (↑S)ᶜ b := fun y hy => ⟨(hQW hy).1, hsrc y hy⟩
    have hχQ : 𝒜.transition b a '' Q ⊆ 𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a := by
      rintro _ ⟨y, hy, rfl⟩
      have hm := hA.transition_mem_overlap b a y (hQW hy)
      refine ⟨hm, hA.overlap_subset _ _ hm, ?_⟩
      show (𝒜.chart a).symm (𝒜.chart a ((𝒜.chart b).symm y)) ∈ (↑S : Set X)ᶜ
      rw [(𝒜.chart a).left_inv (hQW hy).2]
      exact hsrc y hy
    have hχc : IsCompact (𝒜.transition b a '' Q) :=
      hQc.image_of_continuousOn ((hA.contDiffOn_transition b a).continuousOn.mono hQW)
    have hua := eventually_mem_unitary_on_compact (hC.tendstoModGaugeOffFinite.eventuallyUnitary a) hχc (fun x hx => (hχQ hx).2)
    have hub := eventually_mem_unitary_on_compact (hC.tendstoModGaugeOffFinite.eventuallyUnitary b) hQc hQb
    have hcv := eventually_norm_sub_lt_of_tendstoSmoothLocally (hC.tendstoModGaugeOffFinite.tendsto_transition a b) hχQ hχc η hη
    filter_upwards [hua, hub, hcv] with n h1 h2 h3 y hy
    refine ⟨𝒜.transition b a y, by simp only [affineRescale_zero_one_id], h1 _ (mem_image_of_mem _ hy), h2 y hy, ?_⟩
    have := h3 _ (mem_image_of_mem _ hy)
    rw [hA.transition_transition b a b y (hQW hy), hA.transition_self b y (hA.overlap_subset _ _ (hQW hy))] at this
    simp only [affineRescale_zero_one_id, star_star]
    exact this.le

end ChartChangeRescaling
end MonopoleEquations
