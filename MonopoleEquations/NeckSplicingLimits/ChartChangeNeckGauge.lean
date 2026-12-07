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

theorem hasNeckAlmostFlatGauge_changeCharts_of_parent_eq_some [Fact RescaledConvergenceChartInvariant] [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact NeckGaugeCoordinateChange]
    (hSet : StandingHypotheses 𝒟) (hC : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv)
    (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (hch : T.IsChartAssignment ch') (hN : BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv)
    (hR : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z (T.changeCharts ch') S g m (T.changeChartsCentre ch' zv) lam
      (T.changeChartsGauge 𝒟 z ch' zv lam gv))
    (v u : Fin T.numVertices) (hvu : T.parent v = some u) :
    HasNeckAlmostFlatGauge (l : Filter ι) (coordinatePotentialSeq 𝒟 z (ch' v)) (T.changeChartsCentre ch' zv v) (lam v)
      ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) v) (T.changeChartsGauge 𝒟 z ch' zv lam gv v) (T.bubble v).clutchingMap
      (T.changeChartsCentre ch' zv u) (lam u) ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) u) (T.changeChartsGauge 𝒟 z ch' zv lam gv u)
      (T.gaugeIdentification v) := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hC
  have hT' := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) hR
  have hEv := ((Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hC v).2.2.1 u hvu
  have hE' := ((Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) hR v).2.2.1 u hvu
  obtain ⟨-, -, hchu⟩ := hC.parent_lt_and_basePoint_eq v u hvu
  have hch'u : ch' v = ch' u := (hch v).2 u hvu
  obtain ⟨i1, i2, i3, i4⟩ := changeCharts_vertex_rescaling hSet hC ch' hch v
  obtain ⟨-, -, -, j4⟩ := changeCharts_vertex_rescaling hSet hC ch' hch u
  have hbu : 𝒜.chart (ch' u) (T.basePoint u) ∈ 𝒜.overlap (ch' v) (T.chartIndex v) := by
    rw [hchu, hch'u]; exact chart_basePoint_mem_overlap hC ch' hch u
  have hShr := hT'.1.shrinkingAffineChart u
  rw [← hchu, ← hch'u] at j4
  have hatt : (T.changeCharts ch').attachingPoint v = T.attachingPoint v := by simp [BubbleTree.changeCharts, hvu]
  obtain ⟨δ₁, hδ₁, -, hpun⟩ := exists_ball_compact_avoiding_finite (hT.2.2.1 u).1 (T.attachingPoint v) isOpen_univ (mem_univ _)
  have hx₀ := chartBasePoint_mem_overlap hC ch' hch v
  have hNT := (Fact.out : NeckGaugeCoordinateChange) r s ι l (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (ch' v)) (zv v) (zv u)
    (T.changeChartsCentre ch' zv v) (T.changeChartsCentre ch' zv u) (lam v) (lam u) (T.rescalingLinearSeq 𝒟 z zv v) (T.rescalingLinearSeq 𝒟 z zv u)
    ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) v) ((T.changeCharts ch').rescalingLinearSeq 𝒟 z (T.changeChartsCentre ch' zv) u)
    ((T.changeCharts ch').limitRescalingLinear 𝒟 v) ((T.changeCharts ch').limitRescalingLinear 𝒟 u) (gv v) (gv u) (T.changeChartsGauge 𝒟 z ch' zv lam gv v)
    (T.changeChartsGauge 𝒟 z ch' zv lam gv u) (T.bubble v).clutchingMap
    (fun x => star (SpinGaugeMonoid.gaugePart (B.liftedTransition (T.chartIndex v) (ch' v)) (𝒜.transition (ch' v) (T.chartIndex v) x))) (fun _ => 1) (T.gaugeIdentification v)
    (𝒜.transition (ch' v) (T.chartIndex v)) (𝒜.overlap (ch' v) (T.chartIndex v)) (𝒜.chartTarget (T.chartIndex v)) (𝒜.chartTarget (ch' v)) univ
    (𝒜.transition (T.chartIndex v) (ch' v) (T.chartBasePoint v)) ((T.changeCharts ch').attachingPoint v)
    (hN.hasNeckAlmostFlatGauge_of_parent v u hvu) (hN.gaugeIdentification_mem_unitary v) hE' (hA.isOpen_overlap _ _) (hA.transition_mem_overlap _ _ _ hx₀) (hA.isOpen_chartTarget _)
    (fun x hx => hA.overlap_subset _ _ (hA.transition_mem_overlap _ _ x hx)) (hA.contDiffOn_transition _ _) i1 (isSmoothUnitaryOn_star_gaugePart_transition hA B _ _) i2
    ?ev ((hC.bubble_isSmoothAntiSelfDual v).isClutchingMap.1.continuousOn) continuousAt_const ?Q ?D
  · simp only [star_one, one_mul] at hNT
    exact hNT
  case ev =>
    have hz := (hC.isBlowUpSequenceAt v).tendsto_center
    filter_upwards [hz.eventually ((hA.isOpen_overlap _ _).mem_nhds hx₀), hEv.eventually_contDiffOn, i3] with n h1 h2 h3
    refine ⟨?_, h2, h3⟩
    show 𝒜.transition (ch' v) (T.chartIndex v) (𝒜.transition (T.chartIndex v) (ch' v) (zv v n)) = zv v n
    rw [hA.transition_transition _ _ _ _ h1, hA.transition_self _ _ (hA.overlap_subset _ _ h1)]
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
    obtain ⟨ε, hε, Q', hQ'c, -, hQ'K, hQQ'⟩ := hpun Q hQ hQc
    have hun := eventually_mem_unitary_on_compact (hC.tendstoRescaledPotentialAwayFrom u).eventuallyUnitaryLocally_gauge hQ'c (fun x hx => hQ'K hx)
    obtain ⟨ε', hε', hb'⟩ := Metric.isOpen_iff.1 (hA.isOpen_overlap (ch' v) (T.chartIndex v)) _ hbu
    have hnear := eventually_affineRescale_mem_ball hShr.tendsto_center hShr.tendsto_scale_zero hShr.tendsto_linearPart hQc hε'
    filter_upwards [hun, j4 Q hQc (min η ε) (lt_min hη hε), hnear] with n hu hj hnr y hy
    obtain ⟨y', hd, heq, hreg⟩ := hj y hy
    have hy'Q : y' ∈ Q' := hQQ' y hy y' (hd.trans (min_le_right _ _))
    have hgu := hu y' hy'Q
    have hK := gaugeComponent_mem_unitary (B.liftedTransition_mem_unitary _ _ _ (hA.transition_mem_overlap _ _ _ (hb' (hnr y hy))))
    refine ⟨y', heq, hgu, by rw [hreg]; exact mul_mem hgu hK, ?_⟩
    rw [hreg]
    simp only [star_star, star_mul]
    simp only [SpinGaugeMonoid.gaugePart] at hK ⊢
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem hgu, sub_self, norm_zero,
      mul_assoc (gv u n y'), Unitary.mul_star_self_of_mem hK, mul_one]
    exact hη.le

end ChartChangeRescaling
end MonopoleEquations
