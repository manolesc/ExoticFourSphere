import MonopoleEquations.BubbleTreeModels.RootPotentialDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem segmentParallelTransport_mem_unitary (hPC : SegmentParallelTransportProperties) {A : GaugePotential r s} {y w : RealFourSpace} (hA : ContinuousOn A (segment ℝ y w)) :
    segmentParallelTransport A y w ∈ unitary (GaugeAmbientAlgebra r s) :=
  ((hPC r s).1 A A y w y w 0 hA hA fun σ _ => by simp).2

theorem star_segmentParallelTransport_mul_mem_unitary (hPC : SegmentParallelTransportProperties) {A : GaugePotential r s} {y w : RealFourSpace} (hA : ContinuousOn A (segment ℝ y w)) (g : GaugeGroup r s) :
    star (segmentParallelTransport A y w * g.1) ∈ unitary (GaugeAmbientAlgebra r s) :=
  Unitary.star_mem (mul_mem (segmentParallelTransport_mem_unitary hPC hA) g.2)

theorem tsupport_innerCutoff_subset_tsupport_outerCutoff (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : tsupport (C.innerCutoff a) ⊆ tsupport (C.outerCutoff a) := by
  intro y hy
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y hy
  exact subset_tsupport _ (by simp [h1])

theorem continuousOn_segmentParallelTransport (hPA : SegmentTransportProperties) {O : Set RealFourSpace} (hO : IsOpen O) (hc : Convex ℝ O) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A O) {y : RealFourSpace} (hy : y ∈ O) : ContinuousOn (fun w => segmentParallelTransport A y w) O := by
  have h := (hPA r s O A hO hc hA).2.1.continuousOn
  have h2 : ContinuousOn (fun w : RealFourSpace => (y, w)) O := continuousOn_const.prodMk continuousOn_id
  have := h.comp h2 fun w hw => ⟨hy, hw⟩
  exact this

theorem continuousOn_inner_groupAction_star_mul {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    {O : Set RealFourSpace} {q : RealFourSpace → GaugeAmbientAlgebra r s} (hq : ContinuousOn q O) (g : GaugeGroup r s) {u : RealFourSpace → V} (hu : ContinuousOn u O)
    (v : V) : ContinuousOn (fun w => ⟪v, P.groupAction (star (q w * g.1)) (u w)⟫) O :=
  continuousOn_const.inner ((hP.contDiff_groupAction.continuous.comp_continuousOn
    ((hq.mul continuousOn_const).star)).clm_apply hu)

theorem exists_nhds_abs_evalSampleFunctional_chartPairing_sub_le (hS : StandingHypotheses 𝒟) (hPC : SegmentParallelTransportProperties) (hPA : SegmentTransportProperties) (hH : ExistsInvariantMeasuresAndCutoffs) (p : ThickeningChoice 𝒜 r s V)
    {ε₀ : ℝ} {k : ℕ} (C : ChartCutoffs 𝒜) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin n)) (j : Fin k) (a : Fin 𝒜.numCharts) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ : σ.ParameterSpace r s,
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j (.chartPairing a φ v) -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalSampleFunctional 𝒟.metric C σ as θ j (.chartPairing a φ v)| ≤ L * dist x x' := by
  haveI := (hH.1 r s).2.1
  set K0 := tsupport (C.outerCutoff a)
  by_cases hne : K0.Nonempty
  swap
  · refine ⟨D, self_mem_nhdsWithin, 0, fun x _ x' _ θ _ _ => ?_⟩
    have h0 : ∀ w, C.outerCutoff a w = 0 := fun w => outerCutoff_eq_zero_of_not_mem_tsupport C fun hw => hne ⟨w, hw⟩
    simp [BubbleTree.evalSampleFunctional, BubbleTree.localModel, ChartPotentialData.sectionPairing, h0]
  obtain ⟨w₀, hw₀⟩ := hne
  have hK0 : IsCompact K0 := (C.hasCompactSupport_outerCutoff a).1
  have hK0U : K0 ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2
  have hO : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hcv : Convex ℝ (𝒜.chartTarget a) := hS.hasConvexCharts a
  set H := segmentsBetween K0
  have hHc : IsCompact H := isCompact_segmentsBetween hK0
  have hHU : H ⊆ 𝒜.chartTarget a := segmentsBetween_subset hK0U hcv
  obtain ⟨ε, hε, MA, Mu, hA, hu⟩ := exists_isBoundedDistControlledOn_rootPotential_and_field hS p hF hadm hx₀ a j hHc hHU
  obtain ⟨Ru, hRu0, hRu⟩ := exists_norm_le_of_mem_unitary (r := r) (s := s)
  obtain ⟨Ca, hCa0, hCab, hCal⟩ := exists_groupAction_norm_le_and_sub_le_on_closedBall P hS.isAdmissible Ru
  obtain ⟨RK, hRK⟩ := hK0.isBounded.exists_norm_le
  set U := D ∩ ball x₀ ε
  have hUm : U ∈ 𝓝[D] x₀ := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε))
  have hx₀U : x₀ ∈ U := ⟨hx₀, mem_ball_self hε⟩
  have hMA : 0 ≤ MA := hA.nonneg hx₀U (mem_segmentsBetween_self hw₀)
  have hMu : 0 ≤ Mu := hu.nonneg hx₀U (mem_segmentsBetween_self hw₀)
  have hRK0 : 0 ≤ RK := (norm_nonneg _).trans (hRK w₀ hw₀)
  set Lp := ‖v‖ * (Ca * (16 * RK * MA * Ru) * Mu + Ca * Mu)
  have hLp : 0 ≤ Lp := by positivity
  refine ⟨U, hUm, (∫ z, |φ z|) * |1| * Lp, fun x hx x' hx' θ hw hw' => ?_⟩
  have hUa : ∃ w, w ∈ 𝒜.chartTarget a := ⟨w₀, hK0U hw₀⟩
  have hy : (θ.1 a).1 ∈ K0 := tsupport_innerCutoff_subset_tsupport_outerCutoff C a (subset_tsupport _ (rootCutoff_ne_zero_of_weightDensity_ne_zero hw a hUa))
  set y := (θ.1 a).1
  set gg := (θ.1 a).2
  have sm : ∀ x ∈ U, ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) (𝒜.chartTarget a) := fun x hx =>
    contDiffOn_coordinatePotential ((𝒟.metric (z x).time).frame_isSmoothOn a) ((hadm x hx.1).isSolution.isSmoothConfiguration.isConnection.smooth a)
  have smu : ∀ x ∈ U, ContinuousOn ((χ0 x j).1 a) (𝒜.chartTarget a) := fun x hx =>
    (((hadm x hx.1).component_mem j).1.1.1.1 a).continuousOn
  have hc : ∀ x ∈ U, Continuous fun w => C.outerCutoff a w • ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a)
      ((z x).configuration.potential a)) y w * gg.1)) ((χ0 x j).1 a w)⟫ := fun x hx =>
    continuous_smul_of_tsupport_subset hO (C.contDiff_innerCutoff_outerCutoff a).2.continuous hK0U
      (continuousOn_inner_groupAction_star_mul P hS.isAdmissible (continuousOn_segmentParallelTransport hPA hO hcv (sm x hx) (hK0U hy)) gg (smu x hx) v)
  have key := sectionPairing_sub_le P ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none)
    ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none) y gg id id 1
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).localSections j)
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a none).localSections j) hφ v (B := Lp * dist x x')
    (hc x hx) (hc x' hx') ?_
  · refine key.trans (le_of_eq ?_)
    ring
  intro w _
  show |C.outerCutoff a w * ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) y w * gg.1))
      ((χ0 x j).1 a w)⟫ - C.outerCutoff a w * ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x').time).frame a) ((z x').configuration.potential a)) y w * gg.1))
      ((χ0 x' j).1 a w)⟫| ≤ Lp * dist x x'
  have hd := dist_nonneg (x := x) (y := x')
  by_cases hz : w ∈ K0
  swap
  · rw [outerCutoff_eq_zero_of_not_mem_tsupport C hz]; simp; positivity
  rw [← mul_sub, abs_mul]
  have hrt : |C.outerCutoff a w| ≤ 1 := abs_le.2 ⟨by linarith [(C.cutoffs_nonneg_le_one a w).2.2.1], (C.cutoffs_nonneg_le_one a w).2.2.2⟩
  have hseg : segment ℝ y w ⊆ H := segment_subset_segmentsBetween hy hz
  have cs : ∀ x ∈ U, ContinuousOn (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) (segment ℝ y w) := fun x hx =>
    (sm x hx).continuousOn.mono (hseg.trans hHU)
  have hp := norm_parallelTransport_sub_le hPC (A := coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a))
    (A' := coordinatePotential ((𝒟.metric (z x').time).frame a) ((z x').configuration.potential a)) (w := w) (w' := w) (MA := MA) (R := 2 * RK)
    (d := dist x x') (cs x hx) (cs x' hx')
    (fun σ hσ => (hA x hx x hx _ (add_smul_sub_mem_segmentsBetween hy hz hσ) _ (add_smul_sub_mem_segmentsBetween hy hz hσ)).1)
    (fun σ hσ => by simpa using (hA x hx x' hx' _ (add_smul_sub_mem_segmentsBetween hy hz hσ) _ (add_smul_sub_mem_segmentsBetween hy hz hσ)).2)
    (by have := norm_sub_le w y; linarith [hRK w hz, hRK y hy])
  simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero] at hp
  have hG := groupAction_star_mul_sub_le P hCal hCab (g := gg.1)
    (mem_closedBall_zero_iff.1 (mem_closedBall_zero_iff.2 (hRu _ (star_segmentParallelTransport_mul_mem_unitary hPC (cs x hx) gg))))
    (hRu _ (star_segmentParallelTransport_mul_mem_unitary hPC (cs x' hx') gg)) v ((χ0 x j).1 a w) ((χ0 x' j).1 a w)
  have hg1 : ‖gg.1‖ ≤ Ru := hRu _ gg.2
  have hu1 : ‖(χ0 x j).1 a w‖ ≤ Mu := (hu x hx x hx w (mem_segmentsBetween_self hz) w (mem_segmentsBetween_self hz)).1
  have hu2 : ‖(χ0 x j).1 a w - (χ0 x' j).1 a w‖ ≤ Mu * dist x x' := by
    simpa using (hu x hx x' hx' w (mem_segmentsBetween_self hz) w (mem_segmentsBetween_self hz)).2
  have e1 : ‖segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) y w - segmentParallelTransport (coordinatePotential ((𝒟.metric (z x').time).frame a)
      ((z x').configuration.potential a)) y w‖ * ‖gg.1‖ ≤ 16 * RK * MA * dist x x' * Ru := by
    refine mul_le_mul (hp.trans (le_of_eq (by ring))) hg1 (norm_nonneg _) (by positivity)
  have e2 := mul_le_mul (mul_le_mul_of_nonneg_left e1 hCa0) hu1 (norm_nonneg _) (by positivity)
  have e3 := mul_le_mul_of_nonneg_left hu2 hCa0
  have e4 : |⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) y w * gg.1)) ((χ0 x j).1 a w)⟫ -
      ⟪v, P.groupAction (star (segmentParallelTransport (coordinatePotential ((𝒟.metric (z x').time).frame a) ((z x').configuration.potential a)) y w * gg.1)) ((χ0 x' j).1 a w)⟫| ≤
      Lp * dist x x' := by
    refine hG.trans ?_
    have : Ca * (16 * RK * MA * dist x x' * Ru) * Mu + Ca * (Mu * dist x x') =
        (Ca * (16 * RK * MA * Ru) * Mu + Ca * Mu) * dist x x' := by ring
    calc ‖v‖ * (Ca * (‖segmentParallelTransport (coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a)) y w - segmentParallelTransport (coordinatePotential ((𝒟.metric (z x').time).frame a)
            ((z x').configuration.potential a)) y w‖ * ‖gg.1‖) * ‖(χ0 x j).1 a w‖ + Ca * ‖(χ0 x j).1 a w - (χ0 x' j).1 a w‖)
        ≤ ‖v‖ * ((Ca * (16 * RK * MA * Ru) * Mu + Ca * Mu) * dist x x') := by
          rw [← this]; exact mul_le_mul_of_nonneg_left (add_le_add e2 e3) (norm_nonneg _)
      _ = Lp * dist x x' := by ring
  calc |C.outerCutoff a w| * _ ≤ 1 * (Lp * dist x x') := mul_le_mul hrt e4 (abs_nonneg _) zero_le_one
    _ = Lp * dist x x' := one_mul _

end MonopoleEquations.MomentDistControlledDependence
