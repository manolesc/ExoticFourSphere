import MonopoleEquations.BubbleTreeModels.QuaternionSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_liftedTransition_bound_and_dist_le (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} {k : ℕ} (C : ChartCutoffs 𝒜) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (a : Fin 𝒜.numCharts) (w0 : Fin n) :
    ∃ U ∈ 𝓝[D] x₀, ∃ Mq Lq : ℝ, 0 ≤ Lq ∧ ∀ x ∈ U, ∀ x' ∈ U,
      (pt x w0 ∈ (𝒜.chart a).source ∧ C.innerCutoff a (𝒜.chart a (pt x w0)) ≠ 0) →
      (pt x' w0 ∈ (𝒜.chart a).source ∧ C.innerCutoff a (𝒜.chart a (pt x' w0)) ≠ 0) →
      ‖B₀.1.liftedTransition (ch w0) a (𝒜.chart (ch w0) (pt x w0))‖ ≤ Mq ∧
      ‖B₀.1.liftedTransition (ch w0) a (𝒜.chart (ch w0) (pt x w0)) - B₀.1.liftedTransition (ch w0) a (𝒜.chart (ch w0) (pt x' w0))‖ ≤
        Lq * dist x x' := by
  obtain ⟨r0, hr0, hch, hpt⟩ := exists_root_same_chart_same_point p hadm hx₀ w0
  set c := ch w0
  have hp : ∀ x ∈ D, 𝒜.chart c (pt x w0) = att x r0 := fun x hx => by
    have := ((hadm x hx).basePoint_mem_chart_source r0).2 hr0
    rw [← hpt x hx, ← hch]
    exact this.symm
  have hsrc : ∀ x ∈ D, pt x w0 ∈ (𝒜.chart c).source := fun x hx => ((hadm x hx).basePoint_mem_chart_source w0).1
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  have hatt := norm_attach_sub_le_mul_dist hCf r0
  by_cases hA : pt x₀ w0 ∈ (𝒜.chart a).source
  · have hov : IsOpen (𝒜.overlap c a) := (𝒜.chart c).isOpen_inter_preimage_symm (𝒜.chart a).open_source
    have hp0 : 𝒜.chart c (pt x₀ w0) ∈ 𝒜.overlap c a :=
      ⟨(𝒜.chart c).map_source (hsrc x₀ hx₀), by
        simp only [mem_preimage]; rw [(𝒜.chart c).left_inv (hsrc x₀ hx₀)]; exact hA⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hov _ hp0
    have hcb : closedBall (𝒜.chart c (pt x₀ w0)) (ε / 2) ⊆ 𝒜.overlap c a :=
      (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨Ck, hCk0, hCkb, hCkl⟩ := exists_norm_le_and_norm_sub_le_of_contDiffOn_isCompact hov ((B₀.1.contDiffOn_liftedTransition c a).of_le (by simp))
      (isCompact_closedBall _ (ε / 2)) hcb
    have hδ : 0 < ε / 2 / (Cf + 1) := by positivity
    have mem : ∀ x ∈ D ∩ ball x₀ (ε / 2 / (Cf + 1)), 𝒜.chart c (pt x w0) ∈ closedBall (𝒜.chart c (pt x₀ w0)) (ε / 2) := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm, hp x hx.1, hp x₀ hx₀]
      refine (hatt x hx.1 x₀ hx₀).trans ?_
      have h2 : dist x x₀ < ε / 2 / (Cf + 1) := hx.2
      have h3 : (Cf : ℝ) * dist x x₀ ≤ Cf * (ε / 2 / (Cf + 1)) := mul_le_mul_of_nonneg_left h2.le Cf.2
      have h4 : (Cf : ℝ) * (ε / 2 / (Cf + 1)) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    refine ⟨D ∩ ball x₀ (ε / 2 / (Cf + 1)), inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)), Ck, Ck * Cf, by positivity,
      fun x hx x' hx' _ _ => ⟨hCkb _ (mem x hx), ?_⟩⟩
    refine (hCkl _ (mem x hx) _ (mem x' hx')).trans ?_
    rw [hp x hx.1, hp x' hx'.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hatt x hx.1 x' hx'.1) hCk0
  · set Q' := (𝒜.chart a).symm '' tsupport (C.innerCutoff a)
    have hQc : IsCompact Q' := by
      have h1 : IsCompact (tsupport (C.innerCutoff a)) :=
        (C.hasCompactSupport_outerCutoff a).1.of_isClosed_subset (isClosed_tsupport _) (tsupport_innerCutoff_subset_tsupport_outerCutoff C a)
      exact h1.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono (tsupport_innerCutoff_subset_chartTarget C a))
    have hQsrc : Q' ⊆ (𝒜.chart a).source := by
      rintro _ ⟨y, hy, rfl⟩; exact (𝒜.chart a).map_target (tsupport_innerCutoff_subset_chartTarget C a hy)
    have hlip : LipschitzOnWith Cf (fun x => att x r0) D :=
      LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => by rw [dist_eq_norm]; exact hatt x hx x' hx'
    have hcont : ContinuousWithinAt (fun x => pt x w0) D x₀ := by
      have h1 : ContinuousWithinAt (fun x => (𝒜.chart c).symm (att x r0)) D x₀ :=
        ((𝒜.chart c).continuousAt_symm (by rw [← hp x₀ hx₀]; exact (𝒜.chart c).map_source (hsrc x₀ hx₀))).comp_continuousWithinAt
          (hlip.continuousOn x₀ hx₀)
      refine h1.congr (fun x hx => ?_) ?_
      · rw [← hp x hx, (𝒜.chart c).left_inv (hsrc x hx)]
      · rw [← hp x₀ hx₀, (𝒜.chart c).left_inv (hsrc x₀ hx₀)]
    have hU : (fun x => pt x w0) ⁻¹' Q'ᶜ ∈ 𝓝[D] x₀ :=
      hcont.preimage_mem_nhdsWithin (hQc.isClosed.isOpen_compl.mem_nhds fun h => hA (hQsrc h))
    refine ⟨_, hU, 0, 0, le_rfl, fun x hx x' _ hg _ => absurd ?_ hx⟩
    exact ⟨𝒜.chart a (pt x w0), subset_tsupport _ hg.2, (𝒜.chart a).left_inv hg.1⟩

end MonopoleEquations.MomentDistControlledDependence
