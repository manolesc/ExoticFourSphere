import MonopoleEquations.BubbleTreeModels.CotangentTensorNormBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal Pointwise
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ}

theorem exists_abs_time_sub_le_mul_dist (hH : F.Hypotheses 𝒟 ε₀) : ∃ L, 0 ≤ L ∧ ∀ x ∈ F.domain, ∀ x' ∈ F.domain,
    |F.time x - F.time x'| ≤ L * dist x x' ∧ ∀ v, ‖F.attachPoint x v - F.attachPoint x' v‖ ≤ L * dist x x' := by
  obtain ⟨Cf, hCf⟩ := hH.distControlled.exists_dist_le_mul_dist_finiteData
  refine ⟨Cf, Cf.2, fun x hx x' hx' => ?_⟩
  have e := hCf.dist_le_mul x hx x' hx'
  simp only [Prod.dist_eq] at e
  refine ⟨?_, fun v => ?_⟩
  · rw [← Real.dist_eq]; exact (le_max_left _ _).trans e
  · rw [← dist_eq_norm]
    refine (dist_le_pi_dist (F.attachPoint x) (F.attachPoint x') v).trans ?_
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans e))))

theorem norm_prod_le_add {α β : Type} [NormedAddCommGroup α] [NormedAddCommGroup β] (a : α) (b : β) :
    ‖(a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg b]) (by linarith [norm_nonneg a])

theorem exists_isBoundedWithJointDistBound_comp_time (hH : F.Hypotheses 𝒟 ε₀) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × RealFourSpace → W} {O Q : Set RealFourSpace} (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f (univ ×ˢ O)) (hQ : IsCompact Q)
    (hQO : Q ⊆ O) : ∃ L, IsBoundedWithJointDistBound (fun x y => f (F.time x, y)) (F.domain ∩ closedBall x₀ 1) Q L := by
  obtain ⟨Lt, hLt0, hLt⟩ := exists_abs_time_sub_le_mul_dist hH
  set Kt := closedBall (F.time x₀) Lt ×ˢ Q
  have hK : IsCompact Kt := (isCompact_closedBall _ _).prod hQ
  have hKO : Kt ⊆ univ ×ˢ O := prod_mono (subset_univ _) hQO
  obtain ⟨L1, hL10, hL1⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact (isOpen_univ.prod hO) hf hK hKO
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact_of_continuousOn hK (hf.continuousOn.mono hKO)
  have mem : ∀ x ∈ F.domain ∩ closedBall x₀ 1, ∀ y ∈ Q, (F.time x, y) ∈ Kt := fun x hx y hy => by
    refine ⟨?_, hy⟩
    rw [mem_closedBall, Real.dist_eq]
    have := (hLt x hx.1 x₀ hx₀).1
    have h1 : dist x x₀ ≤ 1 := hx.2
    nlinarith
  refine ⟨max M (L1 * max Lt 1), by positivity, fun x hx y hy => (hM _ (mem x hx y hy)).trans
    (le_max_left _ _), fun x hx x' hx' y hy y' hy' => ?_⟩
  have e := hL1 _ (mem x hx y hy) _ (mem x' hx' y' hy')
  have e2 : ‖(F.time x, y) - (F.time x', y')‖ ≤ Lt * dist x x' + ‖y - y'‖ := by
    refine (norm_prod_le_add _ _).trans ?_
    rw [Real.norm_eq_abs]
    linarith [(hLt x hx.1 x' hx'.1).1]
  calc ‖f (F.time x, y) - f (F.time x', y')‖ ≤ L1 * (Lt * dist x x' + ‖y - y'‖) :=
        e.trans (mul_le_mul_of_nonneg_left e2 hL10)
    _ ≤ L1 * max Lt 1 * (dist x x' + ‖y - y'‖) := by
        have h1 := mul_le_mul_of_nonneg_right (le_max_left Lt 1) (dist_nonneg (x := x) (y := x'))
        have h2 := mul_le_mul_of_nonneg_right (le_max_right Lt 1) (norm_nonneg (y - y'))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hL10
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem IsBoundedWithJointDistBound.mono {d : ℕ} {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W] {f : StandardInnerSpace d → E → W}
    {S : Set (StandardInnerSpace d)} {Q : Set E} {L L' : ℝ} (h : IsBoundedWithJointDistBound f S Q L) (hL : L ≤ L') : IsBoundedWithJointDistBound f S Q L' :=
  ⟨h.1.trans hL, fun x hx u hu => (h.2.1 x hx u hu).trans hL, fun x hx x' hx' u hu u' hu' =>
    (h.2.2 x hx x' hx' u hu u' hu').trans (mul_le_mul_of_nonneg_right hL (by positivity))⟩

theorem exists_isCompact_convex_superset_subset {U Q : Set RealFourSpace} (hUo : IsOpen U) (hU : Convex ℝ U) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ K : Set RealFourSpace, IsCompact K ∧ Convex ℝ K ∧ Q ⊆ K ∧ K ⊆ U := by
  obtain ⟨δ, hδ, hth⟩ := hQ.exists_thickening_subset_open hUo hQU
  refine ⟨closure (convexHull ℝ Q), ?_, (convex_convexHull ℝ Q).closure,
    (subset_convexHull ℝ Q).trans subset_closure, fun y hy => ?_⟩
  · exact (isBounded_convexHull.2 hQ.isBounded).isCompact_closure
  · obtain ⟨c, hc, hyc⟩ := mem_thickening_iff.1 (closure_subset_thickening hδ _ hy)
    have h1 : Q + ball (0 : RealFourSpace) δ ⊆ U := by
      rintro _ ⟨q, hq, b, hb, rfl⟩
      refine hth (mem_thickening_iff.2 ⟨q, hq, ?_⟩)
      rw [dist_eq_norm, add_sub_cancel_left]
      simpa using hb
    have h2 : convexHull ℝ (Q + ball (0 : RealFourSpace) δ) ⊆ U := (hU.convexHull_subset_iff).2 h1
    rw [convexHull_add, (convex_ball (0 : RealFourSpace) δ).convexHull_eq] at h2
    refine h2 ⟨c, hc, y - c, ?_, add_sub_cancel c y⟩
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hyc

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem exists_isBoundedWithJointDistBound_frame_and_inverse (hH : F.Hypotheses 𝒟 ε₀) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) {Q : Set RealFourSpace} (hQ : IsCompact Q)
    (hQU : Q ⊆ 𝒜.chartTarget a) : ∃ L, IsBoundedWithJointDistBound (fun x y => (𝒟.metric (F.time x)).frame a y) (F.domain ∩ closedBall x₀ 1) Q L ∧
      IsBoundedWithJointDistBound (fun x y => ((𝒟.metric (F.time x)).frame a y).inverse) (F.domain ∩ closedBall x₀ 1) Q L := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric a
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × RealFourSpace => ((𝒟.metric q.1).frame a q.2).inverse) (univ ×ˢ 𝒜.chartTarget a) := by
    intro q hq
    have c1 : ContDiffAt ℝ 1 (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) q :=
      ((h1 q hq).contDiffAt ((isOpen_univ.prod (isOpen_chartTarget a)).mem_nhds hq)).of_le (by simp)
    have c2 := (((𝒟.metric q.1).frame_isSmoothOn a).isInvertible q.2 hq.2).contDiffAt_map_inverse (n := 1)
    exact (c2.comp q c1).contDiffWithinAt
  obtain ⟨L1, hL1⟩ := exists_isBoundedWithJointDistBound_comp_time hH hx₀ (isOpen_chartTarget a) (h1.of_le (by simp)) hQ hQU
  obtain ⟨L2, hL2⟩ := exists_isBoundedWithJointDistBound_comp_time hH hx₀ (isOpen_chartTarget a) h2 hQ hQU
  exact ⟨max L1 L2, hL1.mono (le_max_left _ _), hL2.mono (le_max_right _ _)⟩

theorem exists_isBoundedWithJointDistBound_coordinatePotential (hH : F.Hypotheses 𝒟 ε₀) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) {Q : Set RealFourSpace}
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) (hQU : Q ⊆ 𝒜.chartTarget a) :
    ∃ L, IsBoundedWithJointDistBound (fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a)) (F.domain ∩ closedBall x₀ 1) Q L := by
  obtain ⟨L1, -, hL1⟩ := exists_isBoundedWithJointDistBound_frame_and_inverse hH hx₀ a hQ hQU
  obtain ⟨L2, hL2⟩ := exists_isBoundedWithJointDistBound_of_iteratedFDerivTwo (F := fun x => (F.thickenedPoint x).configuration.potential a) hx₀ (isOpen_chartTarget a) (fun x hx => ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isConnection.smooth a).of_le (by simp))
    (hH.distControlled.base_iteratedFDerivTwoDistBounded a).1 hQ hQc hQU
  refine ⟨32 * L1 * L2, by nlinarith [hL1.1, hL2.1], fun x hx u hu => ?_, fun x hx x' hx' u hu u' hu' => ?_⟩
  · refine (norm_cotangentTensorMap_id_le _ _).trans ?_
    have := mul_le_mul (hL1.2.1 x hx u hu) (hL2.2.1 x hx u hu) (norm_nonneg _) hL1.1
    beta_reduce at this
    simp only [Frame.coframe, id_eq]
    nlinarith [hL1.1, hL2.1]
  · refine (norm_cotangentTensorMap_id_sub_le _ _ _ _).trans ?_
    have e1 := mul_le_mul (hL1.2.2 x hx x' hx' u hu u' hu') (hL2.2.1 x hx u hu) (norm_nonneg _)
      (mul_nonneg hL1.1 (add_nonneg dist_nonneg (norm_nonneg _)))
    have e2 := mul_le_mul (hL1.2.1 x' hx' u' hu') (hL2.2.2 x hx x' hx' u hu u' hu') (norm_nonneg _) hL1.1
    have hd : 0 ≤ dist x x' + ‖u - u'‖ := add_nonneg dist_nonneg (norm_nonneg _)
    beta_reduce at e1 e2
    simp only [Frame.coframe, id_eq]
    nlinarith [mul_nonneg (mul_nonneg hL1.1 hL2.1) hd]

theorem exists_isBoundedWithJointDistBound_vertexPotential (hH : F.Hypotheses 𝒟 ε₀) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) (v : Fin F.numVertices) {Q : Set RealFourSpace}
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) :
    ∃ L, IsBoundedWithJointDistBound (fun x => (F.vertexData x v).potential) (F.domain ∩ closedBall x₀ 1) Q L :=
  exists_isBoundedWithJointDistBound_of_iteratedFDerivTwo hx₀ isOpen_univ (fun x hx => ((hH.tree_isAdmissible x hx).bubble_isInstanton v).contDiff_potential.contDiffOn.of_le (by simp))
    (hH.distControlled.bubble_iteratedFDerivTwoDistBounded v).2.1 hQ hQc (subset_univ _)

theorem exists_isBoundedWithJointDistBound_matterField (hH : F.Hypotheses 𝒟 ε₀) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) {Q : Set RealFourSpace}
    (hQ : IsCompact Q) (hQc : Convex ℝ Q) (hQU : Q ⊆ 𝒜.chartTarget a) :
    ∃ L, IsBoundedWithJointDistBound (fun x => (F.thickenedPoint x).configuration.matterField a) (F.domain ∩ closedBall x₀ 1) Q L :=
  exists_isBoundedWithJointDistBound_of_iteratedFDerivTwo hx₀ (isOpen_chartTarget a) (fun x hx => ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isSmoothSection.1 a).of_le (by simp))
    (hH.distControlled.base_iteratedFDerivTwoDistBounded a).2.1 hQ hQc hQU

end MonopoleEquations.CoordinateDistControl
