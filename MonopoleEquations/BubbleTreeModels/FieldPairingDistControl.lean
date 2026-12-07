import MonopoleEquations.BubbleTreeModels.ChartPairingDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

theorem norm_segmentParallelTransport_param_sub_le [Fact SegmentParallelTransportProperties] {r s d : ℕ} {A : StandardInnerSpace d → GaugePotential r s} {S : Set (StandardInnerSpace d)} {Q : Set RealFourSpace}
    (hQ : Convex ℝ Q) {L Dm : ℝ} (hL : IsBoundedWithJointDistBound A S Q L) (hD : ∀ u ∈ Q, ∀ u' ∈ Q, ‖u - u'‖ ≤ Dm)
    (hc : ∀ x ∈ S, ContinuousOn (A x) Q) {x x' : StandardInnerSpace d} (hx : x ∈ S) (hx' : x' ∈ S) {p q : RealFourSpace} (hp : p ∈ Q)
    (hq : q ∈ Q) : ‖segmentParallelTransport (A x) p q - segmentParallelTransport (A x') p q‖ ≤ 8 * Dm * L * dist x x' ∧
      segmentParallelTransport (A x) p q ∈ unitary (GaugeAmbientAlgebra r s) ∧ segmentParallelTransport (A x') p q ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h := norm_segmentParallelTransport_sub_le_of_convex hQ (hc x hx) (hc x' hx') (δ := L * dist x x') hL.1
    (fun u hu u' hu' => (hL.2.2 x hx x' hx' u hu u' hu').trans (le_of_eq (by ring)))
    (fun u hu => hL.2.1 x' hx' u hu) hD hp hq hp hq
  simp only [sub_self, norm_zero, add_zero, mul_zero, zero_mul] at h
  exact ⟨h.1.trans (le_of_eq (by ring)), h.2⟩

theorem exists_norm_groupAction_sub_le {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) : ∃ La, 0 ≤ La ∧ ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ g' ∈ unitary (GaugeAmbientAlgebra r s),
      ‖P.groupAction g - P.groupAction g'‖ ≤ La * ‖g - g'‖ := by
  obtain ⟨La, hLa0, hLa⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact isOpen_univ (hP.contDiff_groupAction.contDiffOn.of_le (by simp))
    (isCompact_closedBall (0 : GaugeAmbientAlgebra r s) 1) (subset_univ _)
  exact ⟨La, hLa0, fun g hg g' hg' => hLa g (by simpa using norm_le_one_of_mem_unitary hg) g'
    (by simpa using norm_le_one_of_mem_unitary hg')⟩

theorem norm_groupAction_apply_sub_le {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {g g' : GaugeAmbientAlgebra r s} (hg' : g' ∈ unitary (GaugeAmbientAlgebra r s)) (w w' : V) :
    ‖P.groupAction g w - P.groupAction g' w'‖ ≤ ‖P.groupAction g - P.groupAction g'‖ * ‖w‖ + ‖w - w'‖ := by
  have e : P.groupAction g w - P.groupAction g' w' = (P.groupAction g - P.groupAction g') w + P.groupAction g' (w - w') := by
    simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((P.groupAction g - P.groupAction g').le_opNorm w) ?_)
  rw [SampleFunctionalBounds.norm_groupAction_of_mem_unitary hP hg']

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

def sampleIntegrand (P : QuaternionicRepresentation r s V) (A : GaugePotential r s) (rt : RealFourSpace → ℝ) (y : RealFourSpace) (g : GaugeGroup r s) (u : RealFourSpace → V) (v : V) (z : RealFourSpace) : ℝ :=
  1 * rt z * ⟪v, P.groupAction (star (segmentParallelTransport A y z * g.1)) (u z)⟫

theorem continuous_sampleIntegrand [Fact SegmentTransportProperties] (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace} (hUo : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {rt : RealFourSpace → ℝ} (hrt : Continuous rt) (hrs : tsupport rt ⊆ U) {y : RealFourSpace}
    (hy : y ∈ U) (g : GaugeGroup r s) {u : RealFourSpace → V} (hu : ContinuousOn u U) (v : V) :
    Continuous (sampleIntegrand P A rt y g u v) := by
  have hp := ((Fact.out : SegmentTransportProperties) r s U A hUo hUc hA).2.1.continuousOn
  have hsg : ContinuousOn (fun z => segmentParallelTransport A y z * g.1) U :=
    (hp.comp (f := fun z => (y, z)) (continuousOn_const.prodMk continuousOn_id) fun _ hz => ⟨hy, hz⟩).mul
      continuousOn_const
  refine ContinuousOn.continuous_of_tsupport_subset (s := U) ?_ hUo ?_
  · refine ((continuous_const.mul hrt).continuousOn).mul ?_
    exact continuousOn_const.inner ((hP.contDiff_groupAction.continuous.comp_continuousOn hsg.star).clm_apply hu)
  · refine (closure_minimal (fun z hz => subset_tsupport _ ?_) (isClosed_tsupport _)).trans hrs
    intro h0; apply hz; simp [sampleIntegrand, h0]

theorem coordinateLocallyDistControlled_fieldPairing [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀)
    (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) (v : V) (hφ : IsSmoothTestFunction φ) :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.fieldPairing a φ v) := by
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  by_cases hU : (𝒜.chartTarget a).Nonempty
  swap
  · refine ⟨univ, univ_mem, 0, fun x _ x' _ θ _ _ _ => ?_⟩
    simp only [BubbleTree.evalCoordinate, ChartPotentialData.sectionPairing, BubbleTree.localModel, outerCutoff_eq_zero_of_not_nonempty C hU, zero_mul, mul_zero, integral_zero, sub_self,
      abs_zero, le_refl]
  obtain ⟨Kq, hKc, hKcv, hsub, hKU⟩ := exists_isCompact_convex_superset_subset (isOpen_chartTarget a) (hS.hasConvexCharts a) (C.hasCompactSupport_outerCutoff a).1.isCompact (tsupport_outerCutoff_subset_chartTarget C a)
  obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_coordinatePotential hH hx₀ a hKc hKcv hKU
  obtain ⟨LΦ, hLΦ⟩ := exists_isBoundedWithJointDistBound_matterField hH hx₀ a hKc hKcv hKU
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hKc
  obtain ⟨La, hLa0, hLa⟩ := exists_norm_groupAction_sub_le hP
  set A := fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a) with hAdef
  have hAs : ∀ x ∈ F.domain, ContDiffOn ℝ ∞ (A x) (𝒜.chartTarget a) := fun x hx =>
    BubbleTreeContinuity.contDiffOn_coordinatePotential ((𝒟.metric (F.time x)).frame_isSmoothOn a) ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isConnection.smooth a)
  have hD0 : ∀ u ∈ Kq, 0 ≤ Dm := fun u hu => (norm_nonneg _).trans (hD u hu u hu)
  set Lf := ‖v‖ * (La * (8 * Dm * L) * LΦ + LΦ)
  refine ⟨F.domain ∩ closedBall x₀ 1, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos)),
    (∫ w, |φ w|) * Lf, fun x hx x' hx' θ _ hw _ => ?_⟩
  have hy : (θ.1 a).1 ∈ Kq := hsub (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a (subset_tsupport _
    ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 a |>.1 hU)))
  have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.fieldPairing a φ v) =
      ∫ z, φ z * sampleIntegrand P (A x) (C.outerCutoff a) (θ.1 a).1 (θ.1 a).2 ((F.thickenedPoint x).configuration.matterField a) v z := fun x => rfl
  rw [e, e]
  have hcont : ∀ x ∈ F.domain, Continuous (sampleIntegrand P (A x) (C.outerCutoff a) (θ.1 a).1 (θ.1 a).2 ((F.thickenedPoint x).configuration.matterField a) v) :=
    fun x hx => continuous_sampleIntegrand hP (isOpen_chartTarget a) (hS.hasConvexCharts a) (hAs x hx) (C.contDiff_innerCutoff_outerCutoff a).2.continuous (tsupport_outerCutoff_subset_chartTarget C a) (hKU hy) _
      ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isSmoothSection.1 a).continuousOn v
  refine (abs_integral_mul_sub_integral_mul_le hφ.1.continuous hφ.2 isOpen_univ (subset_univ _) (hcont x hx.1).continuousOn
    (hcont x' hx'.1).continuousOn (δ := Lf * dist x x') fun z _ => ?_).trans (le_of_eq (by ring))
  simp only [sampleIntegrand]
  by_cases hz : C.outerCutoff a z = 0
  · simp only [hz, mul_zero, zero_mul, sub_self, abs_zero]
    have := hD0 _ hy; have := hL.1; have := hLΦ.1
    exact mul_nonneg (by positivity : 0 ≤ Lf) dist_nonneg
  have hzK : z ∈ Kq := hsub (subset_tsupport _ hz)
  obtain ⟨hpd, hu1, hu2⟩ := norm_segmentParallelTransport_param_sub_le hKcv hL hD (fun x hx => (hAs x hx.1).continuousOn.mono hKU) hx hx' hy hzK
  have hS1 : ‖star (segmentParallelTransport (A x) (θ.1 a).1 z * (θ.1 a).2.1) - star (segmentParallelTransport (A x') (θ.1 a).1 z * (θ.1 a).2.1)‖ ≤
      8 * Dm * L * dist x x' := (norm_star_mul_sub_star_mul_le (norm_gaugeGroup_coe_le_one _)).trans hpd
  have hact := norm_groupAction_apply_sub_le hP (g := star (segmentParallelTransport (A x) (θ.1 a).1 z * (θ.1 a).2.1)) (Unitary.star_mem (mul_mem hu2 (θ.1 a).2.2)) ((F.thickenedPoint x).configuration.matterField a z) ((F.thickenedPoint x').configuration.matterField a z)
  have hA1 := (hLa _ (Unitary.star_mem (mul_mem hu1 (θ.1 a).2.2)) _
    (Unitary.star_mem (mul_mem hu2 (θ.1 a).2.2))).trans (mul_le_mul_of_nonneg_left hS1 hLa0)
  have hΦ1 := hLΦ.2.1 x hx z hzK
  have hΦ2 := hLΦ.norm_sub_le_mul_dist_of_mem hx hx' hzK
  rw [← mul_sub, ← inner_sub_right, abs_mul, one_mul]
  have hrt := abs_outerCutoff_le_one C a z
  have hin := abs_real_inner_le_norm v (P.groupAction (star (segmentParallelTransport (A x) (θ.1 a).1 z * (θ.1 a).2.1)) ((F.thickenedPoint x).configuration.matterField a z) -
    P.groupAction (star (segmentParallelTransport (A x') (θ.1 a).1 z * (θ.1 a).2.1)) ((F.thickenedPoint x').configuration.matterField a z))
  have hd := dist_nonneg (x := x) (y := x')
  have h8 : 0 ≤ 8 * Dm * L := by have := hD0 _ hy; have := hL.1; positivity
  have k1 := mul_le_mul hA1 hΦ1 (norm_nonneg _) (by positivity)
  have k2 : ‖P.groupAction (star (segmentParallelTransport (A x) (θ.1 a).1 z * (θ.1 a).2.1)) ((F.thickenedPoint x).configuration.matterField a z) -
      P.groupAction (star (segmentParallelTransport (A x') (θ.1 a).1 z * (θ.1 a).2.1)) ((F.thickenedPoint x').configuration.matterField a z)‖ ≤
      (La * (8 * Dm * L) * LΦ + LΦ) * dist x x' := by
    refine hact.trans ?_
    nlinarith
  have k3 := mul_le_mul_of_nonneg_left k2 (norm_nonneg v)
  calc |C.outerCutoff a z| * |⟪v, _⟫| ≤ 1 * (‖v‖ * ((La * (8 * Dm * L) * LΦ + LΦ) * dist x x')) :=
        mul_le_mul hrt (hin.trans k3) (abs_nonneg _) zero_le_one
    _ = Lf * dist x x' := by ring

end MonopoleEquations.CoordinateDistControl
