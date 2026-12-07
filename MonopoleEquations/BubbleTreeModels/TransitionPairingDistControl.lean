import MonopoleEquations.BubbleTreeModels.FieldPairingDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

theorem continuousOn_segmentParallelTransport_right [Fact SegmentTransportProperties] {r s : ℕ} {U : Set RealFourSpace} (hUo : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {y : RealFourSpace} (hy : y ∈ U) : ContinuousOn (fun u => segmentParallelTransport A y u) U :=
  ((Fact.out : SegmentTransportProperties) r s U A hUo hUc hA).2.1.continuousOn.comp (f := fun u => (y, u))
    (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hy, hu⟩

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

theorem exists_compact_convex_potential_bound [Fact FieldStrengthPullbackNaturality] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts)
    {Q0 : Set RealFourSpace} (hQ0 : IsCompact Q0) (hQ0U : Q0 ⊆ 𝒜.chartTarget a) :
    ∃ Kq : Set RealFourSpace, IsCompact Kq ∧ Convex ℝ Kq ∧ tsupport (C.outerCutoff a) ⊆ Kq ∧ Q0 ⊆ Kq ∧ Kq ⊆ 𝒜.chartTarget a ∧
      ∃ L Dm, IsBoundedWithJointDistBound (fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a)) (F.domain ∩ closedBall x₀ 1) Kq L ∧
        (∀ u ∈ Kq, ∀ u' ∈ Kq, ‖u - u'‖ ≤ Dm) := by
  obtain ⟨Kq, hKc, hKcv, hsub, hKU⟩ := exists_isCompact_convex_superset_subset (isOpen_chartTarget a) (hS.hasConvexCharts a)
    ((C.hasCompactSupport_outerCutoff a).1.isCompact.union hQ0) (union_subset (tsupport_outerCutoff_subset_chartTarget C a) hQ0U)
  obtain ⟨L, hL⟩ := exists_isBoundedWithJointDistBound_coordinatePotential hH hx₀ a hKc hKcv hKU
  obtain ⟨Dm, hD⟩ := exists_norm_sub_le_of_isCompact hKc
  exact ⟨Kq, hKc, hKcv, subset_union_left.trans hsub, subset_union_right.trans hsub, hKU, L, Dm, hL, hD⟩

theorem contDiffOn_coordinatePotential_chartTarget [Fact FieldStrengthPullbackNaturality] (hH : F.Hypotheses 𝒟 ε₀) (a : Fin 𝒜.numCharts) {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) :
    ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a)) (𝒜.chartTarget a) :=
  BubbleTreeContinuity.contDiffOn_coordinatePotential ((𝒟.metric (F.time x)).frame_isSmoothOn a) ((hH.tree_isAdmissible x hx).isSolution.isSmoothConfiguration.isConnection.smooth a)

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem coordinateLocallyDistControlled_transitionPairing [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold] (hS : StandingHypotheses 𝒟)
    (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (a b : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) (hφ : IsSmoothTestFunction φ)
    (hφs : tsupport φ ⊆ 𝒜.overlap a b) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.transition a b φ ℓ) := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  by_cases hne : (tsupport φ).Nonempty
  swap
  · refine ⟨univ, univ_mem, 0, fun x _ x' _ θ _ _ _ => ?_⟩
    have h0 : ∀ u, φ u = 0 := fun u => image_eq_zero_of_notMem_tsupport fun h => hne ⟨u, h⟩
    simp only [BubbleTree.evalCoordinate, h0, zero_mul, integral_zero, sub_self, abs_zero, le_refl]
  obtain ⟨u₀, hu₀⟩ := hne
  have hUa : (𝒜.chartTarget a).Nonempty := ⟨u₀, hA.overlap_subset a b (hφs hu₀)⟩
  have hUb : (𝒜.chartTarget b).Nonempty := ⟨_, hA.overlap_subset b a (hA.transition_mem_overlap a b u₀ (hφs hu₀))⟩
  have hψc : ContinuousOn (𝒜.transition a b) (𝒜.overlap a b) := (hA.contDiffOn_transition a b).continuousOn
  have hψK : IsCompact (𝒜.transition a b '' tsupport φ) := hφ.2.isCompact.image_of_continuousOn (hψc.mono hφs)
  have hψU : 𝒜.transition a b '' tsupport φ ⊆ 𝒜.chartTarget b := by
    rintro _ ⟨u, hu, rfl⟩; exact hA.overlap_subset b a (hA.transition_mem_overlap a b u (hφs hu))
  obtain ⟨Qa, hQac, hQav, hrta, hφa, hQaU, La, Da, hLa, hDa⟩ :=
    exists_compact_convex_potential_bound hS hH hx₀ C a hφ.2.isCompact (hφs.trans (hA.overlap_subset a b))
  obtain ⟨Qb, hQbc, hQbv, hrtb, hφb, hQbU, Lb, Db, hLb, hDb⟩ := exists_compact_convex_potential_bound hS hH hx₀ C b hψK hψU
  set Aa := fun x => coordinatePotential ((𝒟.metric (F.time x)).frame a) ((F.thickenedPoint x).configuration.potential a)
  set Ab := fun x => coordinatePotential ((𝒟.metric (F.time x)).frame b) ((F.thickenedPoint x).configuration.potential b)
  set Lf := ‖ℓ‖ * (8 * Da * La + 8 * Db * Lb)
  refine ⟨F.domain ∩ closedBall x₀ 1, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos)),
    (∫ w, |φ w|) * Lf, fun x hx x' hx' θ _ hw _ => ?_⟩
  have hya : (θ.1 a).1 ∈ Qa := hrta (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a (subset_tsupport _
    ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 a |>.1 hUa)))
  have hyb : (θ.1 b).1 ∈ Qb := hrtb (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C b (subset_tsupport _
    ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 b |>.1 hUb)))
  set G := fun x u => ℓ (star (segmentParallelTransport (Aa x) (θ.1 a).1 u * (θ.1 a).2.1) * SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u *
    (segmentParallelTransport (Ab x) (θ.1 b).1 (𝒜.transition a b u) * (θ.1 b).2.1)) with hG
  have e : ∀ x, (F.tree x).evalCoordinate 𝒟.metric C σ as θ (.transition a b φ ℓ) = ∫ u, φ u * G x u := fun x => rfl
  rw [e, e]
  have hcont : ∀ x ∈ F.domain, ContinuousOn (G x) (𝒜.overlap a b) := fun x hx => by
    have c1 := continuousOn_segmentParallelTransport_right (isOpen_chartTarget a) (hS.hasConvexCharts a) (contDiffOn_coordinatePotential_chartTarget hH a hx) (hQaU hya)
    have c2 := continuousOn_segmentParallelTransport_right (isOpen_chartTarget b) (hS.hasConvexCharts b) (contDiffOn_coordinatePotential_chartTarget hH b hx) (hQbU hyb)
    have c3 : ContinuousOn (fun u => SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u) (𝒜.overlap a b) :=
      (continuous_snd.comp continuous_snd).comp_continuousOn (F.bundleClass.1.contDiffOn_liftedTransition a b).continuousOn
    refine ℓ.continuous.comp_continuousOn ((((c1.mono (hA.overlap_subset a b)).mul continuousOn_const).star.mul c3).mul
      ((c2.comp hψc fun u hu => hA.overlap_subset b a (hA.transition_mem_overlap a b u hu)).mul continuousOn_const))
  refine (abs_integral_mul_sub_integral_mul_le hφ.1.continuous hφ.2 (hA.isOpen_overlap a b) hφs (hcont x hx.1) (hcont x' hx'.1)
    (δ := Lf * dist x x') fun u hu => ?_).trans (le_of_eq (by ring))
  have hua : u ∈ Qa := hφa hu
  have hub : 𝒜.transition a b u ∈ Qb := hφb ⟨u, hu, rfl⟩
  obtain ⟨pa, ua1, ua2⟩ := norm_segmentParallelTransport_param_sub_le hQav hLa hDa (fun x hx => (contDiffOn_coordinatePotential_chartTarget hH a hx.1).continuousOn.mono hQaU)
    hx hx' hya hua
  obtain ⟨pb, ub1, ub2⟩ := norm_segmentParallelTransport_param_sub_le hQbv hLb hDb (fun x hx => (contDiffOn_coordinatePotential_chartTarget hH b hx.1).continuousOn.mono hQbU)
    hx hx' hyb hub
  have hT : SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u ∈ unitary (GaugeAmbientAlgebra r s) :=
    (SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (F.bundleClass.1.liftedTransition_mem_unitary a b u (hφs hu))).2.2
  have hX := norm_mul_mul_sub_mul_mul_le_of_mem_unitary (Unitary.star_mem (mul_mem ua1 (θ.1 a).2.2)) hT (mul_mem ub1 (θ.1 b).2.2)
    (Unitary.star_mem (mul_mem ua2 (θ.1 a).2.2)) hT (mul_mem ub2 (θ.1 b).2.2)
  have s1 := norm_star_mul_sub_star_mul_le (a := segmentParallelTransport (Aa x) (θ.1 a).1 u) (b := segmentParallelTransport (Aa x') (θ.1 a).1 u) (norm_gaugeGroup_coe_le_one (θ.1 a).2)
  have s3 := norm_sub_mul_right_le_of_norm_le_one (a := segmentParallelTransport (Ab x) (θ.1 b).1 (𝒜.transition a b u)) (b := segmentParallelTransport (Ab x') (θ.1 b).1 (𝒜.transition a b u))
    (norm_gaugeGroup_coe_le_one (θ.1 b).2)
  simp only [hG, ← map_sub]
  have hl := ℓ.le_opNorm (star (segmentParallelTransport (Aa x) (θ.1 a).1 u * (θ.1 a).2.1) * SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u *
    (segmentParallelTransport (Ab x) (θ.1 b).1 (𝒜.transition a b u) * (θ.1 b).2.1) - star (segmentParallelTransport (Aa x') (θ.1 a).1 u * (θ.1 a).2.1) *
    SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u * (segmentParallelTransport (Ab x') (θ.1 b).1 (𝒜.transition a b u) * (θ.1 b).2.1))
  rw [Real.norm_eq_abs] at hl
  refine hl.trans ?_
  simp only [sub_self, norm_zero, add_zero] at hX
  have : ‖star (segmentParallelTransport (Aa x) (θ.1 a).1 u * (θ.1 a).2.1) * SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u *
    (segmentParallelTransport (Ab x) (θ.1 b).1 (𝒜.transition a b u) * (θ.1 b).2.1) - star (segmentParallelTransport (Aa x') (θ.1 a).1 u * (θ.1 a).2.1) *
    SpinGaugeMonoid.gaugePart (F.bundleClass.1.liftedTransition a b) u * (segmentParallelTransport (Ab x') (θ.1 b).1 (𝒜.transition a b u) * (θ.1 b).2.1)‖ ≤
      (8 * Da * La + 8 * Db * Lb) * dist x x' := by nlinarith
  calc ‖ℓ‖ * _ ≤ ‖ℓ‖ * ((8 * Da * La + 8 * Db * Lb) * dist x x') := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = Lf * dist x x' := by ring

end MonopoleEquations.CoordinateDistControl
