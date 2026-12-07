import MonopoleEquations.BubbleTreeModels.GluingPairingAtParent
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.GluingPairingDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

omit [FiniteDimensional ℝ V] in
theorem exists_nhds_attachingPoint_gaugeIdentification_dist_le [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (C : ChartCutoffs 𝒜) (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts) (c : Fin F.numVertices) :
    ∃ U ∈ 𝓝[F.domain] x₀, U ⊆ F.domain ∩ closedBall x₀ 1 ∧ ∃ L, 0 ≤ L ∧ ∀ x ∈ U, ∀ x' ∈ U, IsVertexInCutoffSupport F C x a c →
      IsVertexInCutoffSupport F C x' a c → (F.tree x).gaugeIdentificationInChart a c ∈ unitary (GaugeAmbientAlgebra r s) ∧ ‖(F.tree x).attachingPointInChart a c‖ ≤ L ∧
      ‖(F.tree x).gaugeIdentificationInChart a c - (F.tree x').gaugeIdentificationInChart a c‖ ≤ L * dist x x' ∧
      ‖(F.tree x).attachingPointInChart a c - (F.tree x').attachingPointInChart a c‖ ≤ L * dist x x' := by
  cases hp : F.parent c with
  | none =>
    have eι : ∀ x, (F.tree x).gaugeIdentificationInChart a c = star (F.bundleClass.1.liftedTransition (F.chart c) a (F.vertexChartPoint x c)).2.2 := fun x => by
      show (if F.parent c = none then _ else _) = _
      rw [if_pos hp]; exact mul_one _
    have ea : ∀ x, (F.tree x).attachingPointInChart a c = 𝒜.chart a (F.basePoint x c) := fun x => by
      show (if F.parent c = none then _ else _) = _
      rw [if_pos hp]; rfl
    obtain ⟨U, hU, Lk, hLk⟩ := exists_mem_nhdsWithin_norm_liftedTransition_sub_le hH C hx₀ a c
    obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact_of_continuousOn (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a) (continuousOn_id (α := RealFourSpace))
    refine ⟨U ∩ (F.domain ∩ closedBall x₀ 1), inter_mem hU inter_closedBall_mem_nhdsWithin, inter_subset_right, M + |Lk|, by positivity,
      fun x hx x' hx' h h' => ?_⟩
    have hd := dist_nonneg (x := x) (y := x')
    obtain ⟨k1, k2⟩ := hLk x hx.1 x' hx'.1 h h'
    have hle : Lk * dist x x' ≤ (M + |Lk|) * dist x x' :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self Lk]) hd
    have hu := liftedTransition_vertexChartPoint_mem_unitary hH hx.2.1 h
    rw [eι, eι, ea, ea]
    refine ⟨Unitary.star_mem ⟨congrArg (fun q => q.2.2) hu.1, congrArg (fun q => q.2.2) hu.2⟩, ?_, ?_, k2.trans hle⟩
    · have : ‖𝒜.chart a (F.basePoint x c)‖ ≤ M := hM _ (subset_tsupport _ h.2)
      linarith [abs_nonneg Lk]
    · rw [← star_sub, norm_star]
      exact ((norm_snd_le (F.bundleClass.1.liftedTransition (F.chart c) a (F.vertexChartPoint x c) - F.bundleClass.1.liftedTransition (F.chart c) a (F.vertexChartPoint x' c)).2).trans
        (norm_snd_le _)).trans (k1.trans hle)
  | some u =>
    have hne : ¬ F.parent c = none := by rw [hp]; simp
    have eι : ∀ x, (F.tree x).gaugeIdentificationInChart a c = 1 := fun x => by
      show (if F.parent c = none then _ else _) = _
      rw [if_neg hne]; rfl
    have ea : ∀ x, (F.tree x).attachingPointInChart a c = F.attachPoint x c := fun x => by
      show (if F.parent c = none then _ else _) = _
      rw [if_neg hne]; rfl
    obtain ⟨Lt, hLt0, hLt⟩ := exists_abs_time_sub_le_mul_dist hH
    refine ⟨_, inter_closedBall_mem_nhdsWithin, subset_rfl, ‖F.attachPoint x₀ c‖ + Lt, by positivity, fun x hx x' hx' _ _ => ?_⟩
    have hd := dist_nonneg (x := x) (y := x')
    rw [eι, eι, ea, ea]
    refine ⟨one_mem _, ?_, by simp; positivity, ((hLt x hx.1 x' hx'.1).2 c).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (F.attachPoint x₀ c)]) hd)⟩
    have h1 := (hLt x hx.1 x₀ hx₀).2 c
    have h2 : dist x x₀ ≤ 1 := hx.2
    have := norm_le_norm_add_norm_sub' (F.attachPoint x c) (F.attachPoint x₀ c)
    nlinarith

theorem iteratedFDerivTwoDistBoundedOnCompacts_mono {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {D D' : Set (StandardInnerSpace d)} {U : Set RealFourSpace}
    {f : StandardInnerSpace d → RealFourSpace → W} (h : IteratedFDerivTwoDistBoundedOnCompacts D U f) (hD : D' ⊆ D) : IteratedFDerivTwoDistBoundedOnCompacts D' U f := fun L hL hc =>
  (h L hL hc).imp fun _ hC ζ hζ ζ' hζ' => hC ζ (hD hζ) ζ' (hD hζ')

theorem coordinateLocallyDistControlled_gluingPairing_of_ne_parent [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold]
    [Fact TransportFromInfinityLocallyBounded] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hσ : σ.IsAdmissible) (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) {i : Fin σ.numNodes} {φ : RealFourSpace → ℝ} {ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ}
    (hc : (FrameInvariantCoordinate.gluingPairing i φ ℓ : FrameInvariantCoordinate σ r s V).IsAdmissible) (e : as i ≠ (σ.parent i).bind as) {c : Fin F.numVertices} (hi : as i = some c)
    (hpar : F.parent c = (σ.parent i).bind as) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.gluingPairing i φ ℓ) := by
  obtain ⟨U1, hU1, hUD1, Lf, hLf0, hLf⟩ := exists_localModel_frame_bounds (C := C) hH hx₀ (σ.chartIndex i) (some c)
  obtain ⟨U2, hU2, hUD2, La, hLa0, hLa⟩ := exists_nhds_attachingPoint_gaugeIdentification_dist_le hH C hx₀ (σ.chartIndex i) c
  obtain ⟨R0, hR0, hR⟩ := exists_norm_le_of_isCompact hK hKp i
  obtain ⟨Q, rt, L, hL0, -, -, -, -, hρ, hA⟩ := exists_localModel_potential_bounds (C := C) hS hH hx₀ (σ.chartIndex i) ((σ.parent i).bind as) (R0 + La)
  obtain ⟨Ci, hCi⟩ := (Fact.out : TransportFromInfinityLocallyBounded) r s F.paramDim (F.domain ∩ closedBall x₀ 1) (fun x => F.vertexData x c) (F.clutching c)
    (isBounded_closedBall.subset inter_subset_right)
    (fun x hx => ⟨(hH.tree_isAdmissible x hx.1).bubble_isInstanton c, (hH.distControlled.bubble_iteratedFDerivTwoDistBounded c).1 x hx.1⟩) (iteratedFDerivTwoDistBoundedOnCompacts_mono (hH.distControlled.bubble_iteratedFDerivTwoDistBounded c).2.1 inter_subset_left)
    (iteratedFDerivTwoDistBoundedOnCompacts_mono (hH.distControlled.bubble_iteratedFDerivTwoDistBounded c).2.2.1 inter_subset_left) R0
  refine controlled_gluingPairing_of_neckGaugeTransition_sub_le hS hH hσ hKp hc (inter_mem hU1 hU2) (inter_subset_left.trans (hUD1.trans inter_subset_left))
    (L := |Ci| * (1 + Lf) + La + L * (1 + La)) fun x hx x' hx' θ hθ hw hw' z hz => ?_
  obtain ⟨b1, b2, -⟩ := hR θ hθ
  have hd := dist_nonneg (x := x) (y := x')
  have hxD := hUD1 hx.1
  have hxD' := hUD1 hx'.1
  have hz0 : z ≠ 0 := fun h0 => hz.2 (by simp [h0])
  have r1 : ∀ y', ((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (some c)).innerCutoff y' ≠ 0 :=
    localModel_innerCutoff_ne_zero_of_eq_some (F.tree x) 𝒟.metric C hi ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1
  have r1' : ∀ y', ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (some c)).innerCutoff y' ≠ 0 :=
    localModel_innerCutoff_ne_zero_of_eq_some (F.tree x') 𝒟.metric C hi ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw').2.2 i).1
  have n1 := isVertexInCutoffSupport_of_innerCutoff_ne_zero (r1 0)
  have n1' := isVertexInCutoffSupport_of_innerCutoff_ne_zero (r1' 0)
  obtain ⟨-, f2⟩ := hLf x hx.1 x' hx'.1 0 (r1 0) (r1' 0)
  obtain ⟨u1, a1, a2, a3⟩ := hLa x hx.2 x' hx'.2 n1 n1'
  obtain ⟨u1', a1', -, -⟩ := hLa x' hx'.2 x hx.2 n1' n1
  have p1 := innerCutoff_parentBasePoint_ne_zero (nondegenerateAssignment_of_weightDensity_ne_zero hS hH hσ hxD.1 hw) (hKp θ hθ) hw i
  have p1' := innerCutoff_parentBasePoint_ne_zero (nondegenerateAssignment_of_weightDensity_ne_zero hS hH hσ hxD'.1 hw') (hKp θ hθ) hw' i
  have hpy : BubbleTree.parentBasePoint σ θ i ∈ Q := hρ x _ p1 (by linarith)
  have hat : (F.tree x).attachingPointInChart (σ.chartIndex i) c ∈ Q := hρ x _ (innerCutoff_attachingPointInChart_ne_zero (F.tree x) 𝒟.metric C hpar n1.2 p1) (by linarith)
  have hat' : (F.tree x').attachingPointInChart (σ.chartIndex i) c ∈ Q := hρ x' _ (innerCutoff_attachingPointInChart_ne_zero (F.tree x') 𝒟.metric C hpar n1'.2 p1') (by linarith)
  set w := leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z with hwdef
  have hwn : ‖w‖ = ‖z‖ := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _) norm_one).1 z
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have sph : ∀ y ∈ F.domain, IsVertexInCutoffSupport F C y (σ.chartIndex i) c →
      ‖z‖⁻¹ • ((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w ∈ sphere (0 : RealFourSpace) 1 := fun y hy hn => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    refine (congrArg (fun t => ‖z‖⁻¹ * t) ((BubbleTreeContinuity.norm_localModel_frame_apply_vertex C (hH.tree_isAdmissible y hy) hn.1 0 w).trans hwn)).trans ?_
    exact inv_mul_cancel₀ hzn
  have dθ : dist (‖z‖⁻¹ • ((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w)
      (‖z‖⁻¹ • ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w) ≤ Lf * dist x x' := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_norm]
    have h3 := (((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 - ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0).le_opNorm w
    rw [hwn] at h3
    have h4 : ‖((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w - ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w‖ ≤
        Lf * dist x x' * ‖z‖ := h3.trans (mul_le_mul_of_nonneg_right f2 (norm_nonneg _))
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hz0), mul_comm]
    exact h4
  have hinf := hCi x hxD x' hxD' (θ.2 i).1 (mem_closedBall_zero_iff.2 b1) _ (sph x hxD.1 n1) _ (sph x' hxD'.1 n1')
  have uinf : ∀ y ∈ F.domain, ∀ t ∈ sphere (0 : RealFourSpace) 1, (F.vertexData y c).transportFromInfinity (θ.2 i).1 t ∈ unitary (GaugeAmbientAlgebra r s) :=
    fun y hy t ht => (((Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hS.isAdmissible (F.vertexData y c)
      ((hH.tree_isAdmissible y hy).bubble_isInstanton c)).2.2.2.2.2.2.1 _ t (mem_sphere_zero_iff_norm.1 ht)).1
  obtain ⟨q1, q2⟩ := hA x hxD x' hxD' _ hpy
  obtain ⟨q1', -⟩ := hA x' hxD' x hxD _ hpy
  have hg : star (θ.2 i).2.2.2.1 ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem (θ.2 i).2.2.2.2
  refine (le_of_eq (congrArg₂ (fun a b => ‖a - b‖) (neckGaugeTransition_eq_of_ne_parentVertex (F.tree x) 𝒟.metric C θ e hi z)
    (neckGaugeTransition_eq_of_ne_parentVertex (F.tree x') 𝒟.metric C θ e hi z))).trans ?_
  refine (norm_mul_mul_sub_mul_mul_le_of_mem_unitary (mul_mem hg (uinf x hxD.1 _ (sph x hxD.1 n1))) (Unitary.star_mem u1)
    (mul_mem (q1 _ hat) (BubbleTree.parentFrame σ θ i).2) (mul_mem hg (uinf x' hxD'.1 _ (sph x' hxD'.1 n1')))
    (Unitary.star_mem u1') (mul_mem (q1' _ hat') (BubbleTree.parentFrame σ θ i).2)).trans ?_
  have t1 := norm_mul_sub_mul_le_add_of_norm_le_one (a := star (θ.2 i).2.2.2.1) (a' := star (θ.2 i).2.2.2.1) (norm_le_one_of_mem_unitary hg)
    (norm_le_one_of_mem_unitary (uinf x hxD.1 _ (sph x hxD.1 n1)))
    (b' := (F.vertexData x' c).transportFromInfinity (θ.2 i).1 (‖z‖⁻¹ • ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 w))
  rw [sub_self, norm_zero, zero_add] at t1
  have t1' := t1.trans (hinf.trans ((mul_le_mul_of_nonneg_right (le_abs_self Ci) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl dθ) (abs_nonneg Ci))))
  have t2 : ‖star ((F.tree x).gaugeIdentificationInChart (σ.chartIndex i) c) - star ((F.tree x').gaugeIdentificationInChart (σ.chartIndex i) c)‖ ≤ La * dist x x' := by
    rw [← star_sub, norm_star]; exact a2
  have t3 := (norm_sub_mul_right_le_of_norm_le_one (norm_gaugeGroup_coe_le_one (BubbleTree.parentFrame σ θ i))).trans ((q2 _ hat _ hat').trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl a3) hL0))
  refine (add_le_add (add_le_add t1' t2) t3).trans (le_of_eq (by ring))

end MonopoleEquations.GluingPairingDistControl

namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.GluingPairingDistControl MonopoleEquations.MomentDistControlledDependence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

omit [ConnectedSpace X] [BorelSpace X] in
theorem coordinateLocallyDistControlled_gluingPairing [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold]
    [Fact TransportFromInfinityLocallyBounded] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hσ : σ.IsAdmissible) (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) (i : Fin σ.numNodes) (φ : RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
    (hc : (FrameInvariantCoordinate.gluingPairing i φ ℓ : FrameInvariantCoordinate σ r s V).IsAdmissible) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.gluingPairing i φ ℓ) := by
  by_cases e : as i = (σ.parent i).bind as
  · exact controlled_gluingPairing_of_eq_parent hS hH hx₀ hσ hK hKp hc e
  by_cases h : ∃ c, as i = some c ∧ F.parent c = (σ.parent i).bind as
  · obtain ⟨c, h1, h2⟩ := h
    exact coordinateLocallyDistControlled_gluingPairing_of_ne_parent hS hH hx₀ hσ hK hKp hc e h1 h2
  · refine ⟨univ, univ_mem, 0, fun x _ x' _ θ _ hw _ => ?_⟩
    exact (h (((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).1 i).resolve_left e)).elim

end MonopoleEquations.CoordinateDistControl
