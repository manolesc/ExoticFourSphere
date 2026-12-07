import MonopoleEquations.BubbleTreeModels.GluingPairingCutoffSupport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.GluingPairingDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

theorem norm_smul_star_segmentParallelTransport_mul_sub_le {r s : ℕ} {A A' : GaugePotential r s} {rt : RealFourSpace → ℝ} {Q : Set RealFourSpace} {L d R : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (h1 : ∀ u, |rt u| ≤ 1) (h2 : ∀ u u', |rt u - rt u'| ≤ L * ‖u - u'‖) (hQ : ∀ u, rt u ≠ 0 → ‖u‖ ≤ R → u ∈ Q)
    (hA : ∀ y ∈ Q, ∀ q ∈ Q, segmentParallelTransport A y q ∈ unitary (GaugeAmbientAlgebra r s)) (hA' : ∀ y ∈ Q, ∀ q ∈ Q, segmentParallelTransport A' y q ∈ unitary (GaugeAmbientAlgebra r s))
    (hAA : ∀ y ∈ Q, ∀ q ∈ Q, ∀ q' ∈ Q, ‖segmentParallelTransport A y q - segmentParallelTransport A' y q'‖ ≤ L * (d + ‖q - q'‖)) {y py : RealFourSpace} (hy : y ∈ Q)
    (hpy : py ∈ Q) (g g' : GaugeGroup r s) {u u' : RealFourSpace} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) :
    ‖rt u • (star (segmentParallelTransport A y u * g.1) * (segmentParallelTransport A py u * g'.1)) -
      rt u' • (star (segmentParallelTransport A' y u' * g.1) * (segmentParallelTransport A' py u' * g'.1))‖ ≤ L * ‖u - u'‖ + 2 * (L * (d + ‖u - u'‖)) := by
  refine norm_smul_sub_smul_le_of_abs_sub_le (h2 u u') (h1 u') (fun h => ?_) (fun h => ?_) (fun h h' => ?_) (by positivity)
  · have m := hQ u h hu
    exact norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem (mul_mem (hA y hy u m) g.2)) (mul_mem (hA py hpy u m) g'.2))
  · have m := hQ u' h hu'
    exact norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem (mul_mem (hA' y hy u' m) g.2)) (mul_mem (hA' py hpy u' m) g'.2))
  · have m := hQ u h hu
    have m' := hQ u' h' hu'
    refine (norm_mul_sub_mul_le_add_of_norm_le_one (norm_le_one_of_mem_unitary (Unitary.star_mem (mul_mem (hA' y hy u' m') g.2)))
      (norm_le_one_of_mem_unitary (mul_mem (hA py hpy u m) g'.2))).trans ?_
    have e1 := (norm_star_mul_sub_star_mul_le (a := segmentParallelTransport A y u) (b := segmentParallelTransport A' y u') (norm_gaugeGroup_coe_le_one g)).trans (hAA y hy u m u' m')
    have e2 := (norm_sub_mul_right_le_of_norm_le_one (a := segmentParallelTransport A py u) (b := segmentParallelTransport A' py u') (norm_gaugeGroup_coe_le_one g')).trans (hAA py hpy u m u' m')
    linarith

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

theorem controlled_gluingPairing_of_eq_parent [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold]
    (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hσ : σ.IsAdmissible) (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) {i : Fin σ.numNodes} {φ : RealFourSpace → ℝ} {ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ}
    (hc : (FrameInvariantCoordinate.gluingPairing i φ ℓ : FrameInvariantCoordinate σ r s V).IsAdmissible) (e : as i = (σ.parent i).bind as) :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.gluingPairing i φ ℓ) := by
  obtain ⟨U, hU, hUD, Lf, hLf0, hLf⟩ := exists_localModel_frame_bounds (C := C) hH hx₀ (σ.chartIndex i) (as i)
  obtain ⟨R0, hR0, hR⟩ := exists_norm_le_of_isCompact hK hKp i
  obtain ⟨Q, rt, L, hL0, h1, h2, hQ, hrt, hρ, hA⟩ := exists_localModel_potential_bounds (C := C) hS hH hx₀ (σ.chartIndex i) (as i) (R0 + R0 * Lf)
  have hRR : R0 ≤ R0 + R0 * Lf := by nlinarith
  refine controlled_gluingPairing_of_neckGaugeTransition_sub_le hS hH hσ hKp hc hU (hUD.trans inter_subset_left) (L := L * (R0 * Lf) + 2 * (L * (1 + R0 * Lf)))
    fun x hx x' hx' θ hθ hw hw' z hz => ?_
  obtain ⟨b1, b2, b3⟩ := hR θ hθ
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.1 hz.1).le
  set w := √(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) • z with hwdef
  have hw2 : |(θ.2 i).2.1| * ‖w‖ ≤ R0 := by
    refine le_trans ?_ b3
    rw [hwdef, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2 (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hw0 : 0 ≤ |(θ.2 i).2.1| * ‖w‖ := by positivity
  have r1 := ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1
  have r1' := ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw').2.2 i).1
  have hd := dist_nonneg (x := x) (y := x')
  obtain ⟨f1, f2⟩ := hLf x hx x' hx' _ r1 r1'
  obtain ⟨f1', -⟩ := hLf x' hx' x hx _ r1' r1
  have ku : ∀ y, ‖((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).frame (θ.2 i).1‖ ≤ Lf →
      ‖((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w‖ ≤ R0 + R0 * Lf := fun y hy =>
    (norm_affineChart_le _ _ _).trans (add_le_add b1 (mul_le_mul hw2 hy (norm_nonneg _) hR0))
  have kd : ‖((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w - ((F.tree x').localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w‖ ≤
      R0 * Lf * dist x x' := (norm_affineChart_sub_le _ _ _ _).trans ((mul_le_mul hw2 f2 (norm_nonneg _) hR0).trans
        (le_of_eq (by ring)))
  have hy : (θ.2 i).1 ∈ Q := hρ x _ r1 (b1.trans hRR)
  have hpy : BubbleTree.parentBasePoint σ θ i ∈ Q := by
    have := innerCutoff_parentBasePoint_ne_zero (nondegenerateAssignment_of_weightDensity_ne_zero hS hH hσ (hUD hx).1 hw) (hKp θ hθ) hw i
    refine hρ x _ ?_ (b2.trans hRR)
    have e' : as i = (F.tree x).parentVertex σ as i := e
    rw [e']; exact this
  have E : ∀ y, (F.tree y).neckGaugeTransition 𝒟.metric C σ as θ i z = rt (((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w) •
      (star (segmentParallelTransport ((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).potential (θ.2 i).1
        (((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w) * (θ.2 i).2.2.2.1) *
      (segmentParallelTransport ((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).potential (BubbleTree.parentBasePoint σ θ i)
        (((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w) * (BubbleTree.parentFrame σ θ i).1)) := fun y =>
    (neckGaugeTransition_eq_of_eq_parentVertex (F.tree y) 𝒟.metric C θ e z).trans (congrArg (fun f : RealFourSpace → ℝ =>
      f (((F.tree y).localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart (θ.2 i) w) • _) (hrt y))
  refine (le_of_eq (congrArg₂ (fun a b => ‖a - b‖) (E x) (E x'))).trans ?_
  refine (norm_smul_star_segmentParallelTransport_mul_sub_le hL0 hd h1 h2 hQ (fun y hy => (hA x (hUD hx) x' (hUD hx') y hy).1)
    (fun y hy => (hA x' (hUD hx') x (hUD hx) y hy).1) (fun y hy => (hA x (hUD hx) x' (hUD hx') y hy).2) hy hpy _ _
    (ku x f1) (ku x' f1')).trans ?_
  have := mul_le_mul_of_nonneg_left kd hL0
  nlinarith

end MonopoleEquations.GluingPairingDistControl
