import MonopoleEquations.BubbleTreeModels.PotentialFromParallelTransport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}

def rootGaugeTransformation (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (y y₀ : Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s) :
    𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun a u =>
  (T.localModel M C a none).radialGauge (y₀ a).1 (y₀ a).2 u * star ((T.localModel M C a none).radialGauge (y a).1 (y a).2 u)

theorem mem_chartTarget_of_outerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.outerCutoff a x ≠ 0) : x ∈ 𝒜.chartTarget a :=
  (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ h)
theorem outerCutoff_eq_one_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.innerCutoff a x ≠ 0) : C.outerCutoff a x = 1 :=
  (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x (subset_tsupport _ h)
theorem mem_chartTarget_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.innerCutoff a x ≠ 0) : x ∈ 𝒜.chartTarget a :=
  mem_chartTarget_of_outerCutoff_ne_zero C (by rw [outerCutoff_eq_one_of_innerCutoff_ne_zero C h]; exact one_ne_zero)

section
variable [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)
  (hs : 𝒜.HasConvexCharts) (hT : (T.bundle.metric M T.configuration.time).IsSmoothConfiguration T.configuration.configuration)
include hs hT

theorem contDiffOn_localModel_root_potential (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (T.localModel M C a none).potential (𝒜.chartTarget a) :=
  contDiffOn_coordinatePotential ((M T.configuration.time).frame_isSmoothOn a) (hT.isConnection.smooth a)

theorem isSmoothUnitaryOn_localModel_root_radialGauge {y : Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s} (hy : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (y a).1 ∈ 𝒜.chartTarget a)
    (a : Fin 𝒜.numCharts) : IsSmoothUnitaryOn ((T.localModel M C a none).radialGauge (y a).1 (y a).2) (𝒜.chartTarget a) := by
  by_cases h : ∃ x, x ∈ 𝒜.chartTarget a
  · exact isSmoothUnitaryOn_radialGauge (𝒜.chart a).open_target (hs a) (contDiffOn_localModel_root_potential T M C hs hT a) (hy a h) _
  · have : 𝒜.chartTarget a = ∅ := eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
    rw [this]; exact ⟨contDiffOn_empty, fun x hx => hx.elim⟩

variable {σ : BubbleTreeShape 𝒜} {as as₀ : Fin σ.numNodes → Option (Fin T.numVertices)} {θ θ₀ : σ.ParameterSpace r s}
  (hy : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ.1 a).1 ∈ 𝒜.chartTarget a) (hy₀ : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ₀.1 a).1 ∈ 𝒜.chartTarget a)
  (hco : ∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → T.evalCoordinate M C σ as θ c = T.evalCoordinate M C σ as₀ θ₀ c)
include hy hy₀

theorem isSmoothUnitaryOn_rootGaugeTransformation (a : Fin 𝒜.numCharts) : IsSmoothUnitaryOn (rootGaugeTransformation T M C θ.1 θ₀.1 a) (𝒜.chartTarget a) :=
  ⟨(isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy₀ a).contDiffOn.mul (contDiffOn_star (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy a).contDiffOn),
    fun x hx => mul_mem ((isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy₀ a).mem_unitary x hx)
      (Unitary.star_mem ((isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy a).mem_unitary x hx))⟩

include hco
theorem isIsomorphism_rootGaugeTransformation (h𝒜 : 𝒜.IsAdmissible) : IsBundleIsomorphism T.bundle.1 T.bundle.1 (rootGaugeTransformation T M C θ.1 θ₀.1) := by
  refine ⟨isSmoothUnitaryOn_rootGaugeTransformation T M C hs hT hy hy₀, fun a b x hx => ?_⟩
  have hm : MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.chartTarget b) := fun u hu => h𝒜.overlap_subset _ _ (h𝒜.transition_mem_overlap a b u hu)
  have key : ∀ {y : Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s}, (∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (y a).1 ∈ 𝒜.chartTarget a) →
      ContinuousOn (fun u => star ((T.localModel M C a none).radialGauge (y a).1 (y a).2 u) * SpinGaugeMonoid.gaugePart (T.bundle.1.liftedTransition a b) u *
        (T.localModel M C b none).radialGauge (y b).1 (y b).2 (𝒜.transition a b u)) (𝒜.overlap a b) := fun hy =>
    (((isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy a).contDiffOn.continuousOn.mono (h𝒜.overlap_subset a b)).star.mul
      (T.bundle.1.contDiffOn_liftedTransition a b).continuousOn.snd.snd).mul
      ((isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy b).contDiffOn.continuousOn.comp (h𝒜.contDiffOn_transition a b).continuousOn hm)
  have e := eq_of_integral_mul_continuousLinearMap_eq volume (h𝒜.isOpen_overlap a b) (c := fun _ => 1) continuousOn_const (key hy)
    (key hy₀) (fun φ ℓ h1 h2 => by
      simp only [one_mul]
      exact hco (.transition a b φ ℓ) ⟨h1, h2⟩) x hx one_ne_zero
  have u1 := (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy b).mem_unitary _ (hm hx)
  have u2 := (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy₀ a).mem_unitary _ (h𝒜.overlap_subset a b hx)
  have u3 := (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy₀ b).mem_unitary _ (hm hx)
  have e2 := congrArg (fun w => (T.localModel M C a none).radialGauge (θ₀.1 a).1 (θ₀.1 a).2 x * w *
    star ((T.localModel M C b none).radialGauge (θ.1 b).1 (θ.1 b).2 (𝒜.transition a b x))) e
  simp only [mul_assoc, mul_star_mul_cancel_left_of_mem_unitary u2, (Unitary.mem_iff.1 u1).2, mul_one] at e2
  simp only [rootGaugeTransformation, mul_assoc]
  exact e2

theorem potential_eq_gaugeTransform_rootGaugeTransformation {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : C.outerCutoff a x ≠ 0) :
    T.configuration.configuration.potential a x = gaugeTransform ((M T.configuration.time).frame a) (rootGaugeTransformation T M C θ.1 θ₀.1 a) (T.configuration.configuration.potential a) x := by
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hxU := mem_chartTarget_of_outerCutoff_ne_zero C hx
  have hA := contDiffOn_localModel_root_potential T M C hs hT a
  have hev : ∀ᶠ z in 𝓝 x, C.outerCutoff a z ≠ 0 := (C.contDiff_innerCutoff_outerCutoff a).2.continuous.continuousAt.eventually_ne hx
  have e := potential_eq_of_segmentParallelTransport_eq hU (hs a) hA hU (hs a) hA (S := id) (L := ContinuousLinearMap.id ℝ RealFourSpace)
    (fun _ _ _ => rfl) (h := rootGaugeTransformation T M C θ.1 θ₀.1 a) hxU hxU
    (((isSmoothUnitaryOn_rootGaugeTransformation T M C hs hT hy hy₀ a).contDiffOn.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    (hev.mono fun z hz => segmentParallelTransport_eq_of_holonomyPairing_eq (Λ := T.localModel M C a none) (Λ₀ := T.localModel M C a none) hU (hs a) hA hU (hs a) hA
      (hy a ⟨x, hxU⟩) (hy₀ a ⟨x, hxU⟩) (θ.1 a).2 (θ₀.1 a).2 continuous_id continuous_id hU (mapsTo_id _)
      (mapsTo_id _) (C.contDiff_innerCutoff_outerCutoff a).2.continuous (fun _ => rfl) (fun φ ℓ h => hco (.chartPairing a φ ℓ) h) hxU
      (mem_chartTarget_of_outerCutoff_ne_zero C hz) hx hz)
  ext1 i
  have e1 := e (((M T.configuration.time).frame a).basisVector i x)
  have e2 := sum_basisVector_smul_coordinatePotential (((M T.configuration.time).frame_isSmoothOn a).isInvertible x hxU) (T.configuration.configuration.potential a) i
  change ∑ m, _ • coordinatePotential _ _ x m = InfinitesimalGaugeAlgebra.adjointAction _ (∑ m, ((M T.configuration.time).frame a).basisVector i x m • coordinatePotential _ _ x m) - _ at e1
  rw [e2] at e1
  exact e1

theorem matterField_eq_groupAction_rootGaugeTransformation (hP : P.IsQuaternionicUnitary) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : C.outerCutoff a x ≠ 0) :
    T.configuration.configuration.matterField a x = P.groupAction (rootGaugeTransformation T M C θ.1 θ₀.1 a x) (T.configuration.configuration.matterField a x) := by
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hxU := mem_chartTarget_of_outerCutoff_ne_zero C hx
  have key : ∀ {y : Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s}, (∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (y a).1 ∈ 𝒜.chartTarget a) →
      ContinuousOn (fun u => P.groupAction (star ((T.localModel M C a none).radialGauge (y a).1 (y a).2 u)) (T.configuration.configuration.matterField a u))
        (𝒜.chartTarget a) := fun hy =>
    (hP.contDiff_groupAction.continuous.comp_continuousOn (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy a).contDiffOn.continuousOn.star).clm_apply
      (hT.isSmoothSection.1 a).continuousOn
  have e := eq_of_integral_mul_inner_eq volume hU (c := fun z => 1 * C.outerCutoff a z)
    (continuous_const.mul (C.contDiff_innerCutoff_outerCutoff a).2.continuous).continuousOn (key hy)
    (key hy₀) (fun φ v h1 _ => hco (.fieldPairing a φ v) h1) x hxU (by simpa using hx)
  have u2 := (isSmoothUnitaryOn_localModel_root_radialGauge T M C hs hT hy₀ a).mem_unitary _ hxU
  simp only [rootGaugeTransformation, hP.groupAction_mul, ContinuousLinearMap.mul_apply]
  rw [e, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, (Unitary.mem_iff.1 u2).2, hP.groupAction_one]; rfl

theorem configuration_eqOn_gauge_rootGaugeTransformation (hP : P.IsQuaternionicUnitary) (h𝒜 : 𝒜.IsAdmissible) {τ} (hG : (T.bundle.metric M T.configuration.time).GaugeActionLaws τ) :
    T.configuration.EqOnTargets (T.configuration.gaugeTransform (T.bundle.metric M) (rootGaugeTransformation T M C θ.1 θ₀.1)) := by
  have hi := isIsomorphism_rootGaugeTransformation T M C hs hT hy hy₀ hco h𝒜
  have hg := hG.isSmoothConfiguration_gaugeTransform (c := T.configuration.configuration) ⟨fun a => (hi.1 a).contDiffOn, fun a => (hi.1 a).mem_unitary, hi.2⟩ hT
  have cov : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ b, x ∈ 𝒜.overlap a b ∧ C.outerCutoff b (𝒜.transition a b x) ≠ 0 := fun a x hx => by
    obtain ⟨b, h1, h2⟩ := C.exists_mem_source_innerCutoff_pos ((𝒜.chart a).symm x)
    refine ⟨b, ⟨hx, h1⟩, ?_⟩
    have := outerCutoff_eq_one_of_innerCutoff_ne_zero C h2.ne'
    change C.outerCutoff b (𝒜.chart b ((𝒜.chart a).symm x)) ≠ 0
    rw [this]; exact one_ne_zero
  refine ⟨rfl, fun a x hx => ?_, fun a x hx => ?_, rfl, rfl⟩
  · obtain ⟨b, h1, h2⟩ := cov a x hx
    have e := potential_eq_gaugeTransform_rootGaugeTransformation T M C hs hT hy hy₀ hco h2
    refine (hT.isConnection.eq_transitionPotential a b x h1).trans ((hg.isConnection.eq_transitionPotential a b x h1).trans ?_).symm
    simp only [transitionPotential, gaugeTransform, pullbackPotential]
    rw [e]; rfl
  · obtain ⟨b, h1, h2⟩ := cov a x hx
    have e := matterField_eq_groupAction_rootGaugeTransformation T M C hs hT hy hy₀ hco hP h2
    refine (hT.isSmoothSection.2 a b x h1).trans ((hg.isSmoothSection.2 a b x h1).trans ?_).symm
    rw [e]; rfl
end

end TreeReconstruction
end MonopoleEquations
