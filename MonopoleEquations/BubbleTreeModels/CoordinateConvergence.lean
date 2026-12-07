import MonopoleEquations.BubbleTreeModels.AffineRescalingConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledLocalModelConvergence

variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Ultrafilter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem isAdmissible_of_weightDensity_ne_zero {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s}
    (h : T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) : T.IsParentCompatible σ as ∧ (∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → C.innerCutoff a (θ.1 a).1 ≠ 0) ∧
      ∀ i, (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · refine ⟨hA, fun a ha => ?_, fun i => ?_⟩
    · have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) a (Finset.mem_univ _)
      rwa [if_pos ha] at this
    · have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ _)
      exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul this))))
  · exact absurd rfl h

variable (H : TendstoBubbleTreeInAllCharts (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜)
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}
  (hθ : TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀)
include H hθ

theorem tendsto_scale_div_parentScale (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) :
    Tendsto (fun n => ((θ n).2 i).2.1 / BubbleTree.parentScale σ (θ n) i) l (𝓝 (T.scaleRatio σ as θ₀ i)) := by
  have hs : ∀ j, 0 < (θ₀.2 j).2.1 ∧ Tendsto (fun n => ((θ n).2 j).2.1 / ((as j).map fun v => lam v n).getD 1) l
      (𝓝 (θ₀.2 j).2.1) := fun j => by
    have h := hθ.2 j
    cases ho : as j with
    | none =>
      rw [ho] at h
      exact ⟨h.1, by simpa using h.2.1.snd_nhds.fst_nhds⟩
    | some v =>
      rw [ho] at h
      obtain ⟨-, h0, Y, -, h1, -⟩ := h
      exact ⟨h0, ((continuous_fst.comp continuous_snd).tendsto _).comp h1⟩
  have hp : 0 < BubbleTree.parentScale σ θ₀ i ∧ Tendsto (fun n => BubbleTree.parentScale σ (θ n) i /
      ((T.parentVertex σ as i).map fun v => lam v n).getD 1) l (𝓝 (BubbleTree.parentScale σ θ₀ i)) := by
    cases hj : σ.parent i with
    | none => simp [BubbleTree.parentScale, BubbleTree.parentVertex, hj]
    | some j => simpa [BubbleTree.parentScale, BubbleTree.parentVertex, hj] using hs j
  have hpos : ∀ (o : Option (Fin T.numVertices)) n, (o.map fun v => lam v n).getD 1 ≠ 0 := fun o n => by
    cases o with
    | none => simp
    | some v => exact (((H.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto v).1 n).ne'
  have hq := (hs i).2.div hp.2 hp.1.ne'
  have hl : Tendsto (fun n => ((as i).map fun v => lam v n).getD 1 /
      ((T.parentVertex σ as i).map fun v => lam v n).getD 1) l (𝓝 (if as i = T.parentVertex σ as i then 1 else 0)) := by
    split_ifs with he
    · rw [← he]
      simp only [div_self (hpos _ _)]
      exact tendsto_const_nhds
    · obtain ⟨c, h1, h2⟩ := (hA i).resolve_left he
      rw [h1, ← h2]
      cases hc : T.parent c with
      | none => simpa using ((H.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto c).2.1
      | some u => exact ((H.tendsto_changeCharts (σ.chartIndex i)).child_scale_and_centre c u hc).1
  convert hq.mul hl using 2 with n
  · have := hpos (as i) n
    have := hpos (T.parentVertex σ as i) n
    simp only [Pi.div_apply]
    by_cases h0 : BubbleTree.parentScale σ (θ n) i = 0
    · simp [h0]
    · field_simp
  · simp [BubbleTree.scaleRatio]

variable [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat]

omit [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] in
theorem exists_tendsto_footPoint (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) : ∃ W : ι → RealFourSpace, Tendsto W l (𝓝 (T.footPoint σ as θ₀ i)) ∧
    ∀ᶠ n in (l : Filter ι), ((θ n).2 i).1 = vertexRescalingMap 𝒟 z T lam ch zv (σ.chartIndex i) (T.parentVertex σ as i) n (W n) := by
  have h := hθ.2 i
  by_cases he : as i = T.parentVertex σ as i
  · have : T.footPoint σ as θ₀ i = (θ₀.2 i).1 := by simp [BubbleTree.footPoint, BubbleTree.neckCrossingVertex, he.symm]
    rw [this, ← he]
    cases ho : as i with
    | none =>
      rw [ho] at h
      exact ⟨_, h.2.1.fst_nhds, Eventually.of_forall fun _ => rfl⟩
    | some v =>
      rw [ho] at h
      obtain ⟨-, h0, Y, hY, h1, -⟩ := h
      exact ⟨Y, (continuous_fst.tendsto _).comp h1, hY⟩
  · obtain ⟨c, h1, h2⟩ := (hA i).resolve_left he
    have : T.footPoint σ as θ₀ i = T.attachingPointInChart (σ.chartIndex i) c := by
      simp only [BubbleTree.footPoint, BubbleTree.neckCrossingVertex, if_neg he]
      rw [h1]; rfl
    rw [this, ← h2]
    rw [h1] at h
    exact exists_tendsto_attachingPointInChart H h

theorem tendsto_positionInverse_footPoint (hs : 𝒜.HasConvexCharts) (hσ : σ.IsAdmissible) (hG : T.IsGenericParameter σ as θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0)
    (i : Fin σ.numNodes) : Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).parentInverseChart 𝒟.metric C σ (fun _ => none) (θ n) i
      ((θ n).2 i).1) l (𝓝 (T.parentInverseChart 𝒟.metric C σ as θ₀ i (T.footPoint σ as θ₀ i))) := by
  obtain ⟨hA, -, hρ⟩ := isAdmissible_of_weightDensity_ne_zero hw
  obtain ⟨W, hW, eW⟩ := exists_tendsto_footPoint H hθ hA i
  cases hj : σ.parent i with
  | none =>
    simp only [BubbleTree.parentInverseChart, BubbleTree.parentVertex, hj, Option.map_none, Option.getD_none, Option.bind_none] at eW ⊢
    exact hW.congr' (eW.mono fun n hn => hn.symm)
  | some j =>
    simp only [BubbleTree.parentInverseChart, BubbleTree.parentVertex, hj, Option.map_some, Option.getD_some, Option.bind_some] at eW ⊢
    rw [(hσ.2 i j hj).2] at eW ⊢
    obtain ⟨-, Y, -, h⟩ := localModelConvergence_of_tendstoBubbleParameters H C hs (hθ.2 j) (hρ j) (hG.2.1 j)
    exact h.tendsto_inverse_sub hW eW

omit [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] H in
theorem basePointConvergence_root (hG : T.IsGenericParameter σ as θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) {a : Fin 𝒜.numCharts} (ha : ∃ x, x ∈ 𝒜.chartTarget a) :
    BasePointConvergence l (𝒜.chartTarget a) (𝒜.chartTarget a) (T.atoms a none) (fun _ x => x) (fun n => g n a) (fun n => ((θ n).1 a).1)
      (fun n => ((θ n).1 a).2) (fun n => ((θ n).1 a).1) (θ₀.1 a).1 (θ₀.1 a).2 := by
  have hm := (mem_chartTarget_and_outerCutoff_eq_one_of_ne_zero C ((isAdmissible_of_weightDensity_ne_zero hw).2.1 a ha)).1
  refine ⟨?_, (hθ.1 a).1, ⟨hm, hG.1 a⟩, (hθ.1 a).2 hm⟩
  filter_upwards [(hθ.1 a).1 ((𝒜.chart a).open_target.mem_nhds hm)] with n hn using ⟨rfl, hn⟩

omit H hθ [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] [MeasurableSpace X] in
theorem outerCutoff_eq_zero_of_chartTarget_eq_empty {a : Fin 𝒜.numCharts} (ha : ¬ ∃ x, x ∈ 𝒜.chartTarget a) (x : RealFourSpace) : C.outerCutoff a x = 0 :=
  by_contra fun h => ha ⟨x, (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ h)⟩

theorem tendsto_coordinate_of_ne_link [Fact SegmentTransportProperties] [Fact TendstoIntegralOfContinuousConvergence] (hP : P.IsQuaternionicUnitary) (hs : 𝒜.HasConvexCharts) (hσ : σ.IsAdmissible) (hG : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (c : FrameInvariantCoordinate σ r s V) (hc : c.IsAdmissible) (hl : ∀ i φ ℓ, c ≠ .gluingPairing i φ ℓ) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).evalCoordinate 𝒟.metric C σ (fun _ => none) (θ n) c) l
      (𝓝 (T.evalCoordinate 𝒟.metric C σ as θ₀ c)) := by
  cases c with
  | chartPairing a φ ℓ =>
    by_cases ha : ∃ x, x ∈ 𝒜.chartTarget a
    · exact tendsto_holonomyPairing (localModelConvergence_root H C a hs) (basePointConvergence_root C hθ hG hw ha) (κi := id) (fun _ => continuous_id)
        continuous_id differentiable_id (fun _ => rfl)
        (fun w w₀ h => ⟨w, h, Eventually.of_forall fun _ => rfl⟩) hc ℓ
    · simp [BubbleTree.evalCoordinate, ChartPotentialData.holonomyPairing, BubbleTree.localModel, outerCutoff_eq_zero_of_chartTarget_eq_empty C ha]
  | vertexPairing i φ ℓ =>
    obtain ⟨h1, Y, h2, h3⟩ := localModelConvergence_of_tendstoBubbleParameters H C hs (hθ.2 i) ((isAdmissible_of_weightDensity_ne_zero hw).2.2 i) (hG.2.1 i)
    refine tendsto_holonomyPairing h1 h2
      (κi := fun x => ((T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).linearPart (θ₀.2 i)).inverse (x - (θ₀.2 i).1))
      (fun n => continuous_const.add (ContinuousLinearMap.continuous _))
      (continuous_const.add (ContinuousLinearMap.continuous _)) (by fun_prop) (fun x => ?_) h3.exists_tendsto_of_add_apply hc ℓ
    simp [h3.isInvertible_limit.inverse_apply_self]
  | baseCoord a j => exact ((EuclideanSpace.proj j).continuous.tendsto _).comp (hθ.1 a).1
  | transition a b φ ℓ =>
    by_cases ha : ∃ x, x ∈ 𝒜.overlap a b
    · obtain ⟨x, hx⟩ := ha
      have I := ((𝒟.metric 0).isTransition a b).isLocalIsometry
      have hk := (H.tendsto_changeCharts a).tendsto_base.tendsto_transition a b
      rw [chartTargetOver_compl_eq_chartTarget_diff_atoms H] at hk
      refine tendsto_integral_star_radialGauge_mul_radialGauge (localModelConvergence_root H C a hs) (basePointConvergence_root C hθ hG hw ⟨x, hx.1⟩) (localModelConvergence_root H C b hs)
        (basePointConvergence_root C hθ hG hw ⟨_, I.mapsTo hx⟩) I.source_smoothOn.isOpen inter_subset_left I.contDiffOn.continuousOn I.mapsTo
        (((𝒟.metric 0).isTransition b a).isLocalIsometry.contDiffOn.differentiableOn (by simp)) (fun y hy => ?_)
        (continuous_snd.snd.comp_continuousOn (B.contDiffOn_liftedTransition a b).continuousOn) (fun y hy => ?_)
        (continuous_snd.snd.comp_continuousOn (T.bundle.1.contDiffOn_liftedTransition a b).continuousOn) hk hc.1 hc.2 ℓ
      · have e := (𝒜.chart b).left_inv hy.2
        refine ⟨⟨I.mapsTo hy, ?_⟩, ?_⟩
        · simp only [mem_preimage, FiniteAtlas.transition, Function.comp_apply, e]
          exact (𝒜.chart a).map_target hy.1
        · simp only [FiniteAtlas.transition, Function.comp_apply, e]
          exact (𝒜.chart a).right_inv hy.1
      · have := B.liftedTransition_mem_unitary a b y hy
        exact ⟨congrArg (fun w => w.2.2) this.1, congrArg (fun w => w.2.2) this.2⟩
    · have : ∀ x, φ x = 0 := fun x => by_contra fun h => ha ⟨x, hc.2 (subset_tsupport _ h)⟩
      simp [BubbleTree.evalCoordinate, this]
  | fieldPairing a φ v =>
    by_cases ha : ∃ x, x ∈ 𝒜.chartTarget a
    · obtain ⟨b, hb⟩ := H.exists_eventually_matterField_bound
      have hΦ := (H.tendsto_changeCharts a).tendsto_base.tendsto_matterField a
      rw [chartTargetOver_compl_eq_chartTarget_diff_atoms H] at hΦ
      refine tendsto_sectionPairing hP (localModelConvergence_root H C a hs) (basePointConvergence_root C hθ hG hw ha) (c := b) ?_
        (H.tree_isAdmissible.isSolution.isSmoothConfiguration.isSmoothSection.1 a).continuousOn hΦ hc v
      filter_upwards [hb, H.eventually_trivialTree_isAdmissible] with n h1 h2
      exact ⟨(h2.isSolution.isSmoothConfiguration.isSmoothSection.1 a).continuousOn, h1 a⟩
    · simp [BubbleTree.evalCoordinate, ChartPotentialData.sectionPairing, BubbleTree.localModel, outerCutoff_eq_zero_of_chartTarget_eq_empty C ha]
  | scaleRatio i =>
    refine (tendsto_scale_div_parentScale H hθ (isAdmissible_of_weightDensity_ne_zero hw).1 i).congr fun n => ?_
    exact (if_pos (by unfold BubbleTree.parentVertex; cases σ.parent i <;> rfl)).symm
  | position i j =>
    refine (((EuclideanSpace.proj j).continuous.tendsto _).comp (tendsto_positionInverse_footPoint H C hθ hs hσ hG hw i)).congr
      fun n => ?_
    simp [BubbleTree.evalCoordinate, BubbleTree.footPoint, BubbleTree.neckCrossingVertex]
  | gluingPairing i φ ℓ => exact absurd rfl (hl i φ ℓ)

end RescaledLocalModelConvergence

theorem tendstoCoordinates [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] :
    TendstoCoordinates := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv H σ hσ as θ θ₀
    hθ hG hw c hc hl
  exact RescaledLocalModelConvergence.tendsto_coordinate_of_ne_link H C hθ hS.isAdmissible hS.hasConvexCharts hσ hG hw c hc hl

instance instFactCocycleConvergence
    [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] : Fact TendstoCoordinates :=
  ⟨tendstoCoordinates⟩

end MonopoleEquations
