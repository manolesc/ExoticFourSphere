import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLinearity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sum_smul_sum_smul_eq_sum_sum_mul_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} (a : Fin k → ℝ) (g : Fin k → Fin k → ℝ)
    (x : Fin k → M) : ∑ i, a i • ∑ j, g i j • x j = ∑ j, (∑ i, a i * g i j) • x j := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem snd_fst_finset_sum {ι A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] (s : Finset ι)
    (f : ι → A × B × C) : (∑ i ∈ s, f i).2.1 = ∑ i ∈ s, (f i).2.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem snd_snd_finset_sum {ι A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] (s : Finset ι)
    (f : ι → A × B × C) : (∑ i ∈ s, f i).2.2 = ∑ i ∈ s, (f i).2.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem fst_finset_sum {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (s : Finset ι)
    (f : ι → A × B) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

def cotangentTensorMapCLM (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (CotangentTensor W →L[ℝ] CotangentTensor W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun O => pullbackTensorMap O (ContinuousLinearMap.id ℝ W)
      map_add' := fun O O' => ContinuousLinearMap.ext fun w => PiLp.ext fun i => by
        simp [pullbackTensorMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c O => ContinuousLinearMap.ext fun w => PiLp.ext fun i => by
        simp [pullbackTensorMap, Finset.smul_sum, smul_smul] }

theorem contDiffOn_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro x hx
  obtain ⟨E, hE⟩ := he.isInvertible x hx
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e x) := hE ▸ contDiffAt_map_inverse E
  exact (h1.comp x ((he.contDiffOn x hx).contDiffAt (he.isOpen.mem_nhds hx))).contDiffWithinAt

theorem contDiffOn_flatPotential {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  have : coordinatePotential e A = fun x => cotangentTensorMapCLM (InfinitesimalGaugeAlgebra r s) (e.coframe x) (A x) := rfl
  rw [this]
  exact ((cotangentTensorMapCLM _).contDiff.comp_contDiffOn (contDiffOn_coframe he)).clm_apply hA

theorem continuousAt_segmentParallelTransport [Fact SegmentTransportProperties] {U : Set RealFourSpace} {A : GaugePotential r s} (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) {y w : RealFourSpace} (hy : y ∈ U) (hw : w ∈ U) :
    ContinuousAt (fun u => segmentParallelTransport A y u) w := by
  have h := ((Fact.out : SegmentTransportProperties) r s U A hU hc hA).2.1
  have h2 : ContinuousAt (fun q : RealFourSpace × RealFourSpace => segmentParallelTransport A q.1 q.2) (y, w) :=
    h.continuousOn.continuousAt ((hU.prod hU).mem_nhds ⟨hy, hw⟩)
  exact h2.comp (f := fun u => (y, u)) (continuousAt_const.prodMk continuousAt_id)

theorem continuous_cutoff_mul_inner_groupAction_transport [Fact SegmentTransportProperties] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace} (hU : IsOpen U)
    (hc : Convex ℝ U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) {ρt : RealFourSpace → ℝ} (hrt : Continuous ρt)
    (hsupp : tsupport ρt ⊆ U) {u : RealFourSpace → V} (hu : ContinuousOn u U) {y : RealFourSpace} (hy : ∀ w ∈ U, y ∈ U)
    (g : GaugeGroup r s) (v : V) :
    Continuous fun w => ρt w * ⟪v, P.groupAction (star (segmentParallelTransport A y w * g.1)) (u w)⟫ := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w ∈ U
  · have h1 := continuousAt_segmentParallelTransport hU hc hA (hy w hw) hw
    have h2 : ContinuousAt (fun w => P.groupAction (star (segmentParallelTransport A y w * g.1))) w :=
      hP.contDiff_groupAction.continuous.continuousAt.comp
        (continuous_star.continuousAt.comp (h1.mul continuousAt_const))
    exact hrt.continuousAt.mul (continuousAt_const.inner (h2.clm_apply (hu.continuousAt (hU.mem_nhds hw))))
  · have h0 : ρt =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hsupp h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with w' hw'
    simp [show ρt w' = 0 from hw']

theorem integrable_test_mul_sampleIntegrand {k' : ℕ} (Λ : ChartPotentialData r s V k') (P : QuaternionicRepresentation r s V) (y : RealFourSpace) (g : GaugeGroup r s) (κ : RealFourSpace → RealFourSpace)
    (c : ℝ) (u : RealFourSpace → V) (φ : RealFourSpace → ℝ) (v : V) (hφ : IsSmoothTestFunction φ) (hκ : Continuous κ)
    (hG : Continuous fun w => Λ.outerCutoff w * ⟪v, P.groupAction (star (segmentParallelTransport Λ.potential y w * g.1)) (u w)⟫) :
    Integrable fun z => φ z * (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫) := by
  have h2 : Continuous fun z => c * (Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (segmentParallelTransport Λ.potential y (κ z) * g.1)) (u (κ z))⟫) :=
    continuous_const.mul (hG.comp hκ)
  have h : Continuous fun z => c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫ :=
    h2.congr fun z => by simp only [ChartPotentialData.radialGauge]; ring
  exact (hφ.1.continuous.mul h).integrable_of_hasCompactSupport hφ.2.mul_right

theorem sample_sum_smul {k' k : ℕ} (Λ : ChartPotentialData r s V k') (P : QuaternionicRepresentation r s V) (y : RealFourSpace) (g : GaugeGroup r s) (κ : RealFourSpace → RealFourSpace)
    (c : ℝ) (u : Fin k → RealFourSpace → V) (a : Fin k → ℝ) (φ : RealFourSpace → ℝ) (v : V)
    (hi : ∀ b, Integrable fun z =>
      φ z * (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u b (κ z))⟫)) :
    Λ.sectionPairing P y g κ c (fun x => ∑ b, a b • u b x) φ v = ∑ b, a b * Λ.sectionPairing P y g κ c (u b) φ v := by
  have h : ∀ z, φ z * (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (∑ b, a b • u b (κ z))⟫) =
      ∑ b, a b * (φ z * (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u b (κ z))⟫)) := by
    intro z
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp only [ChartPotentialData.sectionPairing, h]
  rw [integral_finsetSum _ fun b _ => (hi b).const_mul (a b)]
  simp only [integral_const_mul]

theorem mem_chartTarget_of_innerCutoff_ne_zero {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (C : ChartCutoffs 𝒜)
    {a : Fin 𝒜.numCharts} {y : RealFourSpace} (h : C.innerCutoff a y ≠ 0) : y ∈ 𝒜.chartTarget a := by
  have hy : y ∈ tsupport (C.innerCutoff a) := subset_tsupport _ h
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y hy
  exact (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero))

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}

theorem innerCutoff_ne_zero_of_weightDensity_ne_zero (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (ε₀ : ℝ) (hw : T.weightDensity M C σ as θ ε₀ ≠ 0) :
    (∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → C.innerCutoff a (θ.1 a).1 ≠ 0) ∧
      ∀ i, (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at hw
  split_ifs at hw with hA
  · have h1 := left_ne_zero_of_mul hw
    have h2 := right_ne_zero_of_mul hw
    refine ⟨fun a ha => ?_, fun i => ?_⟩
    · have := Finset.prod_ne_zero_iff.1 h1 a (Finset.mem_univ a)
      simpa [ha] using this
    · have := Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
      simp only at this
      exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul this))))
  · exact absurd rfl hw

variable [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}

theorem evalSampleFunctional_reframe_eq_sum [Fact SegmentTransportProperties] (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {k : ℕ} (T : BubbleTree B p.numWords k)
    (hT : T.IsAdmissible 𝒟 ε₀) (g : StandardInnerSpaceEnd k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (hw : T.weightDensity M C σ as θ ε₀ ≠ 0) (j : Fin k)
    (c : LinearCoordinate σ V p.numWords) (hc : c.IsAdmissible) :
    (T.changeFrame g).evalSampleFunctional M C σ as θ j c = ∑ b, g.entry j b * T.evalSampleFunctional M C σ as θ b c := by
  obtain ⟨hroot, hnode⟩ := innerCutoff_ne_zero_of_weightDensity_ne_zero T M C σ as θ ε₀ hw
  have hA : ∀ a, ContDiffOn ℝ ∞ (coordinatePotential ((M T.configuration.time).frame a) (T.configuration.configuration.potential a)) (𝒜.chartTarget a) := fun a =>
    contDiffOn_flatPotential ((M T.configuration.time).frame_isSmoothOn a) (hT.isSolution.isSmoothConfiguration.isConnection.smooth a)
  have hχ0 : ∀ b a, ContinuousOn ((T.baseComponent b).1 a) (𝒜.chartTarget a) := fun b a =>
    ((hT.component_mem b).1.1.1.1 a).continuousOn
  cases c with
  | fstCoord m => simp [BubbleTree.evalSampleFunctional, BubbleTree.changeFrame, snd_fst_finset_sum]
  | sndCoord m => simp [BubbleTree.evalSampleFunctional, BubbleTree.changeFrame, snd_snd_finset_sum]
  | chartPairing a φ v =>
    have hχ : ((T.changeFrame g).localModel M C a none).localSections j = fun x => ∑ b, g.entry j b • (T.localModel M C a none).localSections b x := by
      funext x; simp [BubbleTree.localModel, BubbleTree.changeFrame, Prod.fst_sum, Finset.sum_apply]
    show ((T.changeFrame g).localModel M C a none).sectionPairing P (θ.1 a).1 (θ.1 a).2 id 1
        (((T.changeFrame g).localModel M C a none).localSections j) φ v = _
    rw [hχ]
    refine sample_sum_smul (T.localModel M C a none) P _ _ id 1 _ _ φ v fun b => ?_
    refine integrable_test_mul_sampleIntegrand _ P _ _ id 1 _ φ v hc continuous_id ?_
    exact continuous_cutoff_mul_inner_groupAction_transport hP (𝒜.chart a).open_target (hst a) (hA a) (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).2 (hχ0 b a)
      (fun w hw => mem_chartTarget_of_innerCutoff_ne_zero C (hroot a ⟨w, hw⟩)) _ v
  | vertexPairing i φ v =>
    have hρ := hnode i
    show ((T.changeFrame g).localModel M C (σ.chartIndex i) (as i)).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        (((T.changeFrame g).localModel M C (σ.chartIndex i) (as i)).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
        (((T.changeFrame g).localModel M C (σ.chartIndex i) (as i)).localSections j) φ v = ∑ b, g.entry j b *
      ((T.localModel M C (σ.chartIndex i) (as i)).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        ((T.localModel M C (σ.chartIndex i) (as i)).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
        ((T.localModel M C (σ.chartIndex i) (as i)).localSections b) φ v)
    generalize as i = o at hρ ⊢
    have hκ : ∀ o', Continuous ((T.localModel M C (σ.chartIndex i) o').affineChart (θ.2 i)) := fun o' =>
      continuous_const.add (ContinuousLinearMap.continuous _)
    cases o with
    | none =>
      have hχ : ((T.changeFrame g).localModel M C (σ.chartIndex i) none).localSections j =
          fun x => ∑ b, g.entry j b • (T.localModel M C (σ.chartIndex i) none).localSections b x := by
        funext x; simp [BubbleTree.localModel, BubbleTree.changeFrame, Prod.fst_sum, Finset.sum_apply]
      refine Eq.trans (congrArg (fun u => (T.localModel M C (σ.chartIndex i) none).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        ((T.localModel M C (σ.chartIndex i) none).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2) u φ v) hχ) ?_
      refine sample_sum_smul (T.localModel M C (σ.chartIndex i) none) P _ _ _ _ _ _ φ v fun b => ?_
      refine integrable_test_mul_sampleIntegrand _ P _ _ _ _ _ φ v hc (hκ none) ?_
      exact continuous_cutoff_mul_inner_groupAction_transport hP (𝒜.chart _).open_target (hst _) (hA _) (C.contDiff_innerCutoff_outerCutoff _).2.continuous (C.hasCompactSupport_outerCutoff _).2
        (hχ0 b _) (fun _ _ => mem_chartTarget_of_innerCutoff_ne_zero C hρ) _ v
    | some w =>
      have hχ : ((T.changeFrame g).localModel M C (σ.chartIndex i) (some w)).localSections j =
          fun x => ∑ b, g.entry j b • (T.localModel M C (σ.chartIndex i) (some w)).localSections b x := by
        funext x; simp [BubbleTree.localModel, BubbleTree.changeFrame, Finset.sum_apply, map_sum, map_smul]; rfl
      refine Eq.trans (congrArg (fun u => (T.localModel M C (σ.chartIndex i) (some w)).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        ((T.localModel M C (σ.chartIndex i) (some w)).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2) u φ v) hχ) ?_
      refine sample_sum_smul (T.localModel M C (σ.chartIndex i) (some w)) P _ _ _ _ _ _ φ v fun b => ?_
      refine integrable_test_mul_sampleIntegrand _ P _ _ _ _ _ φ v hc (hκ (some w)) ?_
      exact continuous_cutoff_mul_inner_groupAction_transport (U := univ) hP isOpen_univ convex_univ (hT.bubble_isInstanton w).contDiff_potential.contDiffOn continuous_const
        (subset_univ _) ((P.quaternionMul _).continuous.comp ((hT.component_mem b).2 w).1.continuous).continuousOn
        (fun _ _ => mem_univ _) _ v

end

end FrameChangeLinearity
end MonopoleEquations
