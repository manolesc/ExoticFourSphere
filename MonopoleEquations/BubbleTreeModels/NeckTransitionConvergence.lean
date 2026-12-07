import MonopoleEquations.BubbleTreeModels.NeckTransitionLimitWithoutParent
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}

def NeckTransitionConvergesOnAnnulus (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B) (C : ChartCutoffs 𝒜) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (T : BubbleTree B p.numWords k) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices))
    (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s) (i : Fin σ.numNodes) : Prop :=
  ∃ G, IsOpenConull G ∧ ContinuousOn (fun u => T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u) (annulus 0 1 2 ∩ G) ∧
    ∀ (zs : ι → RealFourSpace) (z₀ : RealFourSpace), z₀ ∈ annulus 0 1 2 → z₀ ∈ G → (∀ n, zs n ∈ annulus 0 1 2) →
      Tendsto zs (l : Filter ι) (𝓝 z₀) →
      Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i (zs n))
        (l : Filter ι) (𝓝 (T.neckGaugeTransition 𝒟.metric C σ as θ₀ i z₀))

variable [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat]

theorem eventually_continuous_and_norm_le_one_neckGaugeTransition (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0)
    (i : Fin σ.numNodes) : ∀ᶠ n in (l : Filter ι),
      Continuous ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i) ∧
      ∀ u, ‖(BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i u‖ ≤ 1 := by
  obtain ⟨q, hq, hqt⟩ := exists_tendsto_node_basePoint hAll hΘ hw i
  obtain ⟨q', hq', hqt'⟩ := exists_tendsto_parentBasePoint hAll hσ hΘ hw i
  have hU := (𝒜.chart (σ.chartIndex i)).open_target
  filter_upwards [hqt (hU.mem_nhds (mem_chartTarget_and_eventually_outerCutoff_eq_one hq).1), hqt' (hU.mem_nhds (mem_chartTarget_and_eventually_outerCutoff_eq_one hq').1),
    eventually_contDiffOn_coordinatePotential hAll (σ.chartIndex i)] with n hy hpy hA
  have H := continuous_linkAtPoint_and_norm_le hU (hst _) hA (C.contDiff_innerCutoff_outerCutoff _).2.continuous (C.hasCompactSupport_outerCutoff _).2 (fun x => ⟨(C.cutoffs_nonneg_le_one _ x).2.2.1,
    (C.cutoffs_nonneg_le_one _ x).2.2.2⟩) hy hpy ((θ n).2 i).2.2.2.2 (BubbleTree.parentFrame σ (θ n) i).2
  have e := neckGaugeTransition_of_crossing_eq_none (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C σ (fun _ => none) (θ n) i (neckCrossingVertex_none _ _ i)
  refine ⟨?_, fun u => ?_⟩
  · rw [funext e]
    exact H.1.comp (by fun_prop)
  · rw [e, linkAtScaledPoint_eq]
    refine (H.2 _).trans ?_
    have hb := C.cutoffs_nonneg_le_one (σ.chartIndex i)
    rw [abs_of_nonneg (hb _).2.2.1]; exact (hb _).2.2.2

theorem neckTransitionConvergesOnAnnulus_of_eq_none (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) (h1 : as i = none) (h2 : T.parentVertex σ as i = none) :
    NeckTransitionConvergesOnAnnulus hB 𝒟 C l z χ T σ as θ θ₀ i :=
  exists_isOpenConull_tendsto_neckGaugeTransition_of_none hAll hst hσ hΘ hGd hw i h1 h2

theorem neckTransitionConvergesOnAnnulus_of_eq_parentVertex (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) {v : Fin T.numVertices} (h1 : as i = some v)
    (h2 : T.parentVertex σ as i = some v) : NeckTransitionConvergesOnAnnulus hB 𝒟 C l z χ T σ as θ θ₀ i :=
  exists_isOpenConull_tendsto_neckGaugeTransition_of_some hAll hst hσ hΘ hGd hw i h1 h2

theorem neckTransitionConvergesOnAnnulus_of_root [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) {c : Fin T.numVertices} (h1 : as i = some c)
    (h2 : T.parentVertex σ as i = none) (h3 : T.parent c = none) : NeckTransitionConvergesOnAnnulus hB 𝒟 C l z χ T σ as θ θ₀ i :=
  exists_isOpenConull_tendsto_neckGaugeTransition_of_parent_eq_none hP hAll hst hσ hΘ hGd hw i h1 h2 h3

theorem neckTransitionConvergesOnAnnulus_of_parent_eq_parentVertex [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) {c u : Fin T.numVertices} (h1 : as i = some c)
    (h2 : T.parentVertex σ as i = some u) (h3 : T.parent c = some u) : NeckTransitionConvergesOnAnnulus hB 𝒟 C l z χ T σ as θ θ₀ i :=
  exists_isOpenConull_tendsto_neckGaugeTransition_of_parent_eq_some hP hAll hst hσ hΘ hGd hw i h1 h2 h3

theorem neckTransitionConvergesOnAnnulus [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) : NeckTransitionConvergesOnAnnulus hB 𝒟 C l z χ T σ as θ θ₀ i := by
  rcases hc : T.neckCrossingVertex σ as i with _ | c
  · have he : as i = T.parentVertex σ as i := by
      unfold BubbleTree.neckCrossingVertex at hc
      split_ifs at hc with h
      · exact h
      · rcases (isAdmissible_of_weightDensity_ne_zero hw) i with h' | ⟨c', hc', _⟩
        · exact h'
        · rw [hc] at hc'; cases hc'
    rcases hv : as i with _ | v
    · exact neckTransitionConvergesOnAnnulus_of_eq_none hAll hst hσ hΘ hGd hw i hv (he ▸ hv)
    · exact neckTransitionConvergesOnAnnulus_of_eq_parentVertex hAll hst hσ hΘ hGd hw i hv (he ▸ hv)
  · have he : as i ≠ T.parentVertex σ as i ∧ as i = some c := by
      unfold BubbleTree.neckCrossingVertex at hc; split_ifs at hc with h; exact ⟨h, hc⟩
    rcases (isAdmissible_of_weightDensity_ne_zero hw) i with h | ⟨c', hc', hp⟩
    · exact absurd h he.1
    · rw [he.2] at hc'; cases hc'
      rcases hu : T.parentVertex σ as i with _ | u
      · exact neckTransitionConvergesOnAnnulus_of_root hP hAll hst hσ hΘ hGd hw i he.2 hu (hp.trans hu)
      · exact neckTransitionConvergesOnAnnulus_of_parent_eq_parentVertex hP hAll hst hσ hΘ hGd hw i he.2 hu (hp.trans hu)
end

end NeckTransitionConvergence

open NeckTransitionConvergence in
theorem tendstoLinkCoordinates [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover]
    [Fact BlowUpFrameTendstoFlat] : TendstoLinkCoordinates := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ε₀ k C ι l z χ T S g m lam ch zv gv hAll
    σ hσ as θ θ₀ hΘ hGd hw i φ ℓ hok
  obtain ⟨G, hG, hcont, hconv⟩ := neckTransitionConvergesOnAnnulus hSet.isAdmissible hAll hSet.hasConvexCharts hσ hΘ hGd hw i
  have hK : tsupport φ ⊆ annulus 0 1 2 := hok.2
  have hℓ : ∀ a : GaugeAmbientAlgebra r s, |ℓ a| ≤ ‖ℓ‖ * ‖a‖ := fun a => by
    simpa [Real.norm_eq_abs] using ℓ.le_opNorm a
  show Tendsto (fun n => ∫ u, φ u * ℓ ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i u))
    (l : Filter ι) (𝓝 (∫ u, φ u * ℓ (T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u)))
  refine tendsto_integral_mul_of_isOpenConull l hok.1.1.continuous hok.1.2 hG (C := ‖ℓ‖) ?_ ?_ ?_
  · exact (ℓ.continuous.comp_continuousOn hcont).mono (inter_subset_inter_left _ hK)
  · filter_upwards [eventually_continuous_and_norm_le_one_neckGaugeTransition hAll hSet.hasConvexCharts hσ hΘ hw i] with n hn
    exact ⟨ℓ.continuous.comp hn.1, fun u => (hℓ _).trans (by
      nlinarith [hn.2 u, norm_nonneg ℓ, norm_nonneg ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ
        (fun _ => none) (θ n) i u)])⟩
  · intro zs z₀ h1 h2 h3 h4
    exact (ℓ.continuous.tendsto _).comp (hconv zs z₀ (hK h1) h2 (fun n => hK (h3 n)) h4)

instance instFactNeckTransitionConvergence
    [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover]
    [Fact BlowUpFrameTendstoFlat] : Fact TendstoLinkCoordinates := ⟨tendstoLinkCoordinates⟩

end MonopoleEquations
