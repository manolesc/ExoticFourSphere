import MonopoleEquations.BubbleTreeModels.RegularPointChartCover
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RegularPointChartCover
open MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜}

theorem exists_chart_of_hasRegionCharts {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} (hc : HasRegionChartsWithDistBoundedJets 𝒟 p b ε)
    (B₀ : B.EquivalentOffFinite) (z₀ : StabilizedConfiguration 𝒜 r s V p.numWords) (hR : MemThickenedRegion 𝒟 p b ε B₀ z₀) (ht : z₀.time ∈ Icc (0 : ℝ) 1) (d : ℕ)
    (hd : p.finrankSpan (B₀.metric 𝒟.metric z₀.time) z₀.configuration = d) :
    p.extension.numConstraints ≤ p.numWords + d ∧ ∃ (k' : ℕ) (D : Set (StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints)))
      (z : StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → Fin k' → ThickenedTargetSpace 𝒜 V p.numWords),
    (∀ ζ ∈ D, MemThickenedRegion 𝒟 p b ε B₀ (z ζ) ∧ p.IsOrthonormalSolutionBasis (B₀.metric 𝒟.metric (z ζ).time) (z ζ).configuration (χ ζ)) ∧
    (∃ C, LipschitzOnWith C (fun ζ => ((z ζ).time, (z ζ).spinorParameter, (z ζ).curvatureParameter, fun i => (χ ζ i).2)) D) ∧
    (∀ a, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (z ζ).configuration.potential a) ∧ IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (z ζ).configuration.matterField a) ∧
      ∀ i, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) fun ζ => (χ ζ i).1 a) ∧
    ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (zn : ι → StabilizedConfiguration 𝒜 r s V p.numWords),
      (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε (Bn n) (zn n)) →
      TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (zn n).time) (fun n => (zn n).configuration) B₀ z₀.time z₀.configuration ∅ (fun _ _ _ => 1) →
      Tendsto (fun n => ((zn n).spinorParameter, (zn n).curvatureParameter)) l (𝓝 (z₀.spinorParameter, z₀.curvatureParameter)) →
      ∀ᶠ n in (l : Filter ι), ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism (Bn n).1 B₀.1 h ∧
        (z ζ).EqOnTargets ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) h) := by
  subst hd; exact hc B₀ z₀ hR ht

theorem setOf_gaugeEquivalent_mem_nhds [FiniteDimensional ℝ V] (hST : SmoothConvergenceSecondCountable) (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B}
    {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {d m : ℕ} (x : RegularPointOfFinrank 𝒟 p b ε d) (D : Set (StandardInnerSpace m)) (z : StandardInnerSpace m → StabilizedConfiguration 𝒜 r s V p.numWords)
    (hconv : ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (zn : ι → StabilizedConfiguration 𝒜 r s V p.numWords),
      (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε (Bn n) (zn n)) →
      TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (zn n).time) (fun n => (zn n).configuration) x.1.1 x.1.2.time x.1.2.configuration ∅ (fun _ _ _ => 1) →
      Tendsto (fun n => ((zn n).spinorParameter, (zn n).curvatureParameter)) l (𝓝 (x.1.2.spinorParameter, x.1.2.curvatureParameter)) →
      ∀ᶠ n in (l : Filter ι), ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism (Bn n).1 x.1.1.1 h ∧
        (z ζ).EqOnTargets ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) h)) :
    {y : RegularPointOfFinrank 𝒟 p b ε d | ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism y.1.1.1 x.1.1.1 h ∧
      (z ζ).EqOnTargets (y.1.2.gaugeTransform (y.1.1.metric 𝒟.metric) h)} ∈ @nhds _ (infInducedTopology hST 𝒟 p b ε d) x := by
  classical
  set C := {y : RegularPointOfFinrank 𝒟 p b ε d | ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism y.1.1.1 x.1.1.1 h ∧
      (z ζ).EqOnTargets (y.1.2.gaugeTransform (y.1.1.metric 𝒟.metric) h)} with hCdef
  by_contra hn
  have hne : (@nhds _ (infInducedTopology hST 𝒟 p b ε d) x ⊓ 𝓟 Cᶜ).NeBot := by
    rw [inf_principal_neBot_iff]
    intro U hU
    by_contra he
    apply hn
    refine mem_of_superset hU fun y hy => ?_
    by_contra hyC
    exact he ⟨y, hy, hyC⟩
  let u : Ultrafilter (RegularPointOfFinrank 𝒟 p b ε d) := Ultrafilter.of (@nhds _ (infInducedTopology hST 𝒟 p b ε d) x ⊓ 𝓟 Cᶜ)
  have hu : (u : Filter _) ≤ @nhds _ (infInducedTopology hST 𝒟 p b ε d) x ⊓ 𝓟 Cᶜ := Ultrafilter.of_le _
  have hx : ∀ i, (u : Filter _) ≤ @nhds _ (inducedTopologyFamily hST 𝒟 p b ε d i) x := by
    intro i
    have h1 := hu.trans inf_le_left
    rw [infInducedTopology, nhds_iInf] at h1
    exact le_iInf_iff.1 h1 i
  have hcompl : ∀ᶠ y in (u : Filter _), y ∈ Cᶜ := hu (mem_inf_of_right (mem_principal_self _))
  have h0 : Tendsto (timeAndParameters 𝒟 p b ε d) u (𝓝 (timeAndParameters 𝒟 p b ε d x)) := by
    have h1 := hx (.inl ())
    change (u : Filter _) ≤ @nhds _ (TopologicalSpace.induced (timeAndParameters 𝒟 p b ε d) inferInstance) x at h1
    rw [nhds_induced] at h1
    exact tendsto_comap_iff.1 h1
  have hA : ∀ a, TendstoSmoothLocally (u : Filter _) (𝒜.chartTarget a) (fun y => (potentialOnChart 𝒟 p b ε d a y).1) (potentialOnChart 𝒟 p b ε d a x).1 := by
    intro a
    have h1 := hx (.inr (.inl a))
    change (u : Filter _) ≤ @nhds _ (TopologicalSpace.induced (potentialOnChart 𝒟 p b ε d a) (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))) x at h1
    rw [@nhds_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))] at h1
    exact (hST _ _ (isOpen_chartTarget a)).choose_spec.2 _ _ _ _ (tendsto_comap_iff.1 h1)
  have hΦ : ∀ a, TendstoSmoothLocally (u : Filter _) (𝒜.chartTarget a) (fun y => (matterFieldOnChart 𝒟 p b ε d a y).1) (matterFieldOnChart 𝒟 p b ε d a x).1 := by
    intro a
    have h1 := hx (.inr (.inr (.inl a)))
    change (u : Filter _) ≤ @nhds _ (TopologicalSpace.induced (matterFieldOnChart 𝒟 p b ε d a) (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))) x at h1
    rw [@nhds_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))] at h1
    exact (hST _ _ (isOpen_chartTarget a)).choose_spec.2 _ _ _ _ (tendsto_comap_iff.1 h1)
  have hK : ∀ a c, TendstoSmoothLocally (u : Filter _) (𝒜.overlap a c) (fun y => (gaugeTransitionOnOverlap 𝒟 p b ε d a c y).1) (gaugeTransitionOnOverlap 𝒟 p b ε d a c x).1 := by
    intro a c
    have h1 := hx (.inr (.inr (.inr (a, c))))
    change (u : Filter _) ≤ @nhds _ (TopologicalSpace.induced (gaugeTransitionOnOverlap 𝒟 p b ε d a c) (smoothConvergenceTopology hST _ _ (isOpen_overlap a c))) x at h1
    rw [@nhds_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_overlap a c))] at h1
    exact (hST _ _ (isOpen_overlap a c)).choose_spec.2 _ _ _ _ (tendsto_comap_iff.1 h1)
  have hR : TendstoModGaugeOffFinite (u : Filter (RegularPointOfFinrank 𝒟 p b ε d)) 𝒟.metric (fun y => y.1.1) (fun y => y.1.2.time) (fun y => y.1.2.configuration) x.1.1 x.1.2.time
      x.1.2.configuration ∅ (fun _ _ _ => 1) := by
    refine ⟨(continuous_fst.tendsto _).comp h0, x.2.1.isSolution.isSmoothConfiguration, ?_, ?_, ?_, ?_⟩
    · intro a y _
      exact ⟨1, one_pos, Eventually.of_forall fun _ => ⟨contDiffOn_const, fun _ _ => one_mem _⟩⟩
    · intro a; rw [chartTargetOff_compl_empty_eq]; simp only [gaugeTransformPotential_one]; exact hA a
    · intro a; rw [chartTargetOff_compl_empty_eq]; simp only [hP.groupAction_one, one_apply_eq_self]; exact hΦ a
    · intro a c; simp only [one_mul, star_one, mul_one]
      exact smoothConvergenceOn_mono (hK a c) ((isOpen_overlap a c).inter (by rw [chartTargetOff_compl_empty_eq]; exact isOpen_chartTarget a)) inter_subset_left
  have hev := hconv (RegularPointOfFinrank 𝒟 p b ε d) u (fun y => y.1.1) (fun y => y.1.2) (Eventually.of_forall fun y => y.2.1) hR
    ((continuous_snd.tendsto _).comp h0)
  obtain ⟨y, hy1, hy2⟩ := (hev.and hcompl).exists
  exact hy2 hy1

theorem exists_countable_chart_cover [FiniteDimensional ℝ V] (hST : SmoothConvergenceSecondCountable) (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B}
    (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (hC : IsGoodThickening 𝒟 p b ε) (d : ℕ) :
    ∃ (I : Type) (_ : Countable I) (B₀ : I → B.EquivalentOffFinite) (k' : I → ℕ)
    (D : I → Set (StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints))) (z : I → StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : ∀ i, StandardInnerSpace (1 + p.numWords + d - p.extension.numConstraints) → Fin (k' i) → ThickenedTargetSpace 𝒜 V p.numWords),
    (∀ i, (∀ ζ ∈ D i, MemThickenedRegion 𝒟 p b ε (B₀ i) (z i ζ) ∧
        p.IsOrthonormalSolutionBasis ((B₀ i).metric 𝒟.metric (z i ζ).time) (z i ζ).configuration (χ i ζ)) ∧
      (∃ C, LipschitzOnWith C (fun ζ => ((z i ζ).time, (z i ζ).spinorParameter, (z i ζ).curvatureParameter, fun j => (χ i ζ j).2)) (D i)) ∧
      ∀ a, IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) (fun ζ => (z i ζ).configuration.potential a) ∧ IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) (fun ζ => (z i ζ).configuration.matterField a) ∧
        ∀ j, IteratedFDerivTwoDistBoundedOnCompacts (D i) (𝒜.chartTarget a) fun ζ => (χ i ζ j).1 a) ∧
    ∀ (B' : B.EquivalentOffFinite) (y : StabilizedConfiguration 𝒜 r s V p.numWords), MemThickenedRegion 𝒟 p b ε B' y → y.time ∈ Icc (0 : ℝ) 1 →
      p.finrankSpan (B'.metric 𝒟.metric y.time) y.configuration = d →
      p.extension.numConstraints ≤ p.numWords + d ∧ ∃ i, ∃ ζ ∈ D i, ∃ h, IsBundleIsomorphism B'.1 (B₀ i).1 h ∧ (z i ζ).EqOnTargets (y.gaugeTransform (B'.metric 𝒟.metric) h) := by
  let _ := infInducedTopology hST 𝒟 p b ε d
  have _ := secondCountableTopology_infInducedTopology hST 𝒟 p b ε d
  have hch := fun x : RegularPointOfFinrank 𝒟 p b ε d => exists_chart_of_hasRegionCharts hC.hasRegionChartsWithDistBoundedJets x.1.1 x.1.2 x.2.1 x.2.2.1 d x.2.2.2
  choose hq k' D z χ hPr hL hL2 hconv using hch
  obtain ⟨S, hSc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => setOf_gaugeEquivalent_mem_nhds hST hP x (D x) (z x) (hconv x))
  refine ⟨S, hSc.to_subtype, fun i => i.1.1.1, fun i => k' i.1, fun i => D i.1, fun i => z i.1,
    fun i => χ i.1, fun i => ⟨hPr i.1, hL i.1, hL2 i.1⟩, ?_⟩
  intro B' y hR ht hd
  refine ⟨(exists_chart_of_hasRegionCharts hC.hasRegionChartsWithDistBoundedJets B' y hR ht d hd).1, ?_⟩
  have hy : (⟨(B', y), hR, ht, hd⟩ : RegularPointOfFinrank 𝒟 p b ε d) ∈ (univ : Set (RegularPointOfFinrank 𝒟 p b ε d)) := mem_univ _
  rw [← hcov] at hy
  obtain ⟨x, hxS, hx⟩ := mem_iUnion₂.1 hy
  exact ⟨⟨x, hxS⟩, hx⟩

end MonopoleEquations.RegularPointChartCover
