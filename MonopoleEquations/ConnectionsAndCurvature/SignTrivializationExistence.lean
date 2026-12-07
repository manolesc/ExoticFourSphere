import MonopoleEquations.ConnectionsAndCurvature.LocalUnitSectionFrameSign
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} {π : 𝒜.LocalFamily (W →L[ℝ] W)}

structure IsSignTrivialization (κ : TransitionCocycle 𝒜 W) (π : 𝒜.LocalFamily (W →L[ℝ] W)) (O : Set X) (g : ChartBasisIndex 𝒜 W → X → ℝ) : Prop where
  continuousOn : ∀ i, ContinuousOn (g i) (nonvanishingLocus π i ∩ O)
  sq_eq_one : ∀ i, ∀ p ∈ nonvanishingLocus π i ∩ O, g i p ^ 2 = 1
  frameSign_mul_eq : ∀ i j, ∀ p ∈ nonvanishingLocus π i ∩ nonvanishingLocus π j ∩ O, frameSign κ π i j p * g j p = g i p

theorem continuous_chart_symm (T : InversionChartPair X) (c : Fin 2) : Continuous (T.chart c).symm := by
  have := (T.chart c).continuousOn_symm
  rw [T.chart_target_eq_univ c] at this
  exact continuousOn_univ.mp this

theorem exists_mem_nonvanishingLocus (H : IsLineProjectionFamily κ π) (p : X) : ∃ i, p ∈ nonvanishingLocus π i := by
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  obtain ⟨m, hm⟩ := exists_fiberBasis_apply_ne_zero H ((𝒜.chart a).map_source ha)
  exact ⟨(a, m), ha, hm⟩

theorem exists_isSignTrivialization_chart_source [Fact UnitaryCocycleIsCoboundary] (H : IsLineProjectionFamily κ π) (T : InversionChartPair X) (c : Fin 2) :
    ∃ g, IsSignTrivialization κ π (T.chart c).source g := by
  classical
  have hs := continuous_chart_symm T c
  let V : ChartBasisIndex 𝒜 W → Set RealFourSpace := fun i => (T.chart c).symm ⁻¹' nonvanishingLocus π i
  have hVo : ∀ i, IsOpen (V i) := fun i => (isOpen_nonvanishingLocus H i).preimage hs
  have hcov : ∀ y ∈ (Set.univ : Set RealFourSpace), ∃ i, y ∈ V i := fun y _ => exists_mem_nonvanishingLocus H _
  have hsm : ∀ i j, ContDiffOn ℝ ∞ (fun y => frameSign κ π i j ((T.chart c).symm y)) (V i ∩ V j) := by
    intro i j y hy
    refine (contDiffAt_of_sq_eq_one ?_ ?_).contDiffWithinAt
    · have h1 : ContinuousAt (frameSign κ π i j) ((T.chart c).symm y) :=
        (continuousOn_frameSign H i j).continuousAt (((isOpen_nonvanishingLocus H i).inter (isOpen_nonvanishingLocus H j)).mem_nhds hy)
      exact h1.comp hs.continuousAt
    · filter_upwards [((hVo i).inter (hVo j)).mem_nhds hy] with z hz
      exact (cocycle_localUnitSection_eq_frameSign_smul H hz.1 hz.2).2
  have hu : ∀ i j, ∀ y ∈ V i ∩ V j, frameSign κ π i j ((T.chart c).symm y) ∈ unitary ℝ :=
    fun i j y hy => mem_unitary_of_sq_eq_one (cocycle_localUnitSection_eq_frameSign_smul H hy.1 hy.2).2
  have hcc : ∀ i j k, ∀ y ∈ V i ∩ V j ∩ V k,
      frameSign κ π i j ((T.chart c).symm y) * frameSign κ π j k ((T.chart c).symm y) = frameSign κ π i k ((T.chart c).symm y) :=
    fun i j k y hy => frameSign_mul_frameSign H hy.1.1 hy.1.2 hy.2
  have hCT := @Fact.out UnitaryCocycleIsCoboundary _
  unfold UnitaryCocycleIsCoboundary at hCT
  obtain ⟨h, hh, hhu, hhc⟩ := hCT (R := ℝ) (ι := ChartBasisIndex 𝒜 W) (Ω := Set.univ)
    (z := 0) (V := V) (k := fun i j y => frameSign κ π i j ((T.chart c).symm y)) isOpen_univ
    (starConvex_univ 0) hVo (fun _ => Set.subset_univ _) hcov hsm hu hcc
  have hmem : ∀ i, ∀ p ∈ nonvanishingLocus π i ∩ (T.chart c).source, T.chart c p ∈ V i := by
    intro i p hp
    show (T.chart c).symm (T.chart c p) ∈ nonvanishingLocus π i
    rw [(T.chart c).left_inv hp.2]; exact hp.1
  refine ⟨fun i p => h i (T.chart c p), ⟨fun i => ?_, fun i p hp => ?_, fun i j p hp => ?_⟩⟩
  · exact (hh i).continuousOn.comp ((T.chart c).continuousOn.mono Set.inter_subset_right) (hmem i)
  · have := Unitary.mem_iff.mp (hhu i _ (hmem i p hp))
    rw [star_trivial, ← sq] at this; exact this.1
  · have := hhc i j _ ⟨hmem i p ⟨hp.1.1, hp.2⟩, hmem j p ⟨hp.1.2, hp.2⟩⟩
    simpa [(T.chart c).left_inv hp.2] using this

theorem mul_eq_mul_of_isSignTrivialization {O₀ O₁ : Set X} {g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ} (h₀ : IsSignTrivialization κ π O₀ g₀)
    (h₁ : IsSignTrivialization κ π O₁ g₁) (H : IsLineProjectionFamily κ π) {i j : ChartBasisIndex 𝒜 W} {p : X} (hp₀ : p ∈ O₀) (hp₁ : p ∈ O₁)
    (hi : p ∈ nonvanishingLocus π i) (hj : p ∈ nonvanishingLocus π j) : g₀ i p * g₁ i p = g₀ j p * g₁ j p := by
  rw [← h₀.frameSign_mul_eq i j p ⟨⟨hi, hj⟩, hp₀⟩, ← h₁.frameSign_mul_eq i j p ⟨⟨hi, hj⟩, hp₁⟩]
  have := (cocycle_localUnitSection_eq_frameSign_smul H hi hj).2
  linear_combination (g₀ j p * g₁ j p) * this

end LineBundleSignTrivialization
end MonopoleEquations
