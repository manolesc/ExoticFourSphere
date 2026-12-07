import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology Manifold
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffQualitativeConditions
open BubbleGluing

theorem map_nhds_eq_of_isLocalDiffeomorphAt {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {f : RealFourSpace → X} {u : RealFourSpace}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f u) : Filter.map f (𝓝 u) = 𝓝 (f u) := by
  obtain ⟨Φ, hu, heq⟩ := h
  have h1 := Φ.toOpenPartialHomeomorph.map_nhds_eq hu
  have h2 : f =ᶠ[𝓝 u] Φ.toOpenPartialHomeomorph :=
    Filter.eventuallyEq_of_mem (Φ.toOpenPartialHomeomorph.open_source.mem_nhds hu) heq
  rw [Filter.map_congr h2, h1, heq hu]
  rfl

theorem eventually_nhds_image_of_isLocalDiffeomorphAt {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {f : RealFourSpace → X} {u : RealFourSpace}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f u) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 u, P (f y)) :
    ∀ᶠ q in 𝓝 (f u), P q := by
  rw [← map_nhds_eq_of_isLocalDiffeomorphAt h]; exact hP

theorem continuous_evenCoordsToComplex : Continuous TubeModelGeometry.evenCoordsToComplex := by
  have h : TubeModelGeometry.evenCoordsToComplex = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by
    funext x; apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]
  rw [h]; fun_prop

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} {𝔞 : AssemblyData c C₁ C₀ C R η} {F : LocalFrameSystem 𝔞.filledSpace ChartKind}

theorem isLocalDiffeomorphAt_chartMap (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (𝔞.chartMap i) u := by
  obtain ⟨h1, h2, -⟩ := hF
  have := F.isLocalDiffeomorphAt i u (by rw [h1]; exact hu)
  rwa [h2] at this

theorem isOpen_chartDomain (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) : IsOpen (𝔞.chartDomain i) := by
  obtain ⟨h1, -, -⟩ := hF
  rw [← h1]; exact F.isOpen_domain i

theorem eventually_exists_chartMap_eq_of_eventually (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) {Q : RealFourSpace → Prop}
    (hQ : ∀ᶠ y in 𝓝 u, Q y) : ∀ᶠ q in 𝓝 (𝔞.chartMap i u), ∃ y ∈ 𝔞.chartDomain i, Q y ∧ 𝔞.chartMap i y = q :=
  eventually_nhds_image_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_chartMap hF i hu) ((hQ.and ((isOpen_chartDomain hF i).mem_nhds hu)).mono fun y hy => ⟨y, hy.2, hy.1, rfl⟩)

theorem eventually_exists_chartMap_eq (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) :
    ∀ᶠ q in 𝓝 (𝔞.chartMap i u), ∃ y ∈ 𝔞.chartDomain i, 𝔞.chartMap i y = q :=
  (eventually_exists_chartMap_eq_of_eventually hF i hu (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)).mono
    fun _ ⟨y, hy, _, hq⟩ => ⟨y, hy, hq⟩

theorem eventually_norm_evenCoordsToComplex_lt {u : RealFourSpace} {r : ℝ} (h : ‖TubeModelGeometry.evenCoordsToComplex u‖ < r) : ∀ᶠ y in 𝓝 u, ‖TubeModelGeometry.evenCoordsToComplex y‖ < r :=
  (continuous_evenCoordsToComplex.norm.tendsto u).eventually (gt_mem_nhds h)

theorem eventually_lt_norm_evenCoordsToComplex {u : RealFourSpace} {r : ℝ} (h : r < ‖TubeModelGeometry.evenCoordsToComplex u‖) : ∀ᶠ y in 𝓝 u, r < ‖TubeModelGeometry.evenCoordsToComplex y‖ :=
  (continuous_evenCoordsToComplex.norm.tendsto u).eventually (lt_mem_nhds h)

end CutoffQualitativeConditions
end MonopoleEquations

namespace MonopoleEquations
namespace CutoffQualitativeConditions
open BubbleGluing

theorem cutoffQualitativeConditions_holds [Fact ChartFrameSystemExists] [Fact TubeModelGeometry.CutoffCoordinateBounds] : CutoffQualitativeConditions := by
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF _hC hfn hz
  obtain ⟨-, hcen, hcov, -, -, hout, -⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hUM
  have hcut := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds).2.1
  have htm : 𝔞.collarGeometry.prongLevel ≤ -4 := 𝔞.collarGeometry.startTime_zero_eq_and_le_neg_four.2
  have hpt : ∀ p, ∃ i, ∃ u ∈ 𝔞.chartDomain i, 𝔞.chartMap i u = p := fun p => by
    obtain ⟨i, u, hu, rfl⟩ := hcov p
    exact ⟨i, u, hcen i hu, rfl⟩
  refine ⟨?_, ?_, fun s => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p
    obtain ⟨i, u, hu, rfl⟩ := hpt p
    rw [(hfn.comp_chartMap_eq i u hu).1]
    obtain ⟨-, -, r0, r1, -⟩ := hcut (TubeModelGeometry.evenCoordsToComplex u)
    cases i <;> simp [AssemblyData.chartWeight, r0, r1]
  · intro p hp
    by_contra hpΩ
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hp
    rcases hout p hpΩ with ⟨u, hu, rfl⟩ | ⟨u, hu, hr, rfl⟩
    · exact (eventually_exists_chartMap_eq hF .centralRegion hu).mono fun q hq' => by
        obtain ⟨y, hy, rfl⟩ := hq'
        exact (hfn.comp_chartMap_eq _ y hy).1
    · have hr' : ‖TubeModelGeometry.evenCoordsToComplex u‖ < 11 / 10 := by
        have : evenCoordsNorm u = ‖TubeModelGeometry.evenCoordsToComplex u‖ := rfl
        rw [← this]; have : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
        linarith
      exact (eventually_exists_chartMap_eq_of_eventually hF .filling hu (eventually_norm_evenCoordsToComplex_lt hr')).mono fun q ⟨y, hy, hyq, hq⟩ => by
        rw [← hq, (hfn.comp_chartMap_eq _ y hy).1]
        exact (hcut (TubeModelGeometry.evenCoordsToComplex y)).2.2.2.2.2.2.1 hyq.le
  · intro p hp
    obtain ⟨i, u, hu, rfl⟩ := hpt p
    rw [(hfn.comp_chartMap_eq i u hu).1]
    rw [((hfn.comp_chartMap_eq i u hu).2 s).2.1] at hp
    cases i <;> simp [AssemblyData.chartWeight, AssemblyData.chartLevel] at hp ⊢ <;> linarith
  · intro p
    obtain ⟨i, u, hu, rfl⟩ := hpt p
    rw [((hfn.comp_chartMap_eq i u hu).2 s).2.2]
    obtain ⟨-, -, -, -, z0, z1, -⟩ := hcut (TubeModelGeometry.evenCoordsToComplex u)
    cases i <;> simp [AssemblyData.chartCutoff, z0, z1]
    exact (𝔞.collarGeometry.parameter_bounds s).2.2.2.2.2 u hu
  · intro p hp
    obtain ⟨i, u, hu, rfl⟩ := hpt p
    cases i
    case filling =>
      by_cases h19 : 19 / 10 < ‖TubeModelGeometry.evenCoordsToComplex u‖
      · exact (eventually_exists_chartMap_eq_of_eventually hF .filling hu (eventually_lt_norm_evenCoordsToComplex h19)).mono fun q ⟨y, hy, hyq, hq⟩ => by
          rw [← hq, (hfn.comp_chartMap_eq _ y hy).1]
          exact (hcut (TubeModelGeometry.evenCoordsToComplex y)).2.2.2.2.2.2.2.1 hyq.le
      · exfalso
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hp
        have h16 : ‖TubeModelGeometry.evenCoordsToComplex u‖ < 16 / 5 := by linarith
        exact (eventually_exists_chartMap_eq_of_eventually hF .filling hu (eventually_norm_evenCoordsToComplex_lt h16)).mono fun q ⟨y, hy, hyq, hq⟩ => by
          rw [← hq, ((hfn.comp_chartMap_eq _ y hy).2 s).2.2]
          exact (hcut (TubeModelGeometry.evenCoordsToComplex y)).2.2.2.2.2.2.2.2.1 hyq.le
    case centralRegion =>
      exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hp
      exact (eventually_exists_chartMap_eq hF .centralRegion hu).mono fun q hq' => by
        obtain ⟨y, hy, rfl⟩ := hq'
        exact ((hfn.comp_chartMap_eq _ y hy).2 s).2.2
    all_goals
      refine (eventually_exists_chartMap_eq hF _ hu).mono ?_
      rintro q ⟨y, hy, rfl⟩
      exact (hfn.comp_chartMap_eq _ y hy).1
  · intro p hp
    obtain ⟨i, u, hu, rfl⟩ := hpt p
    rw [((hfn.comp_chartMap_eq i u hu).2 s).2.2]
    rw [((hfn.comp_chartMap_eq i u hu).2 s).2.1] at hp
    cases i <;> simp [AssemblyData.chartCutoff, AssemblyData.chartLevel] at hp ⊢
    · exact hz s u hu hp
    all_goals linarith

end CutoffQualitativeConditions

theorem cutoffQualitativeConditions_holds [Fact BubbleGluing.ChartFrameSystemExists] [Fact TubeModelGeometry.CutoffCoordinateBounds] : BubbleGluing.CutoffQualitativeConditions := CutoffQualitativeConditions.cutoffQualitativeConditions_holds

instance instFactCutoffQualitativeConditions [Fact BubbleGluing.ChartFrameSystemExists] [Fact TubeModelGeometry.CutoffCoordinateBounds] : Fact BubbleGluing.CutoffQualitativeConditions :=
  ⟨cutoffQualitativeConditions_holds⟩

end MonopoleEquations
