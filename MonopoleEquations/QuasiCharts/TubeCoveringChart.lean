import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal Manifold
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace TubeChartBasics

theorem normalizesComplexStructure_comp {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : NormalizesComplexStructure A) (hB : NormalizesComplexStructure B) : NormalizesComplexStructure (A ∘L B) := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · left; intro v; simp [hA, hB]
  · right; intro v; simp [hA, hB]
  · right; intro v; simp [hA, hB]
  · left; intro v; simp [hA, hB, map_neg]

theorem isLocalIsometry_empty {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
    {Ω : Set X} {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : G.IsLocalIsometry Ω W ψ e O) : G.IsLocalIsometry ∅ W ψ e O :=
  ⟨h.continuousOn, h.frame_isSmoothOn, h.isLocalIsometry_chart, h.det_pos, fun b x hx => by simp at hx⟩

theorem evenCoordsToComplex_ne_zero_of_one_lt_threeHalvesRadius {x : RealFourSpace} (h : 1 < DeckPeriodicTubeSolutions.threeHalvesRadius x) : evenCoordsToComplex x ≠ 0 := by
  intro h0
  have : PlanarFieldEquations.planeComplexCoord x = 0 := h0
  simp [DeckPeriodicTubeSolutions.threeHalvesRadius, this, PlanarFieldEquations.threeHalvesPow, Complex.zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0)] at h
  linarith

end TubeChartBasics
open TubeChartBasics

theorem existsTubeCoveringChart_holds [Fact TubeCoveringProperties] [Fact SectorLiftProperties] [Fact AdaptedIsLocalIsometry] : ExistsTubeCoveringChart := by
  intro X _ _ _ _ _ ι F Ω 𝒜 B M s k l ε Rm πA πC L hR hs hk hl hε hRm hL hT
  have hC := (@Fact.out TubeCoveringProperties _) F Ω s k l ε Rm πA πC L hk hl hε hRm hL hT
  have hLi := (@Fact.out SectorLiftProperties _) k l ε hk hl hε
  have hloc : ∀ i, ∃ O, (M s).frameGeometry.IsLocalIsometry ∅ (F.domain i) (F.parametrization i) (F.frame i s) O := fun i => by
    obtain ⟨O, hO⟩ := hR.isLocalIsometry s hs i
    exact ⟨O, isLocalIsometry_empty hO⟩
  obtain ⟨O, hO⟩ := (@Fact.out AdaptedIsLocalIsometry _) F ∅ (M s).frameGeometry s hloc _ _ _ hC.1
  obtain ⟨OA, hOA⟩ := (@Fact.out AdaptedIsLocalIsometry _) F Ω (M s).frameGeometry s (hR.isLocalIsometry s hs) _ _ _ hT.adapted_isAdaptedLocalIsometry
  have key : ∀ x ∈ DeckPeriodicTubeSolutions.tube Rm, 1 < DeckPeriodicTubeSolutions.threeHalvesRadius x →
      adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x ∈ puncturedTubeDomain Rm ∧
      tubeCoveringMap k l ε πA πC =ᶠ[𝓝 x] πA ∘ adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) ∧
      tubeCoveringMap k l ε πA πC x = πA (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x) ∧
      πA (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x) ∈ Ω := by
    intro x hx h1
    have hpz := evenCoordsToComplex_ne_zero_of_one_lt_threeHalvesRadius h1
    have hsec := (hLi.2.1 x hpz).1
    obtain ⟨hdom, hev, hnorm, -⟩ := hC.2.2.1 _ x ⟨hx, hsec⟩
    refine ⟨hdom, hev, hev.eq_of_nhds, hT.adapted_mem_of_one_lt_norm _ hdom ?_⟩
    rw [hnorm (by linarith)]; exact h1
  refine ⟨⟨tubeCoveringMap k l ε πA πC, O, hO.continuousOn, hO.isLocalIsometry_chart, hO.det_pos, hC.2.1, ?_, ?_⟩, rfl⟩
  · intro x hx h1
    obtain ⟨-, -, he, hΩ⟩ := key x hx h1
    rw [he]; exact hΩ
  · intro b x ⟨hx, hsrc⟩ h1
    obtain ⟨hdom, hev, he, hΩ⟩ := key x hx h1
    have hpz := evenCoordsToComplex_ne_zero_of_one_lt_threeHalvesRadius h1
    have hsec := (hLi.2.1 x hpz).1
    have hL := (hLi.1 (Complex.arg (evenCoordsToComplex x))).2 x hsec
    set y := adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x with hy
    have hsrc' : πA y ∈ (𝒜.chart b).source := by rw [← he]; exact hsrc
    have hN := hOA.normalizesComplexStructure b y ⟨hdom, hsrc', hΩ⟩
    have hIA := hOA.isLocalIsometry_chart b
    have hI := hO.isLocalIsometry_chart b
    have hdL : DifferentiableAt ℝ (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x))) x :=
      (hL.1.self_of_nhds).differentiableAt (by simp)
    have hdA : DifferentiableAt ℝ (𝒜.chart b ∘ πA) y := hIA.source_smoothOn.differentiableAt hIA.contDiffOn ⟨hdom, hsrc'⟩
    have hev' : (𝒜.chart b ∘ tubeCoveringMap k l ε πA πC) =ᶠ[𝓝 x] (𝒜.chart b ∘ πA) ∘ adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) :=
      hev.fun_comp _
    have hfd : fderiv ℝ (𝒜.chart b ∘ tubeCoveringMap k l ε πA πC) x =
        (fderiv ℝ (𝒜.chart b ∘ πA) y).comp (fderiv ℝ (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x))) x) := by
      rw [hev'.fderiv_eq, fderiv_comp x hdA hdL]
    have hp : 𝒜.chart b (tubeCoveringMap k l ε πA πC x) ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hsrc
    have heb := (M s).frame_isSmoothOn b
    have hEq : O b x = OA b y ∘L frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x))) x := by
      ext1 v
      have h1 := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) (hI.fderiv_comp_frame_eq x ⟨hx, hsrc⟩)
      have h2 := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε)
        (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x))) x v)) (hIA.fderiv_comp_frame_eq y ⟨hdom, hsrc'⟩)
      have h3 : ∀ w, adaptedFrame k l ε y ((adaptedFrame k l ε).coframe (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x) w) = w :=
        fun w => hOA.frame_isSmoothOn.frame_apply_coframe hdom w
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at h1 h2
      rw [h3, ← he] at h2
      rw [hfd, ContinuousLinearMap.comp_apply] at h1
      rw [ContinuousLinearMap.comp_apply]
      calc O b x v = ((M s).frame b).coframe (𝒜.chart b (tubeCoveringMap k l ε πA πC x))
            ((M s).frame b (𝒜.chart b (tubeCoveringMap k l ε πA πC x)) (O b x v)) := (heb.coframe_apply_frame hp _).symm
        _ = ((M s).frame b).coframe (𝒜.chart b (tubeCoveringMap k l ε πA πC x)) ((M s).frame b (𝒜.chart b (tubeCoveringMap k l ε πA πC x))
            (OA b y (frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x))) x v))) :=
          congrArg (((M s).frame b).coframe (𝒜.chart b (tubeCoveringMap k l ε πA πC x))) (h1.symm.trans h2)
        _ = _ := heb.coframe_apply_frame hp _
    rw [hEq, ContinuousLinearMap.comp_assoc]
    exact normalizesComplexStructure_comp hN hL.2.2.2.2

instance instFactExistsTubeCoveringChart [Fact TubeCoveringProperties] [Fact SectorLiftProperties] [Fact AdaptedIsLocalIsometry] :
    Fact ExistsTubeCoveringChart := ⟨existsTubeCoveringChart_holds⟩

end TubeModelGeometry
end MonopoleEquations
