import MonopoleEquations.GeometricFamilyAssembly.ConstantCutoffChartBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace AssemblyChartBounds
open BubbleGluing

variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem evenCoordsToComplex_re (y : RealFourSpace) : (TubeModelGeometry.evenCoordsToComplex y).re = y 0 := rfl
theorem evenCoordsToComplex_im (y : RealFourSpace) : (TubeModelGeometry.evenCoordsToComplex y).im = y 2 := rfl

theorem iteratedFDerivBoundedOn_mono {g : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn g S k K) (hK : K ≤ K') :
    IteratedFDerivBoundedOn g S k K' := fun x hx j hj => (h x hx j hj).trans hK

theorem isLocalDiffeomorphAt_chartMap_and_isOpen (𝔞 : AssemblyData c C₁ C₀ C R η) (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (hS : 𝔞.IsChartFrameSystem F) (i : ChartKind) (u : RealFourSpace)
    (hu : u ∈ 𝔞.chartDomain i) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (𝔞.chartMap i) u ∧ IsOpen (𝔞.chartDomain i) := by
  have h1 := F.isLocalDiffeomorphAt i u (by rw [hS.1]; exact hu)
  rw [hS.2.1] at h1
  have h2 := F.isOpen_domain i
  rw [hS.1] at h2
  exact ⟨h1, h2⟩

theorem hasBoundedChartAt_filling [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] (𝔞 : AssemblyData c C₁ C₀ C R η) (F : LocalFrameSystem 𝔞.filledSpace ChartKind)
    (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hS : 𝔞.IsChartFrameSystem F) (hF : 𝔞.IsGluedFunctions f τ ζ ρ) (s R' W CA CT m : ℝ)
    (hCA : 1 ≤ CA) (hCT : CA + 1 ≤ CT) (hCT' : C ≤ CT)
    (hρ01 : ∀ z, 0 ≤ TubeModelGeometry.innerCutoff z ∧ TubeModelGeometry.innerCutoff z ≤ 1) (hζ0 : ∀ z : ℂ, ‖z‖ ≤ 16 / 5 → TubeModelGeometry.outerCutoff z = 0)
    (u : RealFourSpace) (hu : u ∈ 𝔞.chartCenters .filling)
    (hq : HasBoundedChartWithMultiplicity TubeModelGeometry.branchedCoverMap {y | TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ ‖TubeModelGeometry.evenCoordsToComplex y - TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius / 10}
      (TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s)) 0 (fun a y => ![TubeModelGeometry.innerCutoff, TubeModelGeometry.outerCutoff] a (TubeModelGeometry.evenCoordsToComplex y)) True u CA
      (if 1 < ‖TubeModelGeometry.evenCoordsToComplex u‖ then 0 else CA) m) :
    HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) CT R' W 0 (𝔞.chartMap .filling u) := by
  obtain ⟨φ, e', hφ0, hφs, hφm, he', hlin, hfb, hfub, hkv, -, hΛ⟩ := hq
  have hu' : u ∈ TubeModelGeometry.adaptedFundamentalDomain 6 ∧ 0 ≤ u 2 ∧ 7 / 20 * TubeModelGeometry.invTubeRadius ≤ evenCoordsNorm u := hu
  obtain ⟨⟨-, hn6, -, -⟩, hu2, -⟩ := hu'
  have hr0 : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
  have hmaps : MapsTo φ (ball 0 1) (𝔞.chartDomain .filling) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hφm hx
    show φ x ∈ prongChartDomain ∧ TubeModelGeometry.evenCoordsToComplex (φ x) ≠ 0
    have hre := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex (φ x) - TubeModelGeometry.evenCoordsToComplex u)
    have him := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex (φ x) - TubeModelGeometry.evenCoordsToComplex u)
    have hu0 := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex u)
    have hu2' := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex u)
    simp only [Complex.sub_re, Complex.sub_im, evenCoordsToComplex_re, evenCoordsToComplex_im] at hre him hu0 hu2'
    have a1 := abs_lt.1 (lt_of_le_of_lt hre h2)
    have a2 := abs_lt.1 (lt_of_le_of_lt him h2)
    have b1 := abs_le.1 (hu0.trans hn6)
    have b2 := abs_le.1 (hu2'.trans hn6)
    rw [hr0] at a1 a2
    refine ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, by rw [hr0]; linarith, by linarith⟩, h1⟩
  have hv : ∀ x ∈ 𝔞.chartDomain .filling, f s (𝔞.chartMap .filling x) = 𝔞.collarGeometry.prongPotential s ∧ ρ (𝔞.chartMap .filling x) = TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex x) ∧
      ζ s (𝔞.chartMap .filling x) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex x) ∧ τ s (𝔞.chartMap .filling x) = 𝔞.collarGeometry.prongLevel := by
    intro x hx
    obtain ⟨h1, h2⟩ := hF.comp_chartMap_eq .filling x hx
    obtain ⟨h3, h4, h5⟩ := h2 s
    exact ⟨h3, h1, h5, h4⟩
  have huP : u ∈ 𝔞.chartDomain .filling := hφ0 ▸ hmaps zero_mem_ball_one
  have hτp := (hv u huP).2.2.2
  have htm := 𝔞.collarGeometry.startTime_zero_eq_and_le_neg_four.2
  have hAd := isAdaptedLocalIsometry_of_chartMap_comp 𝔞 F hS .filling s φ e' hφs hmaps he' (fun x hx => ⟨True, hlin x hx, fun _ => trivial⟩)
  refine ⟨𝔞.chartMap .filling ∘ φ, e', hAd, by show 𝔞.chartMap .filling (φ 0) = _; rw [hφ0], frameBoundedOn_mono hfb (by linarith),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iteratedFDerivBoundedOn_of_eq_const (g := f s ∘ (𝔞.chartMap .filling ∘ φ)) (c := 𝔞.collarGeometry.prongPotential s) (fun x hx => (hv _ (hmaps hx)).1)
      (((𝔞.collarGeometry.parameter_bounds s).2.2.2.2.1).trans hCT')
  · have h0 := iteratedFDerivBoundedOn_of_sub_const (h := fun x => TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex (φ x))) (a := TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex u)) (B := 1)
      (hΛ 0).1 (hΛ 0).2.1 (fun x _ => by
        rw [abs_le]; constructor <;> linarith [hρ01 (TubeModelGeometry.evenCoordsToComplex (φ x))])
    exact iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_congr_ball (g₁ := ρ ∘ (𝔞.chartMap .filling ∘ φ)) (fun x hx => (hv _ (hmaps hx)).2.1) h0)
      hCT
  · rw [(eventuallyEq_nhds_zero_of_eqOn_ball (g₁ := ζ s ∘ (𝔞.chartMap .filling ∘ φ)) (g₂ := fun x => TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex (φ x)))
      (fun x hx => (hv _ (hmaps hx)).2.2.1)).fderiv_eq]
    have := (hΛ 1).2.2 0 zero_mem_ball_one
    exact le_trans this (by norm_num; linarith)
  · intro hp
    have h1 : 1 < ‖TubeModelGeometry.evenCoordsToComplex u‖ := by
      by_contra hle'
      have hle := not_lt.1 hle'
      obtain ⟨hloc, hopn⟩ := isLocalDiffeomorphAt_chartMap_and_isOpen 𝔞 F hS .filling u huP
      have hN : 𝔞.chartDomain .filling ∩ {y | ‖TubeModelGeometry.evenCoordsToComplex y‖ < 2} ∈ 𝓝 u :=
        (hopn.inter (isOpen_lt (continuous_norm.comp continuous_evenCoordsToComplex) continuous_const)).mem_nhds
          ⟨huP, show ‖TubeModelGeometry.evenCoordsToComplex u‖ < 2 by linarith⟩
      exact not_mem_tsupport_of_isLocalDiffeomorphAt hloc (ζ s) hN
        (fun y hy => ((hv y hy.1).2.2.1).trans (hζ0 _ (by have := (show ‖TubeModelGeometry.evenCoordsToComplex y‖ < 2 from hy.2); linarith))) hp
    rw [if_pos h1] at hkv
    have hk2 : e'.IsApproxParallelComplexStructureAt (fun y => ((0 : RealFourSpace → ℝ) ∘ φ) y + 𝔞.collarGeometry.prongPotential s) 0 0 :=
      ((Fact.out : FrameCarryingLaws).isApproxParallelComplexStructureAt_add_const_iff e' _ _ 0 0).2 hkv
    have he : (f s ∘ (𝔞.chartMap .filling ∘ φ)) =ᶠ[𝓝 0] fun y => ((0 : RealFourSpace → ℝ) ∘ φ) y + 𝔞.collarGeometry.prongPotential s :=
      eventuallyEq_nhds_zero_of_eqOn_ball fun x hx => by simp [(hv _ (hmaps hx)).1]
    exact ((@Fact.out CurvatureConditionIsLocal _) 0 EventuallyEq.rfl he).2 hk2
  · intro h; exfalso; rw [hτp] at h; linarith
  · intro h; exfalso; rw [hτp] at h; linarith

theorem hasBoundedChartAt_centralRegion [Fact ChartFrameSystemExists] [Fact FrameCarryingLaws] (𝔞 : AssemblyData c C₁ C₀ C R η) (hUM : ModelFrameRegionProperties c 𝔞.gluingData)
    (F : LocalFrameSystem 𝔞.filledSpace ChartKind) (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) (hS : 𝔞.IsChartFrameSystem F) (hF : 𝔞.IsGluedFunctions f τ ζ ρ)
    (s R' W Cq CT m : ℝ) (hCT : Cq ≤ CT) (hCT' : C ≤ CT) {κ : Type} (Λ : κ → RealFourSpace → ℝ)
    (u : RealFourSpace) (hu : u ∈ 𝔞.chartCenters .centralRegion)
    (hq : HasBoundedChartWithMultiplicity (TubeModelGeometry.fillingChartMap (-1)) {y' | ‖TubeModelGeometry.evenCoordsToComplex y' - TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 / 10}
      (TubeModelGeometry.fillingFrame (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s)) 0 Λ False u Cq 1 m) :
    HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) CT R' W 0 (𝔞.chartMap .centralRegion u) := by
  obtain ⟨φ, e', hφ0, hφs, hφm, he', hlin, hfb, -, -, -, -⟩ := hq
  have hu' : u ∈ TubeModelGeometry.fillingFundamentalDomain ∧ ‖TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 / 2 := hu
  have hpos : 0 < TubeModelGeometry.invTubeRadius ^ 2 := by rw [show TubeModelGeometry.invTubeRadius = 1 / 1000 from rfl]; norm_num
  have hmaps : MapsTo φ (ball 0 1) (𝔞.chartDomain .centralRegion) := by
    intro x hx
    have h2 : ‖TubeModelGeometry.evenCoordsToComplex (φ x) - TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 / 10 := hφm hx
    show ‖TubeModelGeometry.evenCoordsToComplex (φ x)‖ < TubeModelGeometry.invTubeRadius ^ 2
    have := norm_sub_norm_le (TubeModelGeometry.evenCoordsToComplex (φ x)) (TubeModelGeometry.evenCoordsToComplex u)
    linarith [hu'.2]
  have hoff := ((Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hUM).2.2.2.2.1
  have hv : ∀ x ∈ 𝔞.chartDomain .centralRegion, f s (𝔞.chartMap .centralRegion x) = 𝔞.collarGeometry.prongPotential s ∧ ρ (𝔞.chartMap .centralRegion x) = 0 ∧
      ζ s (𝔞.chartMap .centralRegion x) = 0 ∧ τ s (𝔞.chartMap .centralRegion x) = 𝔞.collarGeometry.prongLevel := by
    intro x hx
    obtain ⟨h1, h2⟩ := hF.comp_chartMap_eq .centralRegion x hx
    obtain ⟨h3, h4, h5⟩ := h2 s
    exact ⟨h3, h1, h5, h4⟩
  have huC : u ∈ 𝔞.chartDomain .centralRegion := hφ0 ▸ hmaps zero_mem_ball_one
  have hτp := (hv u huC).2.2.2
  have htm := 𝔞.collarGeometry.startTime_zero_eq_and_le_neg_four.2
  have hAd := isAdaptedLocalIsometry_of_chartMap_comp 𝔞 F hS .centralRegion s φ e' hφs hmaps he'
    (fun x hx => ⟨False, hlin x hx, fun h => hoff _ (hmaps hx) h⟩)
  refine ⟨𝔞.chartMap .centralRegion ∘ φ, e', hAd, by show 𝔞.chartMap .centralRegion (φ 0) = _; rw [hφ0], frameBoundedOn_mono hfb hCT,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iteratedFDerivBoundedOn_of_eq_const (g := f s ∘ (𝔞.chartMap .centralRegion ∘ φ)) (c := 𝔞.collarGeometry.prongPotential s) (fun x hx => (hv _ (hmaps hx)).1)
      (((𝔞.collarGeometry.parameter_bounds s).2.2.2.2.1).trans hCT')
  · exact iteratedFDerivBoundedOn_of_eq_const (g := ρ ∘ (𝔞.chartMap .centralRegion ∘ φ)) (c := 0) (fun x hx => (hv _ (hmaps hx)).2.1)
      (by rw [abs_zero]; linarith [abs_nonneg (𝔞.collarGeometry.prongPotential s), (𝔞.collarGeometry.parameter_bounds s).2.2.2.2.1])
  · rw [fderiv_zero_eq_zero_of_const_on_ball (g := ζ s ∘ (𝔞.chartMap .centralRegion ∘ φ)) (c := 0) (fun x hx => (hv _ (hmaps hx)).2.2.1)]
    simp; linarith [abs_nonneg (𝔞.collarGeometry.prongPotential s), (𝔞.collarGeometry.parameter_bounds s).2.2.2.2.1]
  · intro hp
    exfalso
    obtain ⟨hloc, hopn⟩ := isLocalDiffeomorphAt_chartMap_and_isOpen 𝔞 F hS .centralRegion u huC
    exact not_mem_tsupport_of_isLocalDiffeomorphAt hloc (ζ s) (hopn.mem_nhds huC) (fun y hy => (hv y hy).2.2.1) hp
  · intro h; exfalso; rw [hτp] at h; linarith
  · intro h; exfalso; rw [hτp] at h; linarith

end AssemblyChartBounds

namespace BubbleGluing

theorem fillingCentralChartBound [Fact ChartFrameSystemExists] [Fact FrameCarryingLaws] [Fact CurvatureConditionIsLocal] [Fact TubeModelGeometry.AdaptedChartQuasiCharts] [Fact TubeModelGeometry.FillingChartQuasiCharts]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] : FillingCentralChartBound := by
  obtain ⟨⟨K, hKρ, hKζ, -, -⟩, hcut, -, -, -⟩ := (Fact.out : TubeModelGeometry.CutoffCoordinateBounds)
  obtain ⟨CA, hCA, hQA⟩ := (Fact.out : TubeModelGeometry.AdaptedChartQuasiCharts) K
  obtain ⟨Cq, hCq, hQC⟩ := (Fact.out : TubeModelGeometry.FillingChartQuasiCharts) K
  refine ⟨CA + Cq + 1, by linarith, ?_⟩
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hS _ hF s R' W i hi u hu
  obtain ⟨hl, -, hep, -, -, -⟩ := 𝔞.collarGeometry.parameter_bounds s
  have hCT' : C ≤ CA + Cq + 1 + |C| := by linarith [le_abs_self C]
  rcases hi with rfl | rfl
  · have hu' : u ∈ TubeModelGeometry.adaptedFundamentalDomain 6 ∧ 0 ≤ u 2 ∧ 7 / 20 * TubeModelGeometry.invTubeRadius ≤ evenCoordsNorm u := hu
    have hr : TubeModelGeometry.invTubeRadius / 4 ≤ ‖TubeModelGeometry.evenCoordsToComplex u‖ := by
      have : evenCoordsNorm u = ‖TubeModelGeometry.evenCoordsToComplex u‖ := rfl
      have h0 : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by rw [show TubeModelGeometry.invTubeRadius = 1 / 1000 from rfl]; norm_num
      linarith [hu'.2.2]
    have hq := hQA (-1) (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s) (Or.inr rfl) hl hep ![TubeModelGeometry.innerCutoff, TubeModelGeometry.outerCutoff]
      (fun a => by fin_cases a; exacts [hKρ, hKζ]) u hr
    exact AssemblyChartBounds.hasBoundedChartAt_filling 𝔞 F f τ ζ ρ hS hF s R' W CA _ _ hCA (by linarith [abs_nonneg C]) hCT'
      (fun z => ⟨(hcut z).2.2.1, (hcut z).2.2.2.1⟩) (fun z => (hcut z).2.2.2.2.2.2.2.2.1) u hu hq
  · have hq := hQC (-1) (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s) (Or.inr rfl) hl hep (fun a : Empty => a.elim)
      (fun a => a.elim) u
    exact AssemblyChartBounds.hasBoundedChartAt_centralRegion 𝔞 hUM F f τ ζ ρ hS hF s R' W Cq _ _ (by linarith [abs_nonneg C]) hCT' _ u hu hq

instance instFactPieceChartCompatibility [Fact ChartFrameSystemExists] [Fact FrameCarryingLaws]
    [Fact CurvatureConditionIsLocal] [Fact TubeModelGeometry.AdaptedChartQuasiCharts] [Fact TubeModelGeometry.FillingChartQuasiCharts]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] : Fact FillingCentralChartBound := ⟨fillingCentralChartBound⟩

end BubbleGluing
end MonopoleEquations
