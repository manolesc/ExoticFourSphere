import MonopoleEquations.AreaEstimates.EarlyTimeAreaBound
import MonopoleEquations.AreaEstimates.UniformAreaRegionCovering
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.EarlyTimeAreaBound
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem exists_lintegral_areaDensity_le_of_cuspDepth_le (P : LengthIndependentData) (hP : P.StandardHypotheses) (hath : TwoArtanhHalfProperties) (hlate : P.IsStationaryAfterSix)
    (hend : P.BoundedAreaTimeSix) (hN : P.InitialAreaBoundFarRe ∧ P.InitialAreaBoundNeck) (h23 : P.InitialAreaBoundCentral) (h13 : P.InitialAreaBoundDeepCusp) (b2 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B →
      ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}, P.areaDensity t τ B x ≤ ENNReal.ofReal C := by
  obtain ⟨Cc, hCc⟩ := boundedAreaEarlyTime P hP b2
  obtain ⟨Ce, hCe⟩ := hend b2
  obtain ⟨Cn, hCn⟩ := exists_lintegral_areaDensity_baseBound_le_of_neg P hP hath hN h23 h13 b2
  refine ⟨max Cc 0 + max Ce 0 + max Cn 0, by positivity, fun t τ B ht hD => ?_⟩
  have hle : ∀ a, ENNReal.ofReal a ≤ ENNReal.ofReal (max Cc 0 + max Ce 0 + max Cn 0) →
      ∀ I, I ≤ ENNReal.ofReal a → I ≤ ENNReal.ofReal (max Cc 0 + max Ce 0 + max Cn 0) :=
    fun a ha I hI => hI.trans ha
  have hc := le_max_right Cc 0; have he := le_max_right Ce 0; have hn := le_max_right Cn 0
  rcases le_or_gt 6 τ with h6 | h6
  · obtain ⟨hL, -, -⟩ := hlate t τ B h6
    have hZ : P.complexCoordinate τ B = P.complexCoordinate 6 B := congrArg HolomorphicFibreData.coord hL
    have hU : P.density t τ B = P.density t 6 B := congrArg HolomorphicFibreData.logDensity hL
    have hden : ∀ x, P.areaDensity t τ B x = P.areaDensity t 6 B x := by
      intro x; simp only [LengthIndependentData.areaDensity, hZ, hU]
    rw [lintegral_congr hden]
    refine hle Ce (ENNReal.ofReal_le_ofReal (by linarith [le_max_left Ce 0])) _ (hCe t ht B hD.1)
  have hB : B = P.baseBound := hD.2 h6
  subst hB
  rcases le_or_gt 0 τ with h0 | h0
  · exact hle Cc (ENNReal.ofReal_le_ofReal (by linarith [le_max_left Cc 0])) _ (hCc t ht τ ⟨h0, h6.le⟩)
  · exact hle Cn (ENNReal.ofReal_le_ofReal (by linarith [le_max_left Cn 0])) _ (hCn t τ ht h0)

theorem uniformCuspAreaDecay_of_initialAreaBounds (P : LengthIndependentData) (hP : P.StandardHypotheses) (hath : TwoArtanhHalfProperties) (hlate : P.IsStationaryAfterSix)
    (hcusp : P.EventualCuspAreaDecay) (hend : P.BoundedAreaTimeSix) (hN : P.InitialAreaBoundFarRe ∧ P.InitialAreaBoundNeck) (h23 : P.InitialAreaBoundCentral) (h13 : P.InitialAreaBoundDeepCusp) :
    P.UniformCuspAreaDecay := by
  obtain ⟨b2, C1, hC1⟩ := hcusp
  obtain ⟨Cl, hCl0, hCl⟩ := exists_lintegral_areaDensity_le_of_cuspDepth_le P hP hath hlate hend hN h23 h13 b2
  have hm1 := le_max_right C1 0
  have hmb := le_max_right b2 0
  have hX : 0 ≤ Cl + max C1 0 := by positivity
  refine ⟨(Cl + max C1 0) * (1 + max b2 0), fun t τ B ht hD b hb => ?_⟩
  have hb1 : 0 < 1 + b := by linarith
  by_cases hbb : b2 ≤ b
  · refine (hC1 t τ B ht hD b hbb).trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ hb1.le
    have : C1 ≤ max C1 0 := le_max_left _ _
    nlinarith
  · push_neg at hbb
    have hsub : P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x} ⊆
        (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}) ∪ (P.densityRegion t ∩ {x | b2 ≤ P.cuspDepthOfData x}) := by
      rintro x ⟨hA, -⟩
      rcases le_total (P.cuspDepthOfData x) b2 with h | h
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, h⟩
    have hb2 : 0 < b2 := by linarith
    have hfrac : C1 / (1 + b2) ≤ max C1 0 := by
      calc C1 / (1 + b2) ≤ max C1 0 / (1 + b2) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max C1 0 := div_le_self hm1 (by linarith)
    calc ∫⁻ x in P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x}, P.areaDensity t τ B x
        ≤ ∫⁻ x in (P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}) ∪ (P.densityRegion t ∩ {x | b2 ≤ P.cuspDepthOfData x}), P.areaDensity t τ B x :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b2}, P.areaDensity t τ B x) +
          ∫⁻ x in P.densityRegion t ∩ {x | b2 ≤ P.cuspDepthOfData x}, P.areaDensity t τ B x := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal Cl + ENNReal.ofReal (C1 / (1 + b2)) :=
          add_le_add (hCl t τ B ht hD) (hC1 t τ B ht hD b2 le_rfl)
      _ ≤ ENNReal.ofReal Cl + ENNReal.ofReal (max C1 0) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hfrac)
      _ = ENNReal.ofReal (Cl + max C1 0) := (ENNReal.ofReal_add hCl0 hm1).symm
      _ ≤ ENNReal.ofReal ((Cl + max C1 0) * (1 + max b2 0) / (1 + b)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ hb1, max_eq_left hb2.le]
          nlinarith

end MonopoleEquations.EarlyTimeAreaBound

namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem uniformAreaBound_of_areaEstimates [Fact LateTimeIndependence] [Fact CuspAreaEstimate] [Fact EndAreaEstimate] [Fact NeckAreaEstimates] [Fact SheetAreaEstimate]
    [Fact LatticeDiskAreaEstimate] [Fact TwoArtanhHalfProperties] : UniformAreaBound := fun P hP hE =>
  MonopoleEquations.EarlyTimeAreaBound.uniformCuspAreaDecay_of_initialAreaBounds P hP (Fact.out : TwoArtanhHalfProperties) ((Fact.out : LateTimeIndependence) P hP) ((Fact.out : CuspAreaEstimate) P hP)
    ((Fact.out : EndAreaEstimate) P hP hE) ((Fact.out : NeckAreaEstimates) P hP) ((Fact.out : SheetAreaEstimate) P hP)
    ((Fact.out : LatticeDiskAreaEstimate) P hP)

instance instFactUniformAreaBound
    [Fact LateTimeIndependence] [Fact CuspAreaEstimate] [Fact EndAreaEstimate] [Fact NeckAreaEstimates] [Fact SheetAreaEstimate]
    [Fact LatticeDiskAreaEstimate] [Fact TwoArtanhHalfProperties] : Fact UniformAreaBound := ⟨uniformAreaBound_of_areaEstimates⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
