import MonopoleEquations.GeometricFamilyAssembly.GeometricFamilyConstants
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GeometricFamilyAssembly
open BubbleGluing

theorem exists_geometricFamily_with_tubeData [Fact ChartFrameSystemExists] [Fact SameImageCriteria] [Fact GluedFunctionsExist] [Fact CutoffQualitativeConditions] [Fact PieceChartBounds] [Fact QuantitativeControlForAllTimes]
    [Fact HasThinTubeEndOfCollarEnd] [Fact VolumeLowerBoundOfMultiplicity] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact AdmissibleMetricPathRealizable] [Fact QuantitativeControlOfChartsAtTime] [Fact SignReversingLineFamilyOfChartLevel]
    {c : ConstantChoice} {C₁ C₀ C R η θ : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η) [MeasurableSpace 𝔞.filledSpace] [BorelSpace 𝔞.filledSpace]
    (hUM : ModelFrameRegionProperties c 𝔞.gluingData) (hUK : ContDiffOn ℝ ∞ (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' 𝔞.gluingData.endDomain)) (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C) (hA : 1 ≤ c.lengthOffset) (hL : 1 ≤ 𝔞.gluingData.depth)
    (hC₀ : C₀ = 1600 * C₁ * c.lengthOffset ^ 6 + admissibilityConstant) (hR : 10 ≤ R) (hη : 0 < η) (hθ : 0 < θ)
    (E : CollarEndChart 𝔞.collarGeometry (θ / 20)) (u₀ : ComplexTwoSpace) (hu₀ : u₀ ∈ 𝔞.gluingData.middlePieceAwayFromCorners ∩ modelFrameRegion c 𝔞.gluingData (3 / 2) (9 / 20))
    (C'' : ℝ) (h1 : 1 ≤ C'') (h2 : 3 * C₁ + C + admissibilityConstant ≤ C'')
    (h3 : 1 / volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))) ≤ C'')
    (K₀ K : Set RealFourSpace) (hK : IsCompact K) (hK₀ : K₀ ⊆ K)
    (hLoop : ∀ (ι : Type) (F : LocalFrameSystem 𝔞.filledSpace ι) (Ω : Set 𝔞.filledSpace) (ζ : 𝔞.filledSpace → ℝ) (p : ComplexTwoSpace → 𝔞.filledSpace), F.IsCompatible Ω →
      F.IsAdaptedLocalIsometry Ω 0 (realFourSpaceToComplexPair ⁻¹' modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) (p ∘ realFourSpaceToComplexPair) 𝔞.frame →
      (∀ u ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5), p u ∈ Ω ∧ ζ (p u) = 1 ∧ ∀ u' ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5),
        (p u = p u' ↔ ∃ b, 𝔞.gluingData.RelAfterSectors ((.middle, true), u) ((.middle, b), u'))) →
      Nonempty (LocalOrientationReversingLoop F Ω 0 ζ K₀ K (2 * C'' ^ 2) 𝔞.gluingData.depth⁻¹)) :
    ∃ (𝒜 : FiniteAtlas 𝔞.filledSpace) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ℝ → ConformalStructureData B) (Ω : Set 𝔞.filledSpace),
      𝒜.HasConvexCharts ∧ ControlledStructureFamily S Ω (2 * C'' ^ 2) R η ∧
      (∃ ζ W' ε v l, (S 0).QuantitativeControl Ω univ ζ (2 * C'' ^ 2) R W' ε v ∧ 0 ≤ ε ∧ 0 < l ∧ l ≤ 1 ∧
        ε + v ≤ η * l ∧ Nonempty ((S 0).metric.SignReversingLineFamily Ω ζ K₀ K (2 * C'' ^ 2) l)) ∧
      HasThinTubeEnd 𝔞.filledSpace 𝒜 B (S 1) Ω (2 * C'' ^ 2) R θ := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  obtain ⟨⟨F, hF⟩, -, -, hΩo, -, -, hin⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hUM
  obtain ⟨hcomp, f, τ, ζ, ρ, hfns⟩ := (Fact.out : GluedFunctionsExist) c C₁ C₀ C R η 𝔞 hUM hUK F hF
  have hzone := 𝔞.collarGeometry.cutoff_eq_one_of_neg_two_le
  obtain ⟨hρ01, hρsupp, hq⟩ := (Fact.out : CutoffQualitativeConditions) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hcomp hfns hzone
  have hC4 : 1 ≤ admissibilityConstant := (Classical.choose_spec (Fact.out : QuantitativeControlForAllTimes)).1
  have hAA := (Classical.choose_spec (Fact.out : QuantitativeControlForAllTimes)).2 c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hcomp hfns
    hzone hC₁ hC hA hL hC₀.symm.le C'' h2
  have hL0 : 1600 * C₁ * c.lengthOffset ^ 6 ≤ C₀ := by rw [hC₀]; linarith
  have hu₀' : complexPairToRealFourSpace u₀ ∈ 𝔞.chartCenters .centralPiece := by
    show realFourSpaceToComplexPair (complexPairToRealFourSpace u₀) ∈ 𝔞.gluingData.middlePieceAwayFromCorners ∩ modelFrameRegion c 𝔞.gluingData (3 / 2) (9 / 20)
    rw [realFourSpaceToComplexPair_ofComplexPair]; exact hu₀
  obtain ⟨ψ, e, n, hAd, hFB, hML, hn⟩ := (((Fact.out : PieceChartBounds) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hcomp hfns
    hC₁ hA hL hL0 0 hI0 R).1 (complexPairToRealFourSpace u₀) hu₀').2
  rw [realFourSpaceToComplexPair_ofComplexPair] at hn
  have hv := Classical.choose_spec ((Fact.out : VolumeLowerBoundOfMultiplicity) C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))))
  have hv0 : 0 < volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))) := hv.1
  have hVG : F.TotalVolumeGe 𝔞.complementImageClosedBall 0 (volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀)))) :=
    hv.2 F 𝔞.complementImageClosedBall 0 ψ e n hAd hFB hML hn
  have hvC : 1 / C'' ≤ volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))) := by
    have : 1 ≤ C'' * volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))) := (div_le_iff₀ hv0).1 h3
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_comm C'' (volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))))]
  have hLinv : 𝔞.gluingData.depth⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hGD : AdmissibleMetricPathWithCutoff F 𝔞.complementImageClosedBall f (fun _ => ρ) τ C'' R η := {
    isOpen_domain := hΩo
    compat := hcomp
    one_le_const := h1
    radius_nonneg := by linarith
    contMDiff_uncurry_potential := hfns.contMDiff_potential
    contMDiff_uncurry_cutoff := hfns.contMDiff_weight.comp contMDiff_snd
    contMDiff_uncurry_height := hfns.contMDiff_level
    exists_admissible_at_zero := by
      obtain ⟨v, -, hvη, -, -, hst⟩ := hAA 0 hI0
      have hn := 𝔞.collarGeometry.weight_bounds 0 hI0
      exact ⟨ζ 0, 𝔞.collarGeometry.weight 0, _, v, hn.1, hn.2.1.trans hLinv, (Real.exp_pos _).le, hvη, hst rfl,
        totalVolumeGe_of_le F 𝔞.complementImageClosedBall 0 _ _ hVG hvC⟩
    exists_admissible_of_mem_Icc := fun s hs => by
      obtain ⟨v, -, hvη, hadm, -, -⟩ := hAA s hs
      have hn := 𝔞.collarGeometry.weight_bounds s hs
      exact ⟨ζ s, 𝔞.collarGeometry.weight s, _, v, hn.1, hn.2.1.trans hLinv, (Real.exp_pos _).le, hvη, hadm⟩
    exists_depth_nonneg := fun s hs => by
      obtain ⟨x, hx, hx0⟩ := (𝔞.collarGeometry.weight_bounds s hs).2.2.2.2.2
      refine ⟨𝔞.chartMap .expChart x, ?_⟩
      rw [((hfns.comp_chartMap_eq .expChart x hx).2 s).2.1]
      exact hx0
    cutoff_bounds_support_eq_one := fun s => ⟨hρ01, hρsupp, (hq s).1⟩ }
  have hAG  : AdmissibleMetricPathRealizable := @Fact.out AdmissibleMetricPathRealizable _
  have hAO  : QuantitativeControlOfChartsAtTime := @Fact.out QuantitativeControlOfChartsAtTime _
  have hLA  : LinkEquivalenceAdaptedLocalIsometryProperties := @Fact.out LinkEquivalenceAdaptedLocalIsometryProperties _
  have hLO  : SignReversingLineFamilyOfChartLevel := @Fact.out SignReversingLineFamilyOfChartLevel _
  obtain ⟨𝒜, B, S, hGF, hRe, hS⟩ := hAG F 𝔞.complementImageClosedBall f (fun _ => ρ) τ C'' R η hGD
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (Y : Set 𝔞.filledSpace) (ζ' : 𝔞.filledSpace → ℝ) (W ε v R' : ℝ), (0 ≤ R' ∨ Y = univ) →
      0 ≤ W → IsAdmissibleInCharts F 𝔞.complementImageClosedBall Y s (f s) ρ (τ s) ζ' C'' R' W ε v →
      (S s).QuantitativeControl 𝔞.complementImageClosedBall Y ζ' (2 * C'' ^ 2) R' W ε v := by
    intro s hs Y ζ' W ε v R' hRY hW h
    have hok := hGF.qualitative s
    obtain ⟨hf, hρ, hτ⟩ := hS s
    apply (hAO F 𝔞.complementImageClosedBall Y (S s) s ζ' C'' R' W ε v hΩo hRe.hasDiagonalTransitions hRe.normalizesImagIOn hok.contMDiff_conformalFactor hok.contMDiff_cutoff
      hok.contMDiff_depth h1 hRY hW (hRe.isLocalIsometry s hs)).1
    rw [hf, hρ, hτ]; exact h
  obtain ⟨v, -, hvη, -, -, hst⟩ := hAA 0 hI0
  have hn0 := 𝔞.collarGeometry.weight_bounds 0 hI0
  have hAdm0 := hone 0 hI0 univ (ζ 0) (𝔞.collarGeometry.weight 0) _ v R (Or.inr rfl) hn0.1.le (hst rfl R)
  have hLC : Nonempty (LocalOrientationReversingLoop F 𝔞.complementImageClosedBall 0 (ζ 0) K₀ K (2 * C'' ^ 2) 𝔞.gluingData.depth⁻¹) := by
    apply hLoop ChartKind F 𝔞.complementImageClosedBall (ζ 0) (𝔞.piecePoint .middle) hcomp
    · have := (hLA F 𝔞.complementImageClosedBall).2.2.2.2.1 0 .centralPiece
      rw [hF.1, hF.2.1, hF.2.2] at this
      exact this
    · intro u hu
      have hu' : complexPairToRealFourSpace u ∈ 𝔞.chartDomain .centralPiece := by
        show realFourSpaceToComplexPair (complexPairToRealFourSpace u) ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)
        rw [realFourSpaceToComplexPair_ofComplexPair]; exact hu
      have hpr : 𝔞.chartMap .centralPiece (complexPairToRealFourSpace u) = 𝔞.piecePoint .middle u := by
        show 𝔞.piecePoint .middle (realFourSpaceToComplexPair (complexPairToRealFourSpace u)) = _
        rw [realFourSpaceToComplexPair_ofComplexPair]
      refine ⟨?_, ?_, fun u' hu'' => chartPoint_middle_eq_iff 𝔞 hUM hu hu''⟩
      · rw [← hpr]; exact hin .centralPiece (complexPairToRealFourSpace u) hu' (by intro h; cases h) (by intro h; cases h)
      · rw [← hpr]; exact ((hfns.comp_chartMap_eq .centralPiece (complexPairToRealFourSpace u) hu').2 0).2.2
  have hCp : 0 < 2 * C'' ^ 2 := by
    have : 0 < C'' := by linarith
    positivity
  have hLoop0 := hLO F 𝔞.complementImageClosedBall (fun s => (S s).metric) (ζ 0) K₀ K (2 * C'' ^ 2) 𝔞.gluingData.depth⁻¹ hΩo hRe
    hK hK₀ hCp 0 hI0 hLC
  obtain ⟨y₁, -, -, -, hadm1, -⟩ := hAA 1 hI1
  have hn1 := 𝔞.collarGeometry.weight_bounds 1 hI1
  have hA1 := hone 1 hI1 _ (ζ 1) (𝔞.collarGeometry.weight 1) 0 y₁ R (Or.inl (by linarith)) hn1.1.le
    (hadm1 (by linarith [E.exists_preimage_of_levelFunction_le.1]))
  obtain ⟨hf1, hρ1, hτ1⟩ := hS 1
  have hT := (Fact.out : HasThinTubeEndOfCollarEnd) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hcomp hfns θ E hθ hR 𝒜 B S
    (2 * C'' ^ 2) y₁ hRe hf1 hρ1 hτ1 (by rw [hτ1]; exact hA1) (hn1.2.1.trans hLinv)
  refine ⟨𝒜, B, S, 𝔞.complementImageClosedBall, hRe.convex_chartTarget, hGF, ⟨ζ 0, 𝔞.collarGeometry.weight 0, _, v, 𝔞.gluingData.depth⁻¹, hAdm0, (Real.exp_pos _).le,
    inv_pos.2 (by linarith), hLinv, ?_, hLoop0⟩, hT⟩
  calc _ ≤ η * 𝔞.collarGeometry.weight 0 := hvη
    _ ≤ η * 𝔞.gluingData.depth⁻¹ := mul_le_mul_of_nonneg_left hn0.2.1 hη.le

end GeometricFamilyAssembly
end MonopoleEquations
