import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluedChartVolume
open BubbleGluing

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η)

theorem gluingData_depth_pos : 0 < 𝔞.gluingData.depth := by
  have hm : StrictMono 𝔞.gluingData.areaCoord := strictMono_of_deriv_pos 𝔞.gluingData.deriv_areaCoord_pos
  by_contra h
  push Not at h
  have h1 := hm.monotone (show (0 : ℝ) + 𝔞.gluingData.depth ≤ 0 by linarith)
  rw [𝔞.gluingData.areaCoord_add_depth] at h1
  linarith

theorem mem_potentialDomain_of_mem_modelFrameRegion {u : ComplexTwoSpace} (hu : u ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) : u ∈ c.potentialDomain (scaleParameter c 𝔞.gluingData.depth) := by
  have hL := gluingData_depth_pos 𝔞
  obtain ⟨hMt, ⟨h13, h23⟩, -⟩ := hu
  exact 𝔞.gluedFrameData.mem_potentialDomain_of_isShallow u hMt ⟨by linarith, by linarith⟩

theorem volumeLe_image_of_lintegral_le [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact VolumeLeCalculus] {F : LocalFrameSystem 𝔞.filledSpace ChartKind} (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) (s : ℝ)
    {D : Set RealFourSpace} (hD : MeasurableSet D) (hDU : D ⊆ 𝔞.chartDomain i) {v : ℝ} (hv : 0 ≤ v)
    (hI : ∫⁻ x in D, ENNReal.ofReal ((𝔞.chartFrame i s).volumeDensity x) ≤ ENNReal.ofReal v) :
    F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap i '' D) v := by
  obtain ⟨hU, hπ, he⟩ := hF
  have hLk : LinkEquivalenceAdaptedLocalIsometryProperties := @Fact.out LinkEquivalenceAdaptedLocalIsometryProperties inferInstance
  have hV : VolumeLeCalculus := @Fact.out VolumeLeCalculus inferInstance
  have hAd : F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall s (F.domain i) (LocalFrameSystem.«parametrization» F i) (F.frame i s) := (hLk F 𝔞.complementImageClosedBall).2.2.2.2.1 s i
  rw [hU, hπ, he] at hAd
  exact (hV F 𝔞.complementImageClosedBall s).2.2.2.2.1 _ _ _ D _ v hAd hD hDU hv (fun x _ => le_rfl) hI

theorem isOpen_chartDomain {F : LocalFrameSystem 𝔞.filledSpace ChartKind} (hF : 𝔞.IsChartFrameSystem F) (i : ChartKind) : IsOpen (𝔞.chartDomain i) := by
  rw [← hF.1]; exact F.isOpen_domain i

theorem expChartPoint_eq_of_isDeckOrFoldRelated [Fact SameImageCriteria] (hUM : ModelFrameRegionProperties c 𝔞.gluingData) {x x' : RealFourSpace} (hx : x ∈ 𝔞.collarGeometry.chartDomain) (hx' : x' ∈ 𝔞.collarGeometry.chartDomain)
    (h : IsDeckOrFoldRelated 𝔞.gluingData x x') : 𝔞.expChartPoint x = 𝔞.expChartPoint x' := by
  have hP : SameImageCriteria := @Fact.out SameImageCriteria inferInstance
  have h3 := (hP c C₁ C₀ C R η 𝔞 hUM).2.2.1
  exact ((h3 x (Or.inl hx)).2.2 x' (h3 x' (Or.inl hx')).1).1 h

end
end GluedChartVolume
open GluedChartVolume

theorem sphericalBubbling_volumeBounds [Fact BubbleGluing.ChartFrameSystemExists] [Fact BubbleGluing.SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact VolumeLeCalculus] [Fact TubeModelGeometry.VolumeBounds] : BubbleGluing.VolumeBounds := by
  have hT : TubeModelGeometry.VolumeBounds := @Fact.out TubeModelGeometry.VolumeBounds inferInstance
  obtain ⟨hA, hmC, hiC⟩ := hT
  obtain ⟨CT, hCT, -, hmA, hiA⟩ := hA 6
  refine ⟨CT + 11, by linarith, ?_⟩
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns hC₁ hC s hs
  have hSE : BubbleGluing.ChartFrameSystemExists := @Fact.out BubbleGluing.ChartFrameSystemExists inferInstance
  obtain ⟨-, hCenU, hcov, -⟩ := hSE c C₁ C₀ C R η 𝔞 hUM
  obtain ⟨hl0, hl1, he0, he1, -⟩ := 𝔞.collarGeometry.parameter_bounds s
  have hle : 0 ≤ 𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s := by positivity
  have hle1 : 𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s ≤ 1 := by nlinarith
  have hv0 : 0 ≤ 𝔞.collarGeometry.volumeBound s := (𝔞.collarGeometry.weight_bounds s hs).2.2.1
  obtain ⟨D, D', hD, hD', hDU, hD'U, hcovD, hcovD', hiD, hiD'⟩ := 𝔞.collarGeometry.exists_measurable_volume_domains s hs
  have hV : VolumeLeCalculus := @Fact.out VolumeLeCalculus inferInstance
  obtain ⟨-, hmono, hunion, -⟩ := hV F 𝔞.complementImageClosedBall s
  have pP : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .filling '' (TubeModelGeometry.adaptedFundamentalDomain 6 ∩ 𝔞.chartDomain .filling)) (CT * 𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s) :=
    volumeLe_image_of_lintegral_le 𝔞 hF .filling s (hmA.inter (isOpen_chartDomain 𝔞 hF .filling).measurableSet) inter_subset_right (by positivity)
      ((lintegral_mono_set inter_subset_left).trans (hiA (-1) _ _ hl0 he0))
  have pC : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .centralRegion '' (TubeModelGeometry.fillingFundamentalDomain ∩ 𝔞.chartDomain .centralRegion)) (10 * 𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s) :=
    volumeLe_image_of_lintegral_le 𝔞 hF .centralRegion s (hmC.inter (isOpen_chartDomain 𝔞 hF .centralRegion).measurableSet) inter_subset_right (by positivity)
      ((lintegral_mono_set inter_subset_left).trans (hiC _ _ hl0 he0))
  have pA : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .expChart '' D) C := volumeLe_image_of_lintegral_le 𝔞 hF .expChart s hD hDU hC hiD
  have pA' : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .expChart '' D') (𝔞.collarGeometry.volumeBound s) := volumeLe_image_of_lintegral_le 𝔞 hF .expChart s hD' hD'U hv0 hiD'
  have pM : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .centralPiece '' 𝔞.chartDomain .centralPiece) C₁ :=
    volumeLe_image_of_lintegral_le 𝔞 hF .centralPiece s (isOpen_chartDomain 𝔞 hF .centralPiece).measurableSet subset_rfl hC₁
      ((lintegral_mono_set (show 𝔞.chartDomain .centralPiece ⊆ realFourSpaceToComplexPair ⁻¹' c.potentialDomain (BubbleGluing.scaleParameter c 𝔞.gluingData.depth) from fun u hu => mem_potentialDomain_of_mem_modelFrameRegion 𝔞 hu)).trans 𝔞.gluedFrameData.volume_le.1)
  have pK1 : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .firstSidePiece '' 𝔞.chartDomain .firstSidePiece) C₁ :=
    volumeLe_image_of_lintegral_le 𝔞 hF .firstSidePiece s (isOpen_chartDomain 𝔞 hF .firstSidePiece).measurableSet subset_rfl hC₁ 𝔞.gluedFrameData.volume_le.2
  have pK2 : F.VolumeLe 𝔞.complementImageClosedBall s (𝔞.chartMap .secondSidePiece '' 𝔞.chartDomain .secondSidePiece) C₁ :=
    volumeLe_image_of_lintegral_le 𝔞 hF .secondSidePiece s (isOpen_chartDomain 𝔞 hF .secondSidePiece).measurableSet subset_rfl hC₁ 𝔞.gluedFrameData.volume_le.2
  constructor
  · refine hmono _ _ _ _ (hunion _ _ _ _ (hunion _ _ _ _ pA' pP) pC) ?_ (by nlinarith)
    rintro p (hp : ζ s p ≠ 1)
    obtain ⟨i, u, hu, rfl⟩ := hcov p
    have hUu := hCenU i hu
    have hz := ((hFns.comp_chartMap_eq i u hUu).2 s).2.2
    rw [hz] at hp
    cases i with
    | centralPiece => exact absurd rfl hp
    | firstSidePiece => exact absurd rfl hp
    | secondSidePiece => exact absurd rfl hp
    | expChart =>
      obtain ⟨x', hx', hr⟩ := hcovD' u hu hp
      exact Or.inl (Or.inl ⟨x', hx', (expChartPoint_eq_of_isDeckOrFoldRelated 𝔞 hUM hUu (hD'U hx') hr).symm⟩)
    | filling => exact Or.inl (Or.inr ⟨u, ⟨hu.1, hUu⟩, rfl⟩)
    | centralRegion => exact Or.inr ⟨u, ⟨hu.1, hUu⟩, rfl⟩
  · refine hmono _ _ _ _ (hunion _ _ _ _ (hunion _ _ _ _ (hunion _ _ _ _ (hunion _ _ _ _
      (hunion _ _ _ _ pM pK1) pK2) pA) pP) pC) ?_
      (by nlinarith [mul_le_mul_of_nonneg_left hle1 hCT])
    rintro p (hp : τ s p ≤ R ∨ s = 0)
    obtain ⟨i, u, hu, rfl⟩ := hcov p
    have hUu := hCenU i hu
    have hτ := ((hFns.comp_chartMap_eq i u hUu).2 s).2.1
    rw [hτ] at hp
    cases i with
    | centralPiece => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, hUu, rfl⟩))))
    | firstSidePiece => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hUu, rfl⟩))))
    | secondSidePiece => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hUu, rfl⟩)))
    | expChart =>
      obtain ⟨x', hx', hr⟩ := hcovD u hu hp
      exact Or.inl (Or.inl (Or.inr ⟨x', hx', (expChartPoint_eq_of_isDeckOrFoldRelated 𝔞 hUM hUu (hDU hx') hr).symm⟩))
    | filling => exact Or.inl (Or.inr ⟨u, ⟨hu.1, hUu⟩, rfl⟩)
    | centralRegion => exact Or.inr ⟨u, ⟨hu.1, hUu⟩, rfl⟩

end MonopoleEquations
