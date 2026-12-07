import MonopoleEquations.GeometricFamilyAssembly.GluedChartVolumeBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluedChartVolume
open BubbleGluing

theorem hasBoundedChartAt_mono [Fact FrameCarryingLaws] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}
    {F : LocalFrameSystem X ι} {Ω : Set X} {s : ℝ} {f ρ τ ζ : X → ℝ} {C R W ε C' ε' : ℝ} {p : X}
    (h : HasBoundedChartAt F Ω s f ρ τ ζ C R W ε p) (hC : C ≤ C') (hε : ε ≤ ε') :
    HasBoundedChartAt F Ω s f ρ τ ζ C' R W ε' p := by
  have hCA : FrameCarryingLaws := @Fact.out FrameCarryingLaws inferInstance
  obtain ⟨ψ, e, hAd, h0, hFr, hf, hρ, hζ, hKV, hτ, hW⟩ := h
  exact ⟨ψ, e, hAd, h0, fun x hx => ⟨(hFr x hx).1.trans hC, fun j hj => ((hFr x hx).2 j hj).trans hC⟩,
    fun x hx j hj => (hf x hx j hj).trans hC, fun x hx j hj => (hρ x hx j hj).trans hC, hζ.trans hC,
    fun hp => hCA.isApproxParallelComplexStructureAt_mono e _ ε ε' 0 hε (hKV hp), hτ, hW⟩

end GluedChartVolume
open GluedChartVolume BubbleGluing

theorem quantitativeControlForAllTimes_holds [Fact BubbleGluing.ChartFrameSystemExists] [Fact BubbleGluing.SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact VolumeLeCalculus] [Fact TubeModelGeometry.VolumeBounds]
    [Fact BubbleGluing.CutoffQualitativeConditions] [Fact BubbleGluing.PieceChartBounds] [Fact BubbleGluing.ExpChartBound] [Fact BubbleGluing.FillingCentralChartBound] [Fact FrameCarryingLaws] : BubbleGluing.QuantitativeControlForAllTimes := by
  obtain ⟨C₃, hC₃, hVA⟩ := sphericalBubbling_volumeBounds
  obtain ⟨C₂, hC₂, hPC⟩ := @Fact.out BubbleGluing.FillingCentralChartBound inferInstance
  refine ⟨C₂ + C₃, by linarith, ?_⟩
  intro c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns hzone hC₁ hC hA hL hC₀ C' hC' s hs
  obtain ⟨-, hCenU, hcov, -⟩ := (@Fact.out BubbleGluing.ChartFrameSystemExists inferInstance) c C₁ C₀ C R η 𝔞 hUM
  obtain ⟨hvN, hvY⟩ := hVA c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns (by linarith) (by linarith) s hs
  obtain ⟨hρ01, hsupp, hQ⟩ :=
    (@Fact.out BubbleGluing.CutoffQualitativeConditions inferInstance) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns hzone
  obtain ⟨hone, hζ01, hζρ, hζone⟩ := hQ s
  have hA6 : 0 ≤ 1600 * C₁ * c.lengthOffset ^ 6 := by positivity
  have hMK := (@Fact.out BubbleGluing.PieceChartBounds inferInstance) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns hC₁ hA hL
    (by linarith) s hs
  have hChA := (@Fact.out BubbleGluing.ExpChartBound inferInstance) c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns s
  have hPC' := hPC c C₁ C₀ C R η 𝔞 hUM F f τ ζ ρ hF hComp hFns s
  have hV : VolumeLeCalculus := @Fact.out VolumeLeCalculus inferInstance
  obtain ⟨-, hmono, -⟩ := hV F 𝔞.complementImageClosedBall s
  obtain ⟨hl0, hl1, he0, he1, -⟩ := 𝔞.collarGeometry.parameter_bounds s
  have hle : 0 ≤ 𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s := by positivity
  obtain ⟨-, -, hv0, hnum, -⟩ := 𝔞.collarGeometry.weight_bounds s hs
  have hε : 0 ≤ Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10)) := (Real.exp_pos _).le
  have hCabs : |C| = C := abs_of_pos (by linarith)
  have hchart : ∀ (R' ε' : ℝ) (p : 𝔞.filledSpace), 0 ≤ ε' →
      (∀ i, ∀ u ∈ 𝔞.chartCenters i, 𝔞.chartMap i u = p → (i = .centralPiece ∨ i = .firstSidePiece ∨ i = .secondSidePiece) →
        Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10)) ≤ ε') →
      (∀ u ∈ 𝔞.collarGeometry.fundamentalDomain, 𝔞.chartMap .expChart u = p →
        AdmissibleChartAt 𝔞.collarGeometry.chartDomain (Quot.mk (IsDeckOrFoldRelated 𝔞.gluingData)) (𝔞.collarGeometry.frame s) (𝔞.collarGeometry.potential s) 1 (𝔞.collarGeometry.levelFunction s) (𝔞.collarGeometry.cutoff s) (fun _ => True) u C R'
          (𝔞.collarGeometry.weight s) 0) →
      HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C' R' (𝔞.collarGeometry.weight s) ε' p := by
    intro R' ε' p hε' hMKε hQA
    obtain ⟨i, u, hu, rfl⟩ := hcov p
    cases i with
    | centralPiece => exact hasBoundedChartAt_mono ((hMK R').1 u hu).1 (by linarith) (hMKε _ u hu rfl (Or.inl rfl))
    | firstSidePiece => exact hasBoundedChartAt_mono ((hMK R').2 .firstSidePiece (Or.inl rfl) u hu) (by linarith) hε'
    | secondSidePiece => exact hasBoundedChartAt_mono ((hMK R').2 .secondSidePiece (Or.inr rfl) u hu) (by linarith) hε'
    | expChart => exact hasBoundedChartAt_mono (hChA R' u (𝔞.collarGeometry.fundamentalDomain_subset hu) (hQA u hu rfl)) (by linarith) hε'
    | filling => exact hasBoundedChartAt_mono (hPC' R' (𝔞.collarGeometry.weight s) .filling (Or.inl rfl) u hu) (by rw [hCabs]; linarith) hε'
    | centralRegion => exact hasBoundedChartAt_mono (hPC' R' (𝔞.collarGeometry.weight s) .centralRegion (Or.inr rfl) u hu) (by rw [hCabs]; linarith) hε'
  have hτA : ∀ u ∈ 𝔞.collarGeometry.fundamentalDomain, τ s (𝔞.chartMap .expChart u) = 𝔞.collarGeometry.levelFunction s u := fun u hu =>
    ((hFns.comp_chartMap_eq .expChart u (hCenU .expChart hu)).2 s).2.1
  have hvY' : F.VolumeLe 𝔞.complementImageClosedBall s {p | τ s p ≤ R} C' :=
    hmono _ _ _ _ hvY (fun p hp => Or.inl hp) (by linarith)
  refine ⟨𝔞.collarGeometry.volumeBound s + C₃ * (𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s), by positivity, ?_, ?_, ?_, ?_⟩
  · have : C₃ * (𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s) ≤ C₀ * (𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s) :=
      mul_le_mul_of_nonneg_right (by linarith) hle
    linarith
  · exact ⟨hρ01, hsupp, hone, fun p hp => hp, hFns.contMDiff_cutoff s, hζ01, hζρ, hζone, hvN, hvY',
      fun p hp => hchart R _ p hε (fun _ _ _ _ _ => le_rfl)
        (fun u hu hup => 𝔞.collarGeometry.chartConditions_of_le s hs u hu (by rw [← hτA u hu, hup]; exact hp))⟩
  · intro hR
    refine ⟨hρ01, hsupp, hone, fun p hp => hp, hFns.contMDiff_cutoff s, hζ01, hζρ, hζone, hvN, hvY',
      fun p hp => hchart R 0 p le_rfl ?_
        (fun u hu hup => 𝔞.collarGeometry.chartConditions_of_le s hs u hu (by rw [← hτA u hu, hup]; exact hp))⟩
    intro i u hu hup hi
    exfalso
    have hp' : τ s p ≤ R := hp
    have hτ := ((hFns.comp_chartMap_eq i u (hCenU i hu)).2 s).2.1
    rw [hup] at hτ
    rw [hτ] at hp'
    rcases hi with rfl | rfl | rfl
    · exact absurd hp' (not_le.2 hR)
    · exact absurd hp' (not_le.2 hR)
    · exact absurd hp' (not_le.2 hR)
  · intro hs0 R'
    subst hs0
    exact ⟨hρ01, hsupp, hone, fun p _ => mem_univ p, hFns.contMDiff_cutoff 0, hζ01, hζρ, hζone, hvN,
      hmono _ _ _ _ hvY (fun p _ => Or.inr rfl) (by linarith),
      fun p _ => hchart R' _ p hε (fun _ _ _ _ _ => le_rfl) (fun u hu _ => 𝔞.collarGeometry.chartConditions_zero R' u hu)⟩

instance instFactQuantitativeControlForAllTimes
    [Fact BubbleGluing.ChartFrameSystemExists] [Fact BubbleGluing.SameImageCriteria] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact VolumeLeCalculus] [Fact TubeModelGeometry.VolumeBounds]
    [Fact BubbleGluing.CutoffQualitativeConditions] [Fact BubbleGluing.PieceChartBounds] [Fact BubbleGluing.ExpChartBound] [Fact BubbleGluing.FillingCentralChartBound] [Fact FrameCarryingLaws] : Fact BubbleGluing.QuantitativeControlForAllTimes :=
  ⟨quantitativeControlForAllTimes_holds⟩

end MonopoleEquations
