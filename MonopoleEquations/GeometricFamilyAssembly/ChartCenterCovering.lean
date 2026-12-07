import MonopoleEquations.GeometricFamilyAssembly.FillingChartDisjointness
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas
open MonopoleEquations.BubbleGluing
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem chartCenters_subset_chartDomain (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (i : BubbleGluing.ChartKind) :
    𝔞.chartCenters i ⊆ 𝔞.chartDomain i := by
  cases i
  · intro u hu; exact hU.centerRegion_subset hu.2
  · intro u hu; exact ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩
  · intro u hu; exact ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩
  · exact 𝔞.collarGeometry.fundamentalDomain_subset
  · intro y hy
    obtain ⟨⟨hpz, hn, -, -⟩, h2, -⟩ := hy
    have a0 := abs_apply_zero_le_evenCoordsNorm y
    have a2 := abs_apply_two_le_evenCoordsNorm y
    have hn' : evenCoordsNorm y ≤ 6 := hn
    refine ⟨⟨by linarith, ?_, ?_⟩, hpz⟩
    · rw [invTubeRadius_eq]; linarith
    · have := le_abs_self (y 2); linarith
  · intro y hy; exact hy.1.1

theorem add_neg_floor_div_two_pi_mul_mem_Ico (x : ℝ) : x + ((-⌊x / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) ∈ Ico 0 (2 * π) := by
  have hp : 0 < 2 * π := by positivity
  have h1 := Int.fract_nonneg (x / (2 * π))
  have h2 := Int.fract_lt_one (x / (2 * π))
  have he : x + ((-⌊x / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) = Int.fract (x / (2 * π)) * (2 * π) := by
    rw [Int.fract]; push_cast; field_simp; ring
  rw [he]
  exact ⟨mul_nonneg h1 hp.le, by nlinarith⟩

theorem exists_mem_chartCenters_chartMap_eq_of_mem_prongChartDomain [Fact SameImageCriteria] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (y : RealFourSpace)
    (hTP : y ∈ prongChartDomain) (hy2 : 0 ≤ y 2) (hy6 : evenCoordsNorm y ≤ 6)
    (hτ : 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart y))) ≠ 𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart y))) :
    ∃ i, ∃ u ∈ 𝔞.chartCenters i, 𝔞.chartMap i u = 𝔞.chartMap .filling y := by
  obtain ⟨-, -, P3, P4, P5, P6, P7, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hr : (0 : ℝ) < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]
  have hpz : TubeModelGeometry.evenCoordsToComplex y ≠ 0 := by
    intro h0
    apply hτ
    have hrr : evenCoordsNorm y < TubeModelGeometry.invTubeRadius := by simp [evenCoordsNorm, h0, hr]
    rw [← P5 y hrr]
    apply (𝔞.quotientModel.tubularInvolution.involution_eq_self_iff _).2
    refine ⟨(TubeModelGeometry.adaptedChartMap y).1, ?_⟩
    have : (TubeModelGeometry.adaptedChartMap y).2 = 0 := by simp [TubeModelGeometry.adaptedChartMap, h0]
    rw [← this]
  by_cases hsm : evenCoordsNorm y < 7 / 20 * TubeModelGeometry.invTubeRadius
  · obtain ⟨w, ⟨hw1, hw3⟩, hfw, hnw⟩ := P7 y hpz
    have hrpos : 0 < evenCoordsNorm y := norm_pos_iff.2 hpz
    have hsq : evenCoordsNorm y ^ 2 < (7 / 20 * TubeModelGeometry.invTubeRadius) ^ 2 := pow_lt_pow_left₀ hsm hrpos.le (by norm_num)
    have hpw : TubeModelGeometry.evenCoordsToComplex w ≠ 0 := by
      intro h; rw [h, norm_zero] at hnw; nlinarith
    have hlt : ‖TubeModelGeometry.evenCoordsToComplex w‖ < TubeModelGeometry.invTubeRadius ^ 2 / 2 := by rw [← hnw]; nlinarith
    obtain ⟨hC, -⟩ := P6 w hpw (by nlinarith) y hfw
    exact ⟨.centralRegion, w, ⟨⟨by nlinarith, hw1, hw3⟩, hlt⟩, hC⟩
  · replace hsm := not_lt.1 hsm
    obtain ⟨y', hy'⟩ : ∃ y', y' = TubeModelGeometry.angleShift (((-⌊y 1 / (2 * π)⌋ : ℤ) : ℝ) * (2 * π))
        (((-⌊y 3 / (2 * π)⌋ : ℤ) : ℝ) * (2 * π)) y := ⟨_, rfl⟩
    have hpz' : TubeModelGeometry.evenCoordsToComplex y' = TubeModelGeometry.evenCoordsToComplex y := by rw [hy', evenCoordsToComplex_angleShift]
    have h0' : y' 0 = y 0 := by rw [hy']; simp [TubeModelGeometry.angleShift]
    have h2' : y' 2 = y 2 := by rw [hy']; simp [TubeModelGeometry.angleShift]
    have h1' : y' 1 ∈ Ico 0 (2 * π) := by
      have := add_neg_floor_div_two_pi_mul_mem_Ico (y 1); rw [hy']; simpa [TubeModelGeometry.angleShift] using this
    have h3' : y' 3 ∈ Ico 0 (2 * π) := by
      have := add_neg_floor_div_two_pi_mul_mem_Ico (y 3); rw [hy']; simpa [TubeModelGeometry.angleShift] using this
    have hTP' : y' ∈ prongChartDomain := by
      obtain ⟨a, b, d⟩ := hTP
      exact ⟨by rw [h0']; exact a, by rw [h2']; exact b, by rw [h2']; exact d⟩
    have hpz'' : TubeModelGeometry.evenCoordsToComplex y' ≠ 0 := by rw [hpz']; exact hpz
    have hrel : IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart y) (𝔞.extendedCollar.collarChart y') := (P4 y hTP y' hTP').2 ⟨_, _, Or.inl hy'⟩
    have hZ' := (P3 (𝔞.extendedCollar.collarChart y') (Or.inr ⟨y', hTP', hpz'', rfl⟩)).1
    have heq := ((P3 (𝔞.extendedCollar.collarChart y) (Or.inr ⟨y, hTP, hpz, rfl⟩)).2.2 _ hZ').1 hrel
    have hrr' : evenCoordsNorm y' = evenCoordsNorm y := by simp [evenCoordsNorm, hpz']
    refine ⟨.filling, y', ⟨⟨hpz'', ?_, h1', h3'⟩, by rw [h2']; exact hy2, by rw [hrr']; exact hsm⟩, heq.symm⟩
    show ‖TubeModelGeometry.evenCoordsToComplex y'‖ ≤ 6
    rw [hpz']; exact hy6

theorem exists_fillingChartMap_eq_zeroSection [Fact TubeModelGeometry.TubeAndFillingCharts] (t : CircleProdCircle) : ∃ y, TubeModelGeometry.fillingChartMap (-1) y = (t, 0) ∧
    y 1 ∈ Ico 0 (2 * π) ∧ y 3 ∈ Ico 0 (2 * π) ∧ ‖TubeModelGeometry.evenCoordsToComplex y‖ = 0 := by
  obtain ⟨-, -, -, -, -, hK⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts)
  obtain ⟨-, -, hs, -⟩ := hK (-1) (Or.inr rfl)
  obtain ⟨y, hy, h1, h3⟩ := hs (t, 0)
  refine ⟨y, hy, h1, h3, ?_⟩
  have e1 := norm_fillingChartMap_snd y
  rw [hy] at e1
  have e2 : ‖TubeModelGeometry.evenCoordsToComplex y‖ / (4 * TubeModelGeometry.invTubeRadius ^ 2) = 0 := by rw [← e1]; simp
  rcases div_eq_zero_iff.1 e2 with h | h
  · exact h
  · norm_num [TubeModelGeometry.invTubeRadius] at h

theorem exists_mem_chartCenters_chartMap_eq [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact BubbleGluing.CompactPiecesSaturate]
    (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (p : 𝔞.filledSpace) :
    ∃ i, ∃ u ∈ 𝔞.chartCenters i, 𝔞.chartMap i u = p := by
  obtain ⟨P1, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hPi := (Fact.out : ExtendedCoverMapProperties) 𝔞.gluingData 𝔞.isAdmissible 𝔞.extendedCollar.collar 𝔞.modelSpace 𝔞.quotientModel
  rcases 𝔞.quotientFilling.exists_eq_quotientMap_or_solidTorusMap_zero p with ⟨x, hx, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨i, u, hu, rfl⟩ := 𝔞.quotientModel.isQuotientPresentation.exists_eq x
    have hsat := (Fact.out : BubbleGluing.CompactPiecesSaturate) 𝔞.gluingData 𝔞.isAdmissible
    obtain ⟨j, v, hv, hR⟩ := hsat.2 i u hu
    have hvU : v ∈ 𝔞.gluingData.pieceDomain j := (hsat.1 j).2 hv
    have hxe : 𝔞.quotientModel.pieceMap i u = 𝔞.quotientModel.pieceMap j v := (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel i j u hu v hvU).2 hR
    rw [hxe] at hx ⊢
    obtain ⟨jp, jb⟩ := j
    cases jp
    · have hvP : v ∈ 𝔞.gluingData.middlePieceAwayFromCorners := hv
      rcases 𝔞.collarGeometry.mem_centres_or_exists_relAfterWalls v hvP with hv1 | ⟨b, a, hR1, hA⟩
      · refine ⟨.centralPiece, complexPairToRealFourSpace v, ?_, ?_⟩
        · show realFourSpaceToComplexPair (complexPairToRealFourSpace v) ∈ 𝔞.gluingData.middlePieceAwayFromCorners ∩ modelFrameRegion c 𝔞.gluingData (3 / 2) (9 / 20); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact ⟨hvP, hv1⟩
        · show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.middle, true) (realFourSpaceToComplexPair (complexPairToRealFourSpace v))) = _
          rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact ((P1 ((.middle, jb), v) hvU (fun _ => hU.centerRegion_subset hv1)).2.1).symm
      · have hR3 : 𝔞.gluingData.RelAfterSectors a ((.middle, b), v) := Or.inl (Or.inl hR1)
        have hmem := 𝔞.quotientModel.isEtaleEquivalence.mem_of_rel _ _ hR3
        have hea : 𝔞.quotientModel.pieceMap a.1 a.2 = 𝔞.quotientModel.pieceMap (.middle, b) v :=
          (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel _ _ _ hmem.1 _ hmem.2).2 hR3
        have hor : 𝔞.quotientModel.pieceMap a.1 a.2 = 𝔞.quotientModel.pieceMap (.middle, jb) v ∨
            𝔞.quotientModel.pieceMap a.1 a.2 = 𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (.middle, jb) v) := by
          rw [hea, 𝔞.quotientModel.involution_pieceMap _ v hvU]
          cases b <;> cases jb <;> simp [swapLabel]
        obtain ⟨hτa, hqa⟩ := involution_ne_and_quotientMap_eq_of_eq_or_eq 𝔞 hx hor
        rcases hA with ⟨x', hx'F, hZ⟩ | ⟨y, hTP, hy2, hy6, hZ⟩
        · refine ⟨.expChart, x', hx'F, ?_⟩
          show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart x')) = _
          rw [hPi.2.1 _ _ hZ, hqa]
        · have hpe := hPi.2.1 _ _ hZ
          obtain ⟨i, u, hu, he⟩ := exists_mem_chartCenters_chartMap_eq_of_mem_prongChartDomain 𝔞 hU y hTP hy2 hy6 (by rw [hpe]; exact hτa)
          refine ⟨i, u, hu, he.trans ?_⟩
          show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart y))) = _
          rw [hpe, hqa]
    · have hv' : v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius v ≤ 35 := hv
      refine ⟨.firstSidePiece, complexPairToRealFourSpace v, ?_, ?_⟩
      · show (realFourSpaceToComplexPair (complexPairToRealFourSpace v)).1 ≠ 0 ∧ (realFourSpaceToComplexPair (complexPairToRealFourSpace v)).2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius (realFourSpaceToComplexPair (complexPairToRealFourSpace v)) ≤ 35
        rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hv'
      · show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.firstEnd, true) (realFourSpaceToComplexPair (complexPairToRealFourSpace v))) = _
        rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact ((P1 ((.firstEnd, jb), v) hvU (fun h => by cases h)).2.1).symm
    · have hv' : v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius v ≤ 35 := hv
      refine ⟨.secondSidePiece, complexPairToRealFourSpace v, ?_, ?_⟩
      · show (realFourSpaceToComplexPair (complexPairToRealFourSpace v)).1 ≠ 0 ∧ (realFourSpaceToComplexPair (complexPairToRealFourSpace v)).2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius (realFourSpaceToComplexPair (complexPairToRealFourSpace v)) ≤ 35
        rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hv'
      · show 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (.secondEnd, true) (realFourSpaceToComplexPair (complexPairToRealFourSpace v))) = _
        rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact ((P1 ((.secondEnd, jb), v) hvU (fun h => by cases h)).2.1).symm
  · obtain ⟨y, hy, h1, h3, h0⟩ := exists_fillingChartMap_eq_zeroSection t
    have hr : (0 : ℝ) < TubeModelGeometry.invTubeRadius ^ 2 := by norm_num [TubeModelGeometry.invTubeRadius]
    refine ⟨.centralRegion, y, ⟨⟨?_, h1, h3⟩, ?_⟩, ?_⟩
    · show ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2
      rw [h0]; exact hr
    · show ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2 / 2
      rw [h0]; positivity
    · show 𝔞.quotientFilling.solidTorusMap (TubeModelGeometry.fillingChartMap (-1) y) = _
      rw [hy]

end MonopoleEquations.GluedChartAtlas
