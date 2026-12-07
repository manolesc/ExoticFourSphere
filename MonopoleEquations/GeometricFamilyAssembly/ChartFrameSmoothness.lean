import MonopoleEquations.GeometricFamilyAssembly.ComplexPairCoordinateCharts
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas
open MonopoleEquations.BubbleGluing
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ}

theorem gluingData_depth_pos (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) : 0 < 𝔞.gluingData.depth :=
  inv_pos.1 (lt_of_lt_of_le (𝔞.collarGeometry.weight_bounds 0 ⟨le_refl _, zero_le_one⟩).1 (𝔞.collarGeometry.weight_bounds 0 ⟨le_refl _, zero_le_one⟩).2.1)

theorem mem_potentialDomain_of_mem_modelFrameRegion (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) {u : ComplexTwoSpace} (hu : u ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) :
    u ∈ c.potentialDomain (scaleParameter c 𝔞.gluingData.depth) := by
  have hL := gluingData_depth_pos 𝔞
  obtain ⟨hMt, ⟨h1, h2⟩, -⟩ := hu
  exact 𝔞.gluedFrameData.mem_potentialDomain_of_isShallow u hMt ⟨by linarith, by linarith⟩

theorem continuous_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.continuous

theorem isOpen_prongChartDomain : IsOpen prongChartDomain := by
  have h0 : Continuous fun x : RealFourSpace => x 0 := by fun_prop
  have h2 : Continuous fun x : RealFourSpace => x 2 := by fun_prop
  exact (isOpen_lt h0.abs continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))

theorem isOpen_chartDomain [Fact OrthogonalComplexStructureFacts] [Fact TopologicalPropertiesHold] [Fact TubeModelGeometry.AdaptedChartFrameProperties] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η)
    (hU : ModelFrameRegionProperties c 𝔞.gluingData) (i : BubbleGluing.ChartKind) : IsOpen (𝔞.chartDomain i) := by
  obtain ⟨-, -, -, hUA, hUC, -⟩ := (Fact.out : TubeModelGeometry.AdaptedChartFrameProperties) (-1)
  cases i
  · exact hU.isOpen.preimage continuous_realFourSpaceToComplexPair
  · exact (((Fact.out : TopologicalPropertiesHold) 𝔞.gluingData 𝔞.isAdmissible).isOpen_pieceDomain (.firstEnd, true)).preimage continuous_realFourSpaceToComplexPair
  · exact (((Fact.out : TopologicalPropertiesHold) 𝔞.gluingData 𝔞.isAdmissible).isOpen_pieceDomain (.secondEnd, true)).preimage continuous_realFourSpaceToComplexPair
  · exact 𝔞.collarGeometry.isOpen_chartDomain
  · exact isOpen_prongChartDomain.inter hUA
  · exact hUC

theorem isLocalDiffeomorphAt_chartMap [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact OrthogonalComplexStructureFacts] [Fact LocalDiffeomorphCriteria]
    (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData) (i : BubbleGluing.ChartKind) (u : RealFourSpace) (hu : u ∈ 𝔞.chartDomain i) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (𝔞.chartMap i) u := by
  obtain ⟨P1, -, P3, -⟩ := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hPi := (Fact.out : ExtendedCoverMapProperties) 𝔞.gluingData 𝔞.isAdmissible 𝔞.extendedCollar.collar 𝔞.modelSpace 𝔞.quotientModel
  cases i
  · have hm : realFourSpaceToComplexPair u ∈ 𝔞.gluingData.pieceDomain (.middle, true) := hu.1
    have hτ := (P1 ((.middle, true), realFourSpaceToComplexPair u) hm (fun _ => hu)).1
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.quotientMap_isLocalDiffeomorphAt _ hτ) (isLocalDiffeomorphAt_comp (𝔞.quotientModel.isQuotientPresentation.isLocalDiffeomorphAt _ _ hm) (isLocalDiffeomorphAt_realFourSpaceToComplexPair u) rfl) rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
  · have hm : realFourSpaceToComplexPair u ∈ 𝔞.gluingData.pieceDomain (.firstEnd, true) := hu
    have hτ := (P1 ((.firstEnd, true), realFourSpaceToComplexPair u) hm (fun h => by cases h)).1
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.quotientMap_isLocalDiffeomorphAt _ hτ) (isLocalDiffeomorphAt_comp (𝔞.quotientModel.isQuotientPresentation.isLocalDiffeomorphAt _ _ hm) (isLocalDiffeomorphAt_realFourSpaceToComplexPair u) rfl) rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
  · have hm : realFourSpaceToComplexPair u ∈ 𝔞.gluingData.pieceDomain (.secondEnd, true) := hu
    have hτ := (P1 ((.secondEnd, true), realFourSpaceToComplexPair u) hm (fun h => by cases h)).1
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.quotientMap_isLocalDiffeomorphAt _ hτ) (isLocalDiffeomorphAt_comp (𝔞.quotientModel.isQuotientPresentation.isLocalDiffeomorphAt _ _ hm) (isLocalDiffeomorphAt_realFourSpaceToComplexPair u) rfl) rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
  · obtain ⟨hZ, hτ, -⟩ := P3 u (Or.inl hu)
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.quotientMap_isLocalDiffeomorphAt _ hτ) (isLocalDiffeomorphAt_comp (hPi.2.2.1 _ hZ) (isLocalDiffeomorphAt_expChart u) rfl) rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
  · obtain ⟨hTP, hpz⟩ := hu
    obtain ⟨hZ, hτ, -⟩ := P3 (𝔞.extendedCollar.collarChart u) (Or.inr ⟨u, hTP, hpz, rfl⟩)
    obtain ⟨t0, t1, t2⟩ := hTP
    have h0 : |u 0| < 11 := by linarith
    have h2 : |u 2| < 11 := by
      rw [abs_lt]; constructor
      · have : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
        linarith
      · linarith
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.quotientMap_isLocalDiffeomorphAt _ hτ) (isLocalDiffeomorphAt_comp (hPi.2.2.1 _ hZ) (isLocalDiffeomorphAt_expChart _) rfl) rfl)
      (isLocalDiffeomorphAt_collarChart 𝔞.extendedCollar u h0 h2) rfl) (Filter.Eventually.of_forall fun _ => rfl)
  · obtain ⟨-, -, -, -, -, hK⟩ := (Fact.out : TubeModelGeometry.TubeAndFillingCharts)
    obtain ⟨-, hloc, -, hn, -⟩ := hK (-1) (Or.inr rfl)
    have hr : (0 : ℝ) < TubeModelGeometry.invTubeRadius ^ 2 := by norm_num [TubeModelGeometry.invTubeRadius]
    have hv : ‖(TubeModelGeometry.fillingChartMap (-1) u).2‖ < 1 := by
      have hu' : ‖TubeModelGeometry.evenCoordsToComplex u‖ < TubeModelGeometry.invTubeRadius ^ 2 := hu
      rw [hn, div_lt_one (by positivity)]; linarith
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (𝔞.quotientFilling.solidTorusMap_isLocalDiffeomorphAt _ _ hv) (hloc u) rfl) (Filter.Eventually.of_forall fun _ => rfl)

theorem contDiff_prongLength_prongEpsilon_prod (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) :
    ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => ((𝔞.collarGeometry.prongLength z.1, 𝔞.collarGeometry.prongEpsilon z.1), z.2)) :=
  ((𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.2.2.1.comp contDiff_fst).prodMk
    (𝔞.collarGeometry.contDiffOn_and_isInvertible.2.2.2.2.2.2.2.2.comp contDiff_fst)).prodMk contDiff_snd

theorem contDiffOn_adaptedFrame [Fact TubeModelGeometry.AdaptedChartFrameProperties] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength z.1) (𝔞.collarGeometry.prongEpsilon z.1) z.2)
      (univ ×ˢ {y | y ∈ prongChartDomain ∧ TubeModelGeometry.evenCoordsToComplex y ≠ 0}) := by
  have F := (Fact.out : TubeModelGeometry.AdaptedChartFrameProperties) (-1)
  have hA := F.2.1
  have hM : MapsTo (fun z : ℝ × RealFourSpace => ((𝔞.collarGeometry.prongLength z.1, 𝔞.collarGeometry.prongEpsilon z.1), z.2)) (univ ×ˢ {y | y ∈ prongChartDomain ∧ TubeModelGeometry.evenCoordsToComplex y ≠ 0})
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ TubeModelGeometry.adaptedDomain) := fun z hz => ⟨⟨(𝔞.collarGeometry.parameter_bounds z.1).1, (𝔞.collarGeometry.parameter_bounds z.1).2.2.1⟩, hz.2.2⟩
  have h1 := hA.comp (contDiff_prongLength_prongEpsilon_prod 𝔞).contDiffOn hM
  exact h1

theorem contDiffOn_fillingFrame [Fact TubeModelGeometry.AdaptedChartFrameProperties] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => TubeModelGeometry.fillingFrame (𝔞.collarGeometry.prongLength z.1) (𝔞.collarGeometry.prongEpsilon z.1) z.2) (univ ×ˢ TubeModelGeometry.fillingDomain) := by
  have F := (Fact.out : TubeModelGeometry.AdaptedChartFrameProperties) (-1)
  have hC := F.2.2.1
  have hM : MapsTo (fun z : ℝ × RealFourSpace => ((𝔞.collarGeometry.prongLength z.1, 𝔞.collarGeometry.prongEpsilon z.1), z.2)) (univ ×ˢ TubeModelGeometry.fillingDomain)
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ univ) := fun z _ => ⟨⟨(𝔞.collarGeometry.parameter_bounds z.1).1, (𝔞.collarGeometry.parameter_bounds z.1).2.2.1⟩, mem_univ _⟩
  have h1 := hC.comp (contDiff_prongLength_prongEpsilon_prod 𝔞).contDiffOn hM
  exact h1

theorem contDiffOn_chartFrame_and_isInvertible [Fact TubeModelGeometry.AdaptedChartFrameProperties] (𝔞 : BubbleGluing.AssemblyData c C₁ C₀ C R η) (i : BubbleGluing.ChartKind) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝔞.chartFrame i z.1 z.2) (univ ×ˢ 𝔞.chartDomain i) ∧
      ∀ s, ∀ u ∈ 𝔞.chartDomain i, (𝔞.chartFrame i s u).IsInvertible := by
  obtain ⟨-, -, -, -, -, h6⟩ := (Fact.out : TubeModelGeometry.AdaptedChartFrameProperties) (-1)
  cases i
  · have hs := 𝔞.gluedFrameData.smoothOn_potentialDomain.1
    exact ⟨(hs.contDiffOn.mono fun u hu => mem_potentialDomain_of_mem_modelFrameRegion 𝔞 hu).comp contDiff_snd.contDiffOn fun z hz => hz.2,
      fun s u hu => hs.isInvertible u (mem_potentialDomain_of_mem_modelFrameRegion 𝔞 hu)⟩
  · have hs := 𝔞.gluedFrameData.cellPotential_compatible.1
    exact ⟨hs.contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2, fun s u hu => hs.isInvertible u hu⟩
  · have hs := 𝔞.gluedFrameData.cellPotential_compatible.1
    exact ⟨hs.contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2, fun s u hu => hs.isInvertible u hu⟩
  · exact ⟨𝔞.collarGeometry.contDiffOn_and_isInvertible.1, 𝔞.collarGeometry.contDiffOn_and_isInvertible.2.1⟩
  · exact ⟨contDiffOn_adaptedFrame 𝔞, fun s u hu => (h6 _ _ (𝔞.collarGeometry.parameter_bounds s).1 (𝔞.collarGeometry.parameter_bounds s).2.2.1).1.isInvertible u hu.2⟩
  · exact ⟨contDiffOn_fillingFrame 𝔞, fun s u _ => (h6 _ _ (𝔞.collarGeometry.parameter_bounds s).1 (𝔞.collarGeometry.parameter_bounds s).2.2.1).2.1.isInvertible u (mem_univ _)⟩

end MonopoleEquations.GluedChartAtlas
