import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.QuasiChartVolume

theorem isQuasiChart_mono [Fact FrameBoundsOfUniformBounds] {κ : Type} {U : Set RealFourSpace} {e : Frame} {f : RealFourSpace → ℝ} {Λ : κ → RealFourSpace → ℝ} {nj : Prop}
    {u : RealFourSpace} {C C' ε m m' : ℝ} (h : IsQuasiChart U e f Λ nj u C ε m) (hC : C ≤ C') (hm : m ≤ m') :
    IsQuasiChart U e f Λ nj u C' ε m' := by
  obtain ⟨hF⟩ := ‹Fact FrameBoundsOfUniformBounds›
  have hU := @hF Unit 12 (fun _ => ∅)
  obtain ⟨-, -, hFr, hFn, -⟩ := hU
  obtain ⟨φ, e', h0, hs, hm', he, hl, hb, hf, hk, ⟨n, hn, hnm⟩, hΛ⟩ := h
  refine ⟨φ, e', h0, hs, hm', he, hl, hFr _ _ _ _ hC hb, hFn _ _ _ _ hC hf, hk, ⟨n, hn, hnm.trans hm⟩, ?_⟩
  intro a
  obtain ⟨h1, h2, h3⟩ := hΛ a
  exact ⟨h1, hFn _ _ _ _ hC h2, h3⟩

theorem lintegral_volumeDensity_le [Fact OrthogonalComplexStructureFacts] [Fact LIntegralProductFormulas] (e : Frame) (G : ComplexTwoSpace → ℝ≥0∞) (R M : Set ComplexTwoSpace) (K : ℝ) (hK : 0 ≤ K)
    (hR : IsOpen R) (hRM : R ⊆ M) (hI : ∫⁻ u in M, G u < ⊤)
    (hb : ∀ u ∈ R, ENNReal.ofReal (e.volumeDensity (complexPairToRealFourSpace u)) ≤ ENNReal.ofReal K * G u) :
    ∫⁻ x in realFourSpaceToComplexPair ⁻¹' R, ENNReal.ofReal (e.volumeDensity x) ≤ ENNReal.ofReal (K * (∫⁻ u in M, G u).toReal) := by
  obtain ⟨L, hL, hL'⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have hpres := (Fact.out : LIntegralProductFormulas).measurePreserving_realFourSpaceToComplexPair.1
  have hemb : MeasurableEmbedding (realFourSpaceToComplexPair : RealFourSpace → ComplexTwoSpace) := by
    have := L.symm.toHomeomorph.measurableEmbedding
    have h2 : (L.symm.toHomeomorph : RealFourSpace → ComplexTwoSpace) = realFourSpaceToComplexPair := hL'
    rwa [h2] at this
  have hinv : ∀ x : RealFourSpace, complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := fun x => by
    have := L.apply_symm_apply x
    rw [congrFun hL' x, congrFun hL] at this
    exact this
  have hmeas : MeasurableSet (realFourSpaceToComplexPair ⁻¹' R) := hemb.measurable hR.measurableSet
  calc ∫⁻ x in realFourSpaceToComplexPair ⁻¹' R, ENNReal.ofReal (e.volumeDensity x)
      ≤ ∫⁻ x in realFourSpaceToComplexPair ⁻¹' R, ENNReal.ofReal K * G (realFourSpaceToComplexPair x) := by
        refine setLIntegral_mono' hmeas fun x hx => ?_
        have := hb (realFourSpaceToComplexPair x) hx
        rwa [hinv] at this
    _ = ENNReal.ofReal K * ∫⁻ x in realFourSpaceToComplexPair ⁻¹' R, G (realFourSpaceToComplexPair x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K * ∫⁻ u in R, G u := by
        rw [hpres.setLIntegral_comp_preimage_emb hemb G R]
    _ ≤ ENNReal.ofReal K * ∫⁻ u in M, G u := by gcongr
    _ = ENNReal.ofReal (K * (∫⁻ u in M, G u).toReal) := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hI.ne]

end MonopoleEquations.QuasiChartVolume

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.QuasiChartVolume

theorem existsGluedFrame [Fact GluedFrameSmoothOnPotentialDomain] [Fact DeepTubeCarriesModelFrame] [Fact MiddleDomainDepthStable] [Fact GluedFrameCarriedAcrossWalls] [Fact GluedFrameCarriedByFold] [Fact CellPotentialRegularity]
    [Fact CellFrameCarriedBySectorGluing] [Fact MiddlePieceQuasiCharts] [Fact PotentialLeInitialAddConst] [Fact FiniteInitialVolume] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact LIntegralProductFormulas] [Fact FrameBoundsOfUniformBounds] : ExistsGluedFrame := by
  have e1 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : GluedFrameSmoothOnPotentialDomain)
  have e2 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : DeepTubeCarriesModelFrame)
  have e3 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : MiddleDomainDepthStable)
  have e4 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : GluedFrameCarriedAcrossWalls)
  have e5 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : GluedFrameCarriedByFold)
  have e6 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : CellPotentialRegularity)
  have e7 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : CellFrameCarriedBySectorGluing)
  have e8 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : MiddlePieceQuasiCharts)
  have e9 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : PotentialLeInitialAddConst)
  have e10 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : FiniteInitialVolume)
  have e11 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : PotentialsSmooth)
  have e12 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : TubeDepthProperties)
  have e13 : ∀ᶠ c : ConstantChoice in constantChoiceFilter, _ := (Fact.out : DepthFunctionProperties)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] with c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13
  obtain ⟨C1, hC1, h1⟩ := h1
  obtain ⟨C6, hC6, h6⟩ := h6
  obtain ⟨C8, hC8, h8⟩ := h8
  obtain ⟨C9, h9⟩ := h9
  obtain ⟨-, -, hA, -⟩ := h13
  set I : ℝ≥0∞ := ∫⁻ u in genericLocus, ENNReal.ofReal (Real.exp (c.potential 0 u)) with hI
  set K : ℝ := C1 * Real.exp C9 with hK
  have hK0 : 0 ≤ K := by positivity
  have hKI : 0 ≤ K * I.toReal := mul_nonneg hK0 ENNReal.toReal_nonneg
  refine ⟨C1 + C6 + C8 + K * I.toReal, by linarith, ?_⟩
  have hone_le : 1 ≤ C1 + C6 + C8 + K * I.toReal := by linarith
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, eventually_ge_atTop (0 : ℝ)] with L g1 g2 g3 hcarry g5 g6 g7 g8 hL0
  intro g hk hL
  subst hL
  have g3' := g3 g hk rfl
  have g6' := g6 g hk rfl
  have ht : 0 ≤ scaleParameter c g.depth := by
    unfold scaleParameter
    have : 0 ≤ 2 * g.depth + 2 * c.lengthOffset := by linarith
    positivity
  refine ⟨g3'.1, c.gluedFrame g.depth, c.gluedLogVolume g.depth, ?_⟩
  obtain ⟨gs1, gs2, gs3⟩ := g1
  refine
    { smoothOn_potentialDomain := ⟨gs1, gs2⟩
      mem_potentialDomain_of_isShallow := g3'.2.1
      eq_potentialFrame_of_depth_lt := fun u hu hl => ⟨(gs3 u hu).1, ((gs3 u hu).2.2.2.2 hl).1, ((gs3 u hu).2.2.2.2 hl).2⟩
      carries_tubeModel_of_deep := g2
      exists_carry_across_gluing_boundary := hcarry g hk rfl
      exists_carry_fold_cusp := g5 g hk rfl
      cellPotential_compatible := ⟨g6'.1, fun κ hκ => (g6'.2.1 κ hκ).2, g7 g hk rfl⟩
      isQuasiChart_of_isShallow := ?_
      isQuasiChart_cell := ?_
      volume_le := ⟨?_, ?_⟩ }
  · intro u hu hs
    have hprod : 0 ≤ ∏ D, (c.lengthOffset + c.depth D u) := Finset.prod_nonneg fun D _ => by
      have := ((h12 D).1 u hu.1.1).2.1
      linarith
    exact isQuasiChart_mono (g8 g hk rfl u hu hs) (by linarith) (by gcongr; linarith)
  · intro κ h1' h2' h3'
    exact isQuasiChart_mono (g6'.2.2.1 κ h1' h2' h3') (by linarith) (by gcongr; linarith)
  · have hv := lintegral_volumeDensity_le (c.gluedFrame g.depth) (fun u => ENNReal.ofReal (Real.exp (c.potential 0 u))) (c.potentialDomain (scaleParameter c g.depth)) genericLocus K hK0
      ((h11.2.1 _ ht).1) (fun u hu => hu.1) h10 ?_
    · refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
    · intro u hu
      rw [← ENNReal.ofReal_mul hK0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu1 := (gs3 u hu).2.2.2.1
      have hu2 := h9 _ ht u hu
      have : Real.exp (c.potential (scaleParameter c g.depth) u) ≤ Real.exp C9 * Real.exp (c.potential 0 u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      calc (c.gluedFrame g.depth).volumeDensity (complexPairToRealFourSpace u) ≤ C1 * Real.exp (c.potential (scaleParameter c g.depth) u) := hu1
        _ ≤ C1 * (Real.exp C9 * Real.exp (c.potential 0 u)) := by gcongr
        _ = K * Real.exp (c.potential 0 u) := by rw [hK]; ring
  · exact g6'.2.2.2.trans (ENNReal.ofReal_le_ofReal (by linarith))

instance instFactExistsGluedFrame
    [Fact GluedFrameSmoothOnPotentialDomain] [Fact DeepTubeCarriesModelFrame] [Fact MiddleDomainDepthStable] [Fact GluedFrameCarriedAcrossWalls] [Fact GluedFrameCarriedByFold] [Fact CellPotentialRegularity]
    [Fact CellFrameCarriedBySectorGluing] [Fact MiddlePieceQuasiCharts] [Fact PotentialLeInitialAddConst] [Fact FiniteInitialVolume] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact LIntegralProductFormulas] [Fact FrameBoundsOfUniformBounds] : Fact ExistsGluedFrame := ⟨existsGluedFrame⟩

end MonopoleEquations.BubbleGluing
