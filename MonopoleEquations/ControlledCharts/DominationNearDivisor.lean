import MonopoleEquations.ControlledCharts.DepthFaceChartExpansion
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem eventually_dominates_depth_near_divisor [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact LogSumSqExtendsAcrossDivisor]
    {c : ConstantChoice} (hL : TubeDepthPropertiesFor c) (hDB : DepthFunctionPropertiesFor c) (hC : CornerChartPropertiesFor c) (hT : TubeChartPropertiesFor c.parameters) (hs1 : 1 ≤ c.initialDepth) (D : TubeFace)
    {w0 : ℂ} (hw0 : w0 ≠ 0) (hw1 : w0 ≠ 1) :
    ∃ C, ∀ᶠ p in 𝓝 ((0, w0) : ComplexTwoSpace), p ∈ c.deepLocus D → ∀ E,
      Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) := by
  obtain ⟨hM, -, hM1, hW1, hloc, hev⟩ := (hT D).1 w0 hw0 hw1
  obtain ⟨uh, huh⟩ := (Fact.out : LogSumSqExtendsAcrossDivisor) D
  obtain ⟨hsu, hpu, hevu⟩ := huh w0 hw0 hw1
  have htP : tubeCoordChange c.parameters D (0, w0) = (0, w0) := by
    simp only [tubeCoordChange, hM1, hW1, zero_mul]
  obtain ⟨W, hWp, hWo, hPW⟩ := _root_.eventually_nhds_iff.1 hev
  set Ψ := hloc.localInverse with hΨdef
  have hS : IsOpen Ψ.source := Ψ.open_source
  have hPS : ((0, w0) : ComplexTwoSpace) ∈ Ψ.source := by
    have := hloc.localInverse_mem_source; rwa [htP] at this
  have hmemT : ((0, w0) : ComplexTwoSpace) ∈ Ψ.target := hloc.localInverse_mem_target
  have hΨ0 : Ψ (0, w0) = (0, w0) := by
    have := hloc.localInverse_left_inv hmemT; rwa [htP] at this
  have hR : ∀ q ∈ Ψ.source, tubeCoordChange c.parameters D (Ψ q) = q := fun q hq => hloc.localInverse_right_inv hq
  have hL2 : ∀ p ∈ Ψ.target, Ψ (tubeCoordChange c.parameters D p) = p := fun p hp => hloc.localInverse_left_inv hp
  have hcd : ContDiffOn ℝ ∞ Ψ Ψ.source := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_toFun
  have hΨs : IsSmoothNear Ψ (0, w0) := by
    filter_upwards [hS.mem_nhds hPS] with y hy; exact hcd.contDiffAt (hS.mem_nhds hy)
  have hWp' : ∀ p ∈ W, p.1 ≠ 0 → tubeChart c.parameters D p = faceChart D (tubeCoordChange c.parameters D p) := fun p hp h1 => (hWp p hp h1).2.2.2
  choose a G hG hrep using exists_depth_faceChart_eq_logNorm_add_smooth hL hDB hC hs1 D hw0 hw1 hM hM1 Ψ Ψ.source W hR hWp' hΨs hΨ0
  have hOev : ∀ q, q ∈ Ψ.source → q.1 ≠ 0 → Ψ q ∈ c.deepLocus D → Ψ q ∈ W →
      ∀ᶠ q' in 𝓝 q, q' ∈ Ψ.source ∧ q'.1 ≠ 0 ∧ Ψ q' ∈ c.deepLocus D ∧ Ψ q' ∈ W := by
    intro q hq hq1 hD hW
    have hc : ContinuousAt Ψ q := hcd.continuousOn.continuousAt (hS.mem_nhds hq)
    filter_upwards [hS.mem_nhds hq, continuous_fst.continuousAt.eventually_ne hq1,
      hc.preimage_mem_nhds ((properties_of_depthFunctionPropertiesFor hDB D).2.2.2.1.mem_nhds hD), hc.preimage_mem_nhds (hWo.mem_nhds hW)]
      with q' h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hcH : ContinuousAt (complexSecondDeriv (uh ∘ realFourSpaceToComplexPair)) (complexPairToRealFourSpace (0, w0)) :=
    ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (isSmoothNear_comp_realFourSpaceToComplexPair_apply hsu)).self_of_nhds.continuousAt
  have hcL : ∀ E, ContinuousAt (complexSecondDeriv (G E ∘ realFourSpaceToComplexPair)) (complexPairToRealFourSpace (0, w0)) := fun E =>
    ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (isSmoothNear_comp_realFourSpaceToComplexPair_apply (hG E))).self_of_nhds.continuousAt
  obtain ⟨C, -, hCev⟩ := exists_eventually_dominates_of_inner_pos hcH (fun v hv => hpu.1.2 v hv) hcL
  have hq : ∀ᶠ q in 𝓝 ((0, w0) : ComplexTwoSpace), (∀ E, Dominates C (complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q)) (complexSecondDeriv (G E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q))) ∧
      (q.1 ≠ 0 → complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) = complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q)) ∧
      (q.1 ≠ 0 → IsHolomorphicWithSignAt (faceChart D) 1 q) ∧ (∀ E, IsSmoothNear (G E) q) ∧ q ∈ Ψ.source := by
    filter_upwards [eventually_nhds_comp_complexPairToRealFourSpace_of_image (P := fun x => ∀ E, Dominates C (complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) x) (complexSecondDeriv (G E ∘ realFourSpaceToComplexPair) x)) hCev, hevu, hev,
      Filter.eventually_all.2 fun E => eventually_isSmoothNear (hG E), hS.mem_nhds hPS] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, fun h => (h3 h).2.1, h4, h5⟩
  have hct : ContinuousAt (tubeCoordChange c.parameters D) (0, w0) :=
    (contMDiffAt_iff_contDiffAt.1 hloc.contMDiffAt).continuousAt
  have htend : Tendsto (tubeCoordChange c.parameters D) (𝓝 ((0, w0) : ComplexTwoSpace)) (𝓝 ((0, w0) : ComplexTwoSpace)) := by
    have := hct.tendsto; rwa [htP] at this
  have hMc : ContinuousAt (tubeCoordChangeFactor c.parameters D) (0, w0) := hM.self_of_nhds.continuousAt
  refine ⟨C, ?_⟩
  filter_upwards [htend.eventually hq, hWo.mem_nhds hPW, Ψ.open_target.mem_nhds hmemT,
    hMc.eventually_ne (by rw [hM1]; exact one_ne_zero)] with p hp1 hpW hpT hpM
  intro hpD E
  set q := tubeCoordChange c.parameters D p with hqdef
  have hq1 : q.1 ≠ 0 := mul_ne_zero hpD.1 hpM
  have hqS : q ∈ Ψ.source := hp1.2.2.2.2
  have hqΨ : Ψ q = p := hL2 p hpT
  have hu : tubeChart c.parameters D p = faceChart D q := hWp' p hpW hpD.1
  have hpdom : p ∈ tubeDomain c.parameters D := (hWp p hpW hpD.1).2.2.1
  have hMp : faceChart D q ∈ genericLocus := hu ▸ (hDB.1.tubesAreOpenCharts D).2.1 hpdom
  have hHol : IsHolomorphicWithSignAt (faceChart D) 1 q := hp1.2.2.1 hq1
  have hinv := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ q ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ q hHol).1).2.2
  have hSF : IsSmoothNear logSumSqTwoForms (faceChart D q) := ((Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 _ hMp).1
  have hSL : IsSmoothNear (c.depth E) (faceChart D q) := ((hL E).1 _ hMp).1
  have hF := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential logSumSqTwoForms (faceChart D) 1 q hHol hSF
  have hl := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.depth E) (faceChart D) 1 q hHol hSL
  have eF : complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) =
      adjointConj (fderiv ℝ (realMapOfComplexPairMap (faceChart D)) (complexPairToRealFourSpace q)) (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D q))) := by
    rw [← hp1.2.1 hq1, hF.2.2.1, hF.2.1]
  have hcong : complexSecondDeriv (c.depth E ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) =
      complexSecondDeriv (fun y => a E * logNorm (realFourSpaceToComplexPair y).1 + G E (realFourSpaceToComplexPair y)) (complexPairToRealFourSpace q) := by
    refine ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq ?_).self_of_nhds
    have := eventually_comp_realFourSpaceToComplexPair (hOev q hqS hq1 (by rw [hqΨ]; exact hpD) (by rw [hqΨ]; exact hpW))
    filter_upwards [this] with y ⟨h1, h2, h3, h4⟩
    exact hrep E (realFourSpaceToComplexPair y) h1 h2 h3 h4
  have hs1' := isSmoothNear_and_complexSecondDeriv_logNorm_eq_zero (a E) (x := complexPairToRealFourSpace q) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hq1)
  have hs2 : IsSmoothNear (G E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) := isSmoothNear_comp_realFourSpaceToComplexPair_apply (hp1.2.2.2.1 E)
  have hadd : complexSecondDeriv (fun y => a E * logNorm (realFourSpaceToComplexPair y).1 + G E (realFourSpaceToComplexPair y)) (complexPairToRealFourSpace q) =
      complexSecondDeriv (fun y => a E * logNorm (realFourSpaceToComplexPair y).1) (complexPairToRealFourSpace q) + complexSecondDeriv (G E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) :=
    ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub hs1'.1 hs2).1
  have eL : complexSecondDeriv (G E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) =
      adjointConj (fderiv ℝ (realMapOfComplexPairMap (faceChart D)) (complexPairToRealFourSpace q)) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D q))) := by
    rw [← hl.2.1, ← hl.2.2.1, hcong, hadd, hs1'.2, zero_add]
  have hd := hp1.1 E
  rw [eF, eL] at hd
  rw [hu]
  exact dominates_of_dominates_adjointConj hinv hd

end MonopoleEquations.DepthFunctionDomination
