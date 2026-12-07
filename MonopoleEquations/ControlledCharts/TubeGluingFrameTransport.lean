import MonopoleEquations.ControlledCharts.GluingInterfaceHypotheses
open scoped ContDiff Topology Real RealInnerProductSpace Manifold ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

theorem mem_pieceDomain_of_tubeGluing (g : GluingData) {D D' : TubeFace} {flip : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {x y : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' flip W x y) :
    x.2 ∈ g.pieceDomain x.1 ∧ y.2 ∈ g.pieceDomain y.1 :=
  ⟨by rw [pieceDomain_eq_middleDomain_of_middle g _ h.1]; exact h.2.2.2.1, by rw [pieceDomain_eq_middleDomain_of_middle g _ h.2.1]; exact h.2.2.2.2.1⟩

section
variable [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] {c : ConstantChoice} {g : GluingData} (E : GluingInterfaceHypotheses c g)
include E

theorem exists_carriesFrameFunctionAt_of_tubeGluing {D D' : TubeFace} (hD : D ≠ .horizontalDeck) (hD' : D' ≠ .horizontalDeck) {flip : Bool} {mWn Hw : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ}
    (hmaps : ∀ q ∈ g.tubeStrip D 1, mWn q ∈ g.tubeStrip D' 1 ∧ g.fromNormalized D' (mWn q) = Hw (g.fromNormalized D q))
    (hwall : TubeModelPotentialsAgreeAcross c g D D' Hw σ) {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' flip (fun p p' => p' = mWn p) a b)
    (hsa : IsShallow c (3 / 2 * g.depth) a.2) (hsb : IsShallow c (3 / 2 * g.depth) b.2) :
    ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧ (∀ᶠ u in 𝓝 a.2, g.TubeGluing D D' flip (fun p p' => p' = mWn p) (a.1, u) (b.1, Φ u)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) σ (complexPairToRealFourSpace a.2) := by
  obtain ⟨ia, ua⟩ := a
  obtain ⟨ib, ub⟩ := b
  obtain ⟨ha1, hb1, hb2, haM, hbM, p, hpd, p', hp'd, hpa, hp'b, hlr, rfl⟩ := h
  simp only at hpa hp'b haM hbM hsa hsb ⊢
  subst hpa hp'b
  have hp : p ∈ g.tubeStrip D 1 := mem_tubeStrip_one_of_scaledLogNorm_lt_one g E.middleDomainProperties D hpd haM hlr
  obtain ⟨Φ, hΦ0, hrel, hC⟩ := exists_carriesFrameFunctionAt_of_tubeStrip_map E hD hD' hp hmaps hsa hsb
    (fun h0 r0 _ h1 r1 b1' => carriesFrameFunctionAt_potentialFrame_of_pullback c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential h1 r1 b1' (hwall _ h0 h1 r0 r1))
  refine ⟨Φ, hΦ0, ?_, hC⟩
  filter_upwards [hrel] with u hu
  obtain ⟨q, hq, hqu, hΦu⟩ := hu
  have m1 := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D hq
  have m2 := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D' (hmaps q hq).1
  exact ⟨ha1, hb1, hb2, hqu ▸ m1.2, hΦu ▸ m2.2, q, m1.1, mWn q, m2.1, hqu, hΦu.symm, hq.2.2.2.2.1, rfl⟩

theorem exists_carriesFrameFunctionAt_of_tubeGluing_symm {D D' : TubeFace} (hD : D ≠ .horizontalDeck) (hD' : D' ≠ .horizontalDeck) {flip : Bool} {mW mWn Hw : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ}
    (hinv : ∀ q, mW (mWn q) = q) (hleft : ∀ p, mWn (mW p) = p) (hmap : ∀ q ∈ g.tubeStrip D 1, mW q ∈ g.tubeStrip D' 1)
    (hmaps : ∀ q ∈ g.tubeStrip D' 1, mWn q ∈ g.tubeStrip D 1 ∧ g.fromNormalized D (mWn q) = Hw (g.fromNormalized D' q))
    (hC2 : ∀ p0, p0 ∈ c.deepLocus D' → tubeChart c.parameters D' p0 ∈ c.potentialDomain (scaleParameter c g.depth) → 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D' p0 →
      Hw p0 ∈ c.deepLocus D → tubeChart c.parameters D (Hw p0) ∈ c.potentialDomain (scaleParameter c g.depth) → 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D (Hw p0) →
      CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D')) (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D')) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D))
        (realMapOfComplexPairMap Hw) σ (complexPairToRealFourSpace p0))
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' flip (fun p p' => p' = mW p) b a)
    (hsa : IsShallow c (3 / 2 * g.depth) a.2) (hsb : IsShallow c (3 / 2 * g.depth) b.2) :
    ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧ (∀ᶠ u in 𝓝 a.2, g.TubeGluing D D' flip (fun p p' => p' = mW p) (b.1, Φ u) (a.1, u)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) σ (complexPairToRealFourSpace a.2) := by
  obtain ⟨ia, ua⟩ := a
  obtain ⟨ib, ub⟩ := b
  obtain ⟨hb1, ha1, ha2, hbM, haM, p, hpd, p', hp'd, hpb, hp'a, hlr, rfl⟩ := h
  simp only at hpb hp'a haM hbM hsa hsb ⊢
  subst hpb hp'a
  have hp : p ∈ g.tubeStrip D 1 := mem_tubeStrip_one_of_scaledLogNorm_lt_one g E.middleDomainProperties D hpd hbM hlr
  have hp' := hmap p hp
  have hsb' : IsShallow c (3 / 2 * g.depth) (g.normalizedTubeChart D (mWn (mW p))) := by rw [hleft]; exact hsb
  obtain ⟨Φ, hΦ0, hrel, hC⟩ := exists_carriesFrameFunctionAt_of_tubeStrip_map E hD' hD hp' hmaps hsa hsb'
    (fun h0 r0 b0 h1 r1 b1' => hC2 _ h0 r0 b0 h1 r1 b1')
  refine ⟨Φ, by rw [hΦ0, hleft], ?_, hC⟩
  filter_upwards [hrel] with u hu
  obtain ⟨q, hq, hqu, hΦu⟩ := hu
  have m1 := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D' hq
  have m2 := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D (hmaps q hq).1
  exact ⟨hb1, ha1, ha2, hΦu ▸ m2.2, hqu ▸ m1.2, mWn q, m2.1, q, m1.1, hΦu.symm, hqu, (hmaps q hq).1.2.2.2.2.1,
    (hinv q).symm⟩

theorem carriesFrameFunctionAt_normalizedVerticalGluingMapInv [Fact HolomorphicMapCalculus] {p0 : ComplexTwoSpace} (h0 : p0 ∈ c.deepLocus .vertical) (r0 : tubeChart c.parameters .vertical p0 ∈ c.potentialDomain (scaleParameter c g.depth))
    (b0 : 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth .vertical p0) (h1 : normalizedVerticalGluingMapInv g p0 ∈ c.deepLocus .verticalInvDeck)
    (r1 : tubeChart c.parameters .verticalInvDeck (normalizedVerticalGluingMapInv g p0) ∈ c.potentialDomain (scaleParameter c g.depth)) (b1' : 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth .verticalInvDeck (normalizedVerticalGluingMapInv g p0)) :
    CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth .vertical)) (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth .verticalInvDeck)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth .vertical)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth .verticalInvDeck))
      (realMapOfComplexPairMap (normalizedVerticalGluingMapInv g)) 1 (complexPairToRealFourSpace p0) := by
  have hr : g.normalizedVerticalGluingMap (normalizedVerticalGluingMapInv g p0) = p0 := normalizedVerticalGluingMap_normalizedVerticalGluingMapInv g E.expNegDepth_pos p0
  have Cf := carriesFrameFunctionAt_potentialFrame_of_pullback c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential (Hw := g.normalizedVerticalGluingMap) (p0 := normalizedVerticalGluingMapInv g p0) (D := .verticalInvDeck) (D' := .vertical) (σ := 1)
    (by rw [hr]; exact h0) (by rw [hr]; exact r0) (by rw [hr]; exact b0)
    (E.tubeModelPotentialsAgreeAcross_walls.2.2.1 _ h1 (by rw [hr]; exact h0) r1 (by rw [hr]; exact r0))
  have hx : realMapOfComplexPairMap g.normalizedVerticalGluingMap (complexPairToRealFourSpace (normalizedVerticalGluingMapInv g p0)) = complexPairToRealFourSpace p0 := by rw [realMapOfComplexPairMap_apply, hr]
  have hsm : IsSmoothNear (realMapOfComplexPairMap (normalizedVerticalGluingMapInv g)) (complexPairToRealFourSpace p0) := by
    have han : AnalyticAt ℂ (normalizedVerticalGluingMapInv g) (realFourSpaceToComplexPair (complexPairToRealFourSpace p0)) := by
      rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
      show AnalyticAt ℂ (fun x : ComplexTwoSpace => (-((g.expNegDepth : ℝ) : ℂ) / x.1, (1 - x.2)⁻¹)) p0
      exact (analyticAt_const.div analyticAt_fst h0.1).prod
        ((analyticAt_const.sub analyticAt_snd).inv (sub_ne_zero.mpr (Ne.symm h0.2.2.1)))
    exact ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt han).1
  have := (Fact.out : CarriesFrameFunctionProperties).symm Cf (ψ := realMapOfComplexPairMap (normalizedVerticalGluingMapInv g)) (by rw [hx]; exact hsm)
    (by rw [hx, realMapOfComplexPairMap_apply])
    (Eventually.of_forall fun y => by
      simp only [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace, normalizedVerticalGluingMap_normalizedVerticalGluingMapInv g E.expNegDepth_pos, complexPairToRealFourSpace_realFourSpaceToComplexPair])
    (eventually_potentialFrame_tubeModel_isInvertible c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential h1 r1 b1') (by rw [hx]; exact eventually_potentialFrame_tubeModel_isInvertible c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential h0 r0 b0)
  rwa [hx] at this

end

end MonopoleEquations.TubeGluingMaps
