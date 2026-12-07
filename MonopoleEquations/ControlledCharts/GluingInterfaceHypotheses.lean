import MonopoleEquations.ControlledCharts.TubeStripMembership
open scoped ContDiff Topology Real RealInnerProductSpace Manifold ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

structure GluingInterfaceHypotheses (c : ConstantChoice) (g : GluingData) : Prop where
  params_eq : g.params = c.parameters
  carries_of_mem_deepLocus : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth) → 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D p →
    complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace g.depth D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D)) (c.gluedLogVolume g.depth)
      (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p)
  isSmoothNear_tubeModelPotential : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth) → IsSmoothNear (c.tubeModelPotential (scaleParameter c g.depth) D) p
  gluedMetricOperator_pos_and_invertible : ∀ u ∈ c.potentialDomain (scaleParameter c g.depth), c.gluedMetricOperator g.depth (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ (c.gluedStructureMap g.depth (complexPairToRealFourSpace u)).IsInvertible
  isOpen_potentialDomain : IsOpen (c.potentialDomain (scaleParameter c g.depth))
  normalCoordinateProperties : g.FromNormalizedProperties
  stripProperties : g.NormalizedTubeChartProperties
  middleDomainProperties : g.MiddleDomainProperties
  tubeAtlas : TubeAtlas g.params
  normal_mem_deepLocus : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, g.scaledLogNorm p.1 < 50 → g.normalizedTubeChart D p ∈ g.middleDomain → D ≠ .horizontalDeck →
    g.fromNormalized D p ∈ c.deepLocus D ∧ g.depth / 100 ≤ tubeLogWeight c.initialDepth D (g.fromNormalized D p)
  mem_potentialDomain_of_isShallow : ∀ u ∈ g.middleDomain, IsShallow c (3 / 2 * g.depth) u → u ∈ c.potentialDomain (scaleParameter c g.depth)
  three_mul_errorZoneDepth_lt_depth_div : 3 * errorZoneDepth g.depth < g.depth / 100
  expNegDepth_pos : 0 < g.expNegDepth
  isStripGluingMap_walls : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap
  isStripGluingMap_folds_involutive : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap ∧ g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap ∧ g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap ∧ (∀ p, verticalFoldingMap (verticalFoldingMap p) = p) ∧
    (∀ p, horizontalNegFoldingMap (horizontalNegFoldingMap p) = p) ∧ ∀ p, horizontalGluingMap (horizontalGluingMap p) = p
  tubeModelPotentialsAgreeAcross_walls : TubeModelPotentialsAgreeAcross c g .horizontal .horizontalNegDeck g.normalizedHorizontalGluingMap (-1) ∧ TubeModelPotentialsAgreeAcross c g .horizontalNegDeck .horizontal g.normalizedHorizontalGluingMap (-1) ∧
    TubeModelPotentialsAgreeAcross c g .verticalInvDeck .vertical g.normalizedVerticalGluingMap 1 ∧ TubeModelPotentialsAgreeAcross c g .verticalDeck .verticalDeck g.normalizedVerticalFoldingMap (-1) ∧ TubeModelPotentialsAgreeAcross c g .verticalInv .verticalInv g.normalizedVerticalFoldingMap (-1)

theorem exists_carriesFrameFunctionAt_of_tubeStrip_map [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] {c : ConstantChoice} {g : GluingData} (E : GluingInterfaceHypotheses c g)
    {D D' : TubeFace} (hD : D ≠ .horizontalDeck) (hD' : D' ≠ .horizontalDeck) {mWn Hw : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1)
    (hmaps : ∀ q ∈ g.tubeStrip D 1, mWn q ∈ g.tubeStrip D' 1 ∧ g.fromNormalized D' (mWn q) = Hw (g.fromNormalized D q))
    (hsa : IsShallow c (3 / 2 * g.depth) (g.normalizedTubeChart D p)) (hsb : IsShallow c (3 / 2 * g.depth) (g.normalizedTubeChart D' (mWn p)))
    (hC2 : g.fromNormalized D p ∈ c.deepLocus D → tubeChart c.parameters D (g.fromNormalized D p) ∈ c.potentialDomain (scaleParameter c g.depth) → 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D (g.fromNormalized D p) →
      Hw (g.fromNormalized D p) ∈ c.deepLocus D' → tubeChart c.parameters D' (Hw (g.fromNormalized D p)) ∈ c.potentialDomain (scaleParameter c g.depth) →
      3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D' (Hw (g.fromNormalized D p)) →
      CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D)) (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D')) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D'))
        (realMapOfComplexPairMap Hw) σ (complexPairToRealFourSpace (g.fromNormalized D p))) :
    ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ (g.normalizedTubeChart D p) = g.normalizedTubeChart D' (mWn p) ∧
      (∀ᶠ u in 𝓝 (g.normalizedTubeChart D p), ∃ q ∈ g.tubeStrip D 1, g.normalizedTubeChart D q = u ∧ Φ u = g.normalizedTubeChart D' (mWn q)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) σ (complexPairToRealFourSpace (g.normalizedTubeChart D p)) := by
  have et : ∀ F q, g.normalizedTubeChart F q = tubeChart c.parameters F (g.fromNormalized F q) := fun F q => by simp [GluingData.normalizedTubeChart, E.params_eq]
  obtain ⟨hp', hm'⟩ := hmaps p hp
  obtain ⟨hpd, hpM⟩ := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D hp
  obtain ⟨hqd, hqM⟩ := mem_domain_and_middleDomain_of_mem_tubeStrip g E.middleDomainProperties D' hp'
  obtain ⟨h0, b0⟩ := E.normal_mem_deepLocus D p hpd (by linarith [hp.2.2.2.2.1]) hpM hD
  obtain ⟨h1, b1'⟩ := E.normal_mem_deepLocus D' _ hqd (by linarith [hp'.2.2.2.2.1]) hqM hD'
  have r0 : tubeChart c.parameters D (g.fromNormalized D p) ∈ c.potentialDomain (scaleParameter c g.depth) := by rw [← et]; exact E.mem_potentialDomain_of_isShallow _ hpM hsa
  have r1 : tubeChart c.parameters D' (g.fromNormalized D' (mWn p)) ∈ c.potentialDomain (scaleParameter c g.depth) := by rw [← et]; exact E.mem_potentialDomain_of_isShallow _ hqM hsb
  rw [hm'] at h1 b1' r1
  have hloc : IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) (g.fromNormalized D p) := by
    have := (E.tubeAtlas.tubesAreOpenCharts D).2.2.2 _ hpd.2.2; rwa [E.params_eq] at this
  have hb := E.three_mul_errorZoneDepth_lt_depth_div
  obtain ⟨gi, hg0, hgl, hC⟩ := exists_localInverse_carriesFrameFunctionAt_gluedFrame c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential E.gluedMetricOperator_pos_and_invertible E.isOpen_potentialDomain h0 r0 (by linarith) h1 r1 (by linarith) rfl hloc
    (hC2 h0 r0 (by linarith) h1 r1 (by linarith))
  refine ⟨tubeChart c.parameters D' ∘ Hw ∘ gi, ?_, eventually_exists_mem_tubeStrip_chart_eq c g E.params_eq E.normalCoordinateProperties E.stripProperties E.middleDomainProperties hp (fun q hq => (hmaps q hq).2) hgl, ?_⟩
  · simp only [Function.comp, et, hg0, hm']
  · rw [et]; exact hC

theorem pieceDomain_eq_middleDomain_of_middle (g : GluingData) (i : LabeledPiece) (h : i.1 = .middle) : g.pieceDomain i = g.middleDomain := by
  obtain ⟨i1, i2⟩ := i
  simp only at h; subst h; rfl

theorem relAfterFolds_of_pairGluingSymm (g : GluingData) {a b : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) (h : g.PairGluingSymm a b) :
    g.RelAfterFolds a b :=
  Or.inl (Or.inr ⟨a, b, ⟨ha, rfl⟩, h, ⟨hb, rfl⟩⟩)

theorem relAfterFolds_of_foldGluing (g : GluingData) {a b : LabeledPiece × ComplexTwoSpace} (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) (h : g.FoldGluing a b) :
    g.RelAfterFolds a b :=
  Or.inr ⟨a, b, Or.inl ⟨ha, rfl⟩, h, Or.inl ⟨hb, rfl⟩⟩

theorem normalizedHorizontalGluingMap_apply_apply (g : GluingData) (hq : 0 < g.expNegDepth) (x : ComplexTwoSpace) : g.normalizedHorizontalGluingMap (g.normalizedHorizontalGluingMap x) = x := by
  have hq' : ((g.expNegDepth : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨x1, x2⟩ := x
  simp only [GluingData.normalizedHorizontalGluingMap, map_div₀, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_conj, Prod.mk.injEq, and_true]
  rcases eq_or_ne x1 0 with h | h
  · simp [h]
  · field_simp

def verticalGluingMapInv (q : ComplexTwoSpace) : ComplexTwoSpace := (-q.1⁻¹, (1 - q.2)⁻¹)
def normalizedVerticalGluingMapInv (g : GluingData) (x : ComplexTwoSpace) : ComplexTwoSpace := (-(g.expNegDepth : ℂ) / x.1, (1 - x.2)⁻¹)

theorem verticalGluingMap_verticalGluingMapInv (q : ComplexTwoSpace) : verticalGluingMap (verticalGluingMapInv q) = q := by
  obtain ⟨q1, q2⟩ := q
  simp [verticalGluingMap, verticalGluingMapInv]

theorem verticalGluingMapInv_verticalGluingMap (q : ComplexTwoSpace) : verticalGluingMapInv (verticalGluingMap q) = q := by
  obtain ⟨q1, q2⟩ := q
  simp [verticalGluingMap, verticalGluingMapInv]

theorem normalizedVerticalGluingMap_normalizedVerticalGluingMapInv (g : GluingData) (hq : 0 < g.expNegDepth) (x : ComplexTwoSpace) : g.normalizedVerticalGluingMap (normalizedVerticalGluingMapInv g x) = x := by
  have hq' : ((g.expNegDepth : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨x1, x2⟩ := x
  simp only [GluingData.normalizedVerticalGluingMap, normalizedVerticalGluingMapInv, inv_inv, sub_sub_cancel, Prod.mk.injEq, and_true]
  rcases eq_or_ne x1 0 with h | h
  · simp [h]
  · field_simp

theorem normalizedVerticalGluingMapInv_normalizedVerticalGluingMap (g : GluingData) (hq : 0 < g.expNegDepth) (x : ComplexTwoSpace) : normalizedVerticalGluingMapInv g (g.normalizedVerticalGluingMap x) = x := by
  have hq' : ((g.expNegDepth : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨x1, x2⟩ := x
  simp only [GluingData.normalizedVerticalGluingMap, normalizedVerticalGluingMapInv, sub_sub_cancel, inv_inv, Prod.mk.injEq, and_true]
  rcases eq_or_ne x1 0 with h | h
  · simp [h]
  · field_simp

end MonopoleEquations.TubeGluingMaps
