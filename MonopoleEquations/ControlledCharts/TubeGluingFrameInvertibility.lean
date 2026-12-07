import MonopoleEquations.ControlledCharts.TubeGluingMapCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

theorem eventually_nhds_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] {P : ComplexTwoSpace → Prop} {z : ComplexTwoSpace} (h : ∀ᶠ u in 𝓝 z, P u) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace z), P (realFourSpaceToComplexPair y) := by
  have ht : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace z)) (𝓝 z) := by
    have := (continuous_realFourSpaceToComplexPair).tendsto (complexPairToRealFourSpace z); rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
  exact ht.eventually h

theorem eventually_gluedFrame_isInvertible [Fact OrthogonalComplexStructureFacts] [Fact FrameOfMetricCalculus] (c : ConstantChoice) (L : ℝ)
    (hS : ∀ u ∈ c.potentialDomain (scaleParameter c L), c.gluedMetricOperator L (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ (c.gluedStructureMap L (complexPairToRealFourSpace u)).IsInvertible)
    (hO : IsOpen (c.potentialDomain (scaleParameter c L))) {u : ComplexTwoSpace} (hu : u ∈ c.potentialDomain (scaleParameter c L)) :
    ∀ᶠ y in 𝓝 (complexPairToRealFourSpace u), (c.gluedFrame L y).IsInvertible := by
  filter_upwards [eventually_nhds_complexPairToRealFourSpace (hO.mem_nhds hu)] with y hy
  have h := hS _ hy
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
  exact ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric h.2 h.1.1).1

section
variable [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] (c : ConstantChoice) (L : ℝ)
  (hM : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c L) → 3 * errorZoneDepth L < tubeLogWeight c.initialDepth D p →
    complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L)
      (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p))
  (hsmooth : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c L) → IsSmoothNear (c.tubeModelPotential (scaleParameter c L) D) p)
include hM hsmooth

theorem eventually_potentialFrame_tubeModel_isInvertible {D : TubeFace} {p : ComplexTwoSpace} (h0 : p ∈ c.deepLocus D) (r0 : tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c L))
    (b0 : 3 * errorZoneDepth L < tubeLogWeight c.initialDepth D p) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D) y).IsInvertible :=
  eventually_isInvertible_potentialFrame (isSmoothNear_comp_realFourSpaceToComplexPair (hsmooth D p h0 r0)) (hM D p h0 r0 b0).1

theorem carriesFrameFunctionAt_potentialFrame_of_pullback {D D' : TubeFace} {Hw : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p0 : ComplexTwoSpace}
    (h1 : Hw p0 ∈ c.deepLocus D') (r1 : tubeChart c.parameters D' (Hw p0) ∈ c.potentialDomain (scaleParameter c L)) (b1' : 3 * errorZoneDepth L < tubeLogWeight c.initialDepth D' (Hw p0))
    (hW : IsHolomorphicWithSignAt Hw σ p0 ∧ c.tubeModelPotential (scaleParameter c L) D =ᶠ[𝓝 p0] volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D') Hw) :
    CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D')) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D')) (realMapOfComplexPairMap Hw) σ
      (complexPairToRealFourSpace p0) :=
  (Fact.out : CarriesFrameFunctionProperties).potentialFrame_of_holomorphic_pullback _ _ Hw σ p0 hW.1 (hsmooth D' _ h1 r1) hW.2 (hM D' _ h1 r1 b1').1

theorem exists_localInverse_carriesFrameFunctionAt_gluedFrame
    (hS : ∀ u ∈ c.potentialDomain (scaleParameter c L), c.gluedMetricOperator L (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ (c.gluedStructureMap L (complexPairToRealFourSpace u)).IsInvertible)
    (hO : IsOpen (c.potentialDomain (scaleParameter c L)))
    {D D' : TubeFace} {Hw : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p0 p1 : ComplexTwoSpace}
    (h0 : p0 ∈ c.deepLocus D) (r0 : tubeChart c.parameters D p0 ∈ c.potentialDomain (scaleParameter c L)) (b0 : 3 * errorZoneDepth L < tubeLogWeight c.initialDepth D p0)
    (h1 : p1 ∈ c.deepLocus D') (r1 : tubeChart c.parameters D' p1 ∈ c.potentialDomain (scaleParameter c L)) (b1' : 3 * errorZoneDepth L < tubeLogWeight c.initialDepth D' p1)
    (hp : Hw p0 = p1) (hloc : IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) p0)
    (C2 : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D')) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D'))
      (realMapOfComplexPairMap Hw) σ (complexPairToRealFourSpace p0)) :
    ∃ gi : ComplexTwoSpace → ComplexTwoSpace, gi (tubeChart c.parameters D p0) = p0 ∧ (∀ᶠ y in 𝓝 p0, gi (tubeChart c.parameters D y) = y) ∧
      CarriesFrameFunctionAt (c.gluedFrame L) (c.gluedFrame L) (c.gluedLogVolume L) (c.gluedLogVolume L) (realMapOfComplexPairMap (tubeChart c.parameters D' ∘ Hw ∘ gi)) σ (complexPairToRealFourSpace (tubeChart c.parameters D p0)) := by
  obtain ⟨gi, hg0, hgl, hgr, hgs⟩ := exists_local_inverse_of_isSmoothLocalDiffeomorphAt hloc
  have CA := (Fact.out : CarriesFrameFunctionProperties)
  refine ⟨gi, hg0, hgl, ?_⟩
  have C1 := (hM D p0 h0 r0 b0).2
  have hPd := eventually_potentialFrame_tubeModel_isInvertible c L hM hsmooth h0 r0 b0
  have hE := eventually_gluedFrame_isInvertible c L hS hO r0
  have hφx : realMapOfComplexPairMap (tubeChart c.parameters D) (complexPairToRealFourSpace p0) = complexPairToRealFourSpace (tubeChart c.parameters D p0) := realMapOfComplexPairMap_apply _ _
  have C1' : CarriesFrameFunctionAt (c.gluedFrame L) (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (realMapOfComplexPairMap gi) 1
      (complexPairToRealFourSpace (tubeChart c.parameters D p0)) := by
    have hev : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace (tubeChart c.parameters D p0)), realMapOfComplexPairMap (tubeChart c.parameters D) (realMapOfComplexPairMap gi y) = y := by
      filter_upwards [eventually_nhds_complexPairToRealFourSpace hgr] with y hy
      simp only [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace, hy, complexPairToRealFourSpace_realFourSpaceToComplexPair]
    have := CA.symm C1 (ψ := realMapOfComplexPairMap gi) (by rw [hφx]; exact isSmoothNear_realMapOfComplexPairMap hgs)
      (by rw [hφx, realMapOfComplexPairMap_apply, hg0]) (by rw [hφx]; exact hev) hPd (by rw [hφx]; exact hE)
    rwa [hφx] at this
  have e1 : realMapOfComplexPairMap gi (complexPairToRealFourSpace (tubeChart c.parameters D p0)) = complexPairToRealFourSpace p0 := by rw [realMapOfComplexPairMap_apply, hg0]
  have C12 := CA.trans C1' (by rw [e1]; exact C2) (by rw [e1]; exact hPd)
  have e2 : (realMapOfComplexPairMap Hw ∘ realMapOfComplexPairMap gi) (complexPairToRealFourSpace (tubeChart c.parameters D p0)) = complexPairToRealFourSpace p1 := by
    simp only [Function.comp, realMapOfComplexPairMap_apply, hg0, hp]
  have C3 := (hM D' p1 h1 r1 b1').2
  have C123 := CA.trans C12 (by rw [e2]; exact C3) (by rw [e2]; exact eventually_potentialFrame_tubeModel_isInvertible c L hM hsmooth h1 r1 b1')
  have hc : realMapOfComplexPairMap (tubeChart c.parameters D') ∘ (realMapOfComplexPairMap Hw ∘ realMapOfComplexPairMap gi) = realMapOfComplexPairMap (tubeChart c.parameters D' ∘ Hw ∘ gi) := by
    rw [realMapOfComplexPairMap_comp, realMapOfComplexPairMap_comp]
  rw [hc, one_mul, mul_one] at C123
  exact C123

end

end MonopoleEquations.TubeGluingMaps
