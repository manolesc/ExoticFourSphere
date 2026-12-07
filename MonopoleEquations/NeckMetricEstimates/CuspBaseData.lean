import MonopoleEquations.NeckMetricEstimates.BaseDataCoordinateIdentities
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem baseMapLift_add_zero_shift (φ : ℂ → ℂ) (y : RealFourSpace) : BubblingData.baseMapLift φ y + complexPairToRealFourSpace (((0:ℝ):ℂ) * Complex.I, 0) = BubblingData.baseMapLift φ y := by
  simp [complexPairToRealFourSpace]

theorem baseMapLift_id : BubblingData.baseMapLift id = id := funext baseMapLift_id_apply

theorem baseGeometry_of_standingHypotheses {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) : BaseGeometry K.constants K.gluing D K.baseData CB :=
  hH.2.2.2.2.2.2.2

theorem withBaseData_isUniformlyPositive_iff_and_carries [Fact CovariantUnderBaseDataChange] {K : BubblingData} {D D' : HolomorphicFibreData} {b b' : ℂ → ℝ} {φ : ℂ → ℂ} {p : ℝ} {x : RealFourSpace} {c : ℝ}
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b').IsRegularPoint p 0 (BubblingData.baseMapLift φ x))
    (hBC : CarriesHolomorphicallyAt D D' φ (realFourSpaceToComplexPair x).2) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b' (φ y) = b y) :
    ((K.withBaseData D b).IsUniformlyPositive p 0 x c ↔ (K.withBaseData D' b').IsUniformlyPositive p 0 (BubblingData.baseMapLift φ x) c) ∧ ((K.withBaseData D b).IsUniformlyPositive p 0 x c →
      CarriesFrameFunctionAtPoint ((K.withBaseData D b).frame p 0) ((K.withBaseData D' b').frame p 0) ((K.withBaseData D b).logVolumeRatio p 0) ((K.withBaseData D' b').logVolumeRatio p 0) (BubblingData.baseMapLift φ) 1 x) := by
  have h := (Fact.out : CovariantUnderBaseDataChange) K D D' b b' φ p x 0 c hN h1 h2 hBC hb
  simp only [baseMapLift_add_zero_shift] at h
  exact ⟨h.2.1, h.2.2⟩

theorem withBaseData_isUniformlyPositive_iff_and_carries_id [Fact CovariantUnderBaseDataChange] {K : BubblingData} {D D' : HolomorphicFibreData} {b : ℂ → ℝ} {p : ℝ} {x : RealFourSpace} {c : ℝ}
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b).IsRegularPoint p 0 x) (hBC : CarriesHolomorphicallyAt D D' id (realFourSpaceToComplexPair x).2) :
    ((K.withBaseData D b).IsUniformlyPositive p 0 x c ↔ (K.withBaseData D' b).IsUniformlyPositive p 0 x c) ∧ ((K.withBaseData D b).IsUniformlyPositive p 0 x c →
      CarriesFrameFunctionAtPoint ((K.withBaseData D b).frame p 0) ((K.withBaseData D' b).frame p 0) ((K.withBaseData D b).logVolumeRatio p 0) ((K.withBaseData D' b).logVolumeRatio p 0) id 1 x) := by
  have h := withBaseData_isUniformlyPositive_iff_and_carries (c := c) hN h1 (by rwa [baseMapLift_id_apply]) hBC (Eventually.of_forall fun y => rfl)
  rw [baseMapLift_id_apply, baseMapLift_id] at h
  exact h

theorem exists_cuspBaseData_of_standingHypotheses [Fact StandingHypothesesConsequences] {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) {z : ℂ}
    (hz : z ∈ K.gluing.cuspComplement) (hb : CB ≤ K.baseData.depth z) : ∃ j k : ℤ, ∀ σ, ∃ ζ : ℂ → ℂ, IsSmoothNear ζ z ∧
      (∀ᶠ y in 𝓝 z, K.baseData.depth y = -2 * (ζ y).re ∧ (Complex.exp (ζ y) = conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)) ∨
        Complex.exp (-ζ y) = conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)))) ∧
      CarriesHolomorphicallyAt (K.baseData.baseData σ) (cuspBaseData K ζ K.baseData.depth) id z := by
  have hB := baseGeometry_of_standingHypotheses hH
  obtain ⟨-, -, -, -, h13, -⟩ := ((Fact.out : StandingHypothesesConsequences) K D CB hH).1 z hz
  have hne : K.baseData.depth z ≠ 0 := by have := hH.2.2.2.1; linarith
  obtain ⟨j, k, hjk⟩ := h13 hne
  refine ⟨j, k, fun σ => ?_⟩
  obtain ⟨ζ, hζ, hev, hBC⟩ := hB.exists_cusp_coord_of_le_depth σ j k z hjk hb
  exact ⟨ζ, hζ, hev, hBC⟩

theorem isRegularPoint_cuspBaseData_of_carries [Fact FibreDataCarrySpec] {K : BubblingData} {p σ : ℝ} {x : RealFourSpace} {ζ : ℂ → ℂ} (hPt : K.IsRegularPoint p σ x)
    (hBC : CarriesHolomorphicallyAt (K.baseData.baseData σ) (cuspBaseData K ζ K.baseData.depth) id (realFourSpaceToComplexPair x).2) : (K.withBaseData (cuspBaseData K ζ K.baseData.depth) K.baseData.depth).IsRegularPoint p 0 x :=
  ⟨((Fact.out : FibreDataCarrySpec).2.2.2.1 _ _ _ hPt.1 hBC).1, hPt.2⟩

end MonopoleEquations.SmoothParameterDependence
