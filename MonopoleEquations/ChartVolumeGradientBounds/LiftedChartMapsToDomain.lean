import MonopoleEquations.ChartVolumeGradientBounds.BoundedGeometryChartStripBounds
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.LiftedChartDomain
open MonopoleEquations.BubbleGluing

variable {a : DeformationData} {C₁ : ℝ}

theorem three_lt_evenCoordsNorm_of_isDeckOrFoldRelated (h : StandingHypotheses a C₁) {s : ℝ} {x : RealFourSpace} (hx : x ∈ a.innerRegion) {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
    (hq : IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e') {φ' : RealFourSpace → RealFourSpace}
    (hφ : ∀ ξ ∈ ball (0 : RealFourSpace) 1, φ' ξ ∈ chartCuspComplement a.constantData.gluing ∧ a.pathGeometricChart s (φ' ξ) = φ ξ) {ξ : RealFourSpace}
    (hξ : ξ ∈ ball (0 : RealFourSpace) 1) (y : RealFourSpace) (hy : y ∈ prongChartDomain) (hrel : IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) (φ' ξ)) :
    3 < evenCoordsNorm y := by
  by_contra hcon
  rw [not_lt] at hcon
  have hU0 := mem_domainWithoutTube h hx hq hφ hξ
  obtain ⟨hZ, hΘ⟩ := hφ ξ hξ
  obtain ⟨T1, T2, -, hlift⟩ := h.tube_properties s
  obtain ⟨y', hy', hdeck, hrr, -⟩ := hlift _ hU0 y hy hrel
  have hyE : y' ∈ truncatedSlab 11 := ⟨by linarith [hy'.1], hy'.2.1, by linarith [hy'.2.2]⟩
  obtain ⟨-, t2, t3, heq, t5, -, -⟩ := T1 y' hyE
  have htZ : a.collar.collarChart y' ∈ chartCuspComplement a.constantData.gluing := ((h.admissible.relative_estimate.2.2 a.collar h.admissible.isAdaptedExtendedCollar).1 y' hyE).1
  set t := a.collar.collarChart y' with ht
  set x' := φ' ξ with hx'
  obtain ⟨d1, -, d3, -, -, -⟩ := geometricChart_spec h s t htZ
  have hΘ' := d3 x' hdeck
  obtain ⟨j, k, m, hm⟩ := hdeck
  have hz : secondComplexCoordinate x' = secondComplexCoordinate t + a.constantData.gluing.torusLattice j k := congrArg Prod.snd hm
  have h00 : x' 0 = t 0 := by
    have := congrArg (fun p : ℂ × ℂ => p.1.re) hm
    simpa [realFourSpaceToComplexPair] using this
  have hah : BubblingData.height (φ ξ) = BubblingData.height (a.pathGeometricChart s t) := by
    rw [← hΘ, hΘ']; simp [BubblingData.height, h00]
  have hzφ : secondComplexCoordinate (φ ξ) = secondComplexCoordinate t + a.constantData.gluing.torusLattice j k := by rw [← hΘ, (geometricChart_spec h s x' hZ).1, hz]
  have hbe : a.constantData.baseDepth (φ ξ) = a.constantData.baseDepth (a.pathGeometricChart s t) := by
    show a.constantData.baseData.depth (secondComplexCoordinate (φ ξ)) = a.constantData.baseData.depth (secondComplexCoordinate (a.pathGeometricChart s t))
    rw [hzφ, d1]; exact (h.admissible.baseGeometry.lattice_translate_coord_add 0 j k _ htZ).2.2.2.1
  have hMM : a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ) = a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s t) := by unfold BubblingData.widthAt; rw [hbe]
  have hhG : a.geometricHeight (DeformationData.widthParameter s) (φ ξ) = y' 2 := by
    rw [← t2]; unfold DeformationData.geometricHeight; rw [hah, hMM]
  have hre : |y' 0| ≤ 3 := by
    have := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex y'); exact this.trans (hrr.le.trans hcon)
  have him : y' 2 ≤ 3 := by
    have := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex y')
    exact (le_abs_self _).trans (this.trans (hrr.le.trans hcon))
  have hσ : a.constantData.baseData.deformationTime ≤ a.foldValue s := (h.schedule_properties.2.2.2.2.2.2.2.2.2 s).2.1.1
  obtain ⟨o1, o2, o3, o4, -⟩ := isBoundedGeometryChart_oscillation_bounds h hq hξ
  have hwin : ∀ τ ∈ Icc (BubblingData.height (a.pathGeometricChart s x) / 2) (2 * BubblingData.height (a.pathGeometricChart s x)), a.schedule s τ = a.foldValue s := by
    intro τ hτ
    refine t5 τ ⟨?_, ?_⟩
    · rw [← hah]; linarith [hτ.1]
    · rw [← hah]; linarith [hτ.2]
  have hz0 : secondComplexCoordinate (φ ξ) + a.constantData.gluing.torusLattice (-j) (-k) = secondComplexCoordinate t + a.constantData.gluing.torusLattice 0 0 := by
    rw [hzφ]; simp only [GluingData.torusLattice]; push_cast; ring
  have hI : a.InStrip (a.foldValue s) (-j) (-k) (secondComplexCoordinate (φ ξ)) := by
    unfold DeformationData.InStrip at t3 ⊢; rw [hz0]; exact t3
  have hn : a.constantData.stripCoord (a.foldValue s) (-j) (-k) (φ ξ) = y' 0 := by
    rw [← heq]
    show BubblingData.arsinhTanHalf _ ((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate (φ ξ) + a.constantData.gluing.torusLattice (-j) (-k))).re = _
    rw [hz0]; rfl
  obtain ⟨w1, w2⟩ := inStrip_and_abs_stripCoord_le_of_boundedGeometryChart h hq hσ hwin hξ (-j) (-k) hI (by rw [hn]; exact hre)
  have hzx : secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x := (geometricChart_spec h s x (mem_chartCuspComplement_of_mem_innerRegion hx)).1
  have hnx : a.constantData.stripCoord (a.foldValue s) (-j) (-k) (a.pathGeometricChart s x) = a.constantData.stripCoord (a.foldValue s) (-j) (-k) x := by
    show BubblingData.arsinhTanHalf _ ((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate (a.pathGeometricChart s x) + a.constantData.gluing.torusLattice (-j) (-k))).re = _
    rw [hzx]; rfl
  rw [hzx] at w1
  rw [hnx] at w2
  have hb := geometricHeight_le_of_boundedGeometryChart h hx hq hξ (by rw [hhG]; exact him)
  obtain ⟨y'', hy'', hd'', e0, e2⟩ := T2 x (mem_domainAwayFromTube_of_mem_innerRegion h hx).1 (-j) (-k) w1
    (lt_of_le_of_lt w2 (by norm_num)) (lt_of_le_of_lt hb (by norm_num))
  have h5 : 5 ≤ evenCoordsNorm y'' := hx.2.2.2 y'' hy'' (Or.inl hd'')
  have hsq : evenCoordsNorm y'' ^ 2 = y'' 0 ^ 2 + y'' 2 ^ 2 := by
    unfold evenCoordsNorm; rw [Complex.sq_norm, Complex.normSq_apply]; simp [TubeModelGeometry.evenCoordsToComplex]; ring
  have b0 : |y'' 0| ≤ 3 + 1 / 10 ^ 6 := by rw [e0]; exact w2
  have b2 : y'' 2 ≤ 39 / 10 := by rw [e2]; exact hb
  have b2' : -(TubeModelGeometry.invTubeRadius / 2) < y'' 2 := hy''.2.1
  have hr0 : TubeModelGeometry.invTubeRadius = 1 / 1000 := rfl
  obtain ⟨b01, b02⟩ := abs_le.1 b0
  nlinarith

theorem liftedChartMapsToDomain_of_standingHypotheses (h : StandingHypotheses a C₁) : LiftedChartMapsToDomain a := by
  intro s x hx kv φ e' hq φ' _ _ hφ ξ hξ
  exact ⟨mem_domainWithoutTube h hx hq hφ hξ, fun y hy hrel => three_lt_evenCoordsNorm_of_isDeckOrFoldRelated h hx hq hφ hξ y hy hrel⟩

def NumericalParameterBounds (a : DeformationData) : Prop := (0 < a.constantData.kappa → 1 ≤ a.constantData.kappa * √a.depth) ∧ sixteenthRoot a.depth ≤ a.depth / 10 ^ 7 ∧
  a.lengthOffset + 7 / 5 * sixteenthRoot a.depth ≤ a.depth / 10 ^ 7 ∧ a.lengthOffset ≤ sixteenthRoot a.depth ∧ 1000 * a.lengthOffset ≤ a.depth

theorem eventually_atTop_numerical_bounds (A κ : ℝ) : ∀ᶠ L : ℝ in atTop, (0 < κ → 1 ≤ κ * √L) ∧ L ^ (1 / 16 : ℝ) ≤ L / 10 ^ 7 ∧
    A + 7 / 5 * L ^ (1 / 16 : ℝ) ≤ L / 10 ^ 7 ∧ A ≤ L ^ (1 / 16 : ℝ) ∧ 1000 * A ≤ L := by
  have h1 : ∀ᶠ L : ℝ in atTop, 0 < κ → 1 ≤ κ * √L := by
    by_cases hκ : 0 < κ
    · filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop hκ).eventually_ge_atTop 1] with L hL _
      exact hL
    · exact Eventually.of_forall fun _ h => absurd h hκ
  filter_upwards [h1, Real.tendsto_sqrt_atTop.eventually_ge_atTop (10 ^ 8),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop A, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop A,
    eventually_ge_atTop (1000 * A)] with L g1 g2 g3 hone g5 g6
  have hle : L ^ (1 / 16 : ℝ) ≤ √L := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have hbig : 10 * √L ≤ L / 10 ^ 7 := by
    have e : L / 10 ^ 7 = √L * √L / 10 ^ 7 := by rw [hsq]
    rw [e]; nlinarith
  have hs0 : 0 ≤ √L := Real.sqrt_nonneg L
  exact ⟨g1, by linarith, by linarith, g5, g6⟩

theorem holdsForAdmissibleData_numericalParameterBounds : HoldsForAdmissibleData fun a _ => NumericalParameterBounds a := by
  have := HoldsForAdmissibleData.of_eventually_large (N := fun c κ _ _ _ _ _ _ _ _ _ L => (0 < κ → 1 ≤ κ * √L) ∧
    L ^ (1 / 16 : ℝ) ≤ L / 10 ^ 7 ∧ c.lengthOffset + 7 / 5 * L ^ (1 / 16 : ℝ) ≤ L / 10 ^ 7 ∧
    c.lengthOffset ≤ L ^ (1 / 16 : ℝ) ∧ 1000 * c.lengthOffset ≤ L)
    (fun c κ _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => eventually_atTop_numerical_bounds c.lengthOffset κ)
  refine this.mono ?_
  rintro a _ _ _ _ ⟨_, _, hN⟩
  exact hN

end MonopoleEquations.LiftedChartDomain

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.LiftedChartDomain

theorem liftedChartMapsToDomainHolds_of_fact [Fact SmallOscillationOnChartsHolds] [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact CollarTubePropertiesHold] [Fact CollarHeightSpec] : LiftedChartMapsToDomainHolds := by
  have h1 : HoldsForAdmissibleData fun a _ => SmallOscillationOnCharts a ∧ ScheduleProperties a := HoldsForAdmissibleData.and_const (Fact.out : SmallOscillationOnChartsHolds) (Fact.out : SchedulePropertiesHold)
  have h2 : HoldsForAdmissibleData fun a _ => DepthMapProperties a ∧ CollarTubeProperties a := HoldsForAdmissibleData.and_const (Fact.out : GeometricChartPropertiesHold) (Fact.out : CollarTubePropertiesHold)
  have h3 : HoldsForAdmissibleData fun a _ => (SmallOscillationOnCharts a ∧ ScheduleProperties a) ∧ (DepthMapProperties a ∧ CollarTubeProperties a) := HoldsForAdmissibleData.and_const h1 h2
  have h4 : HoldsForAdmissibleData fun a _ => ((SmallOscillationOnCharts a ∧ ScheduleProperties a) ∧ (DepthMapProperties a ∧ CollarTubeProperties a)) ∧ NumericalParameterBounds a := HoldsForAdmissibleData.and_const h3 holdsForAdmissibleData_numericalParameterBounds
  refine h4.mono ?_
  rintro a _ C₁ _ ok ⟨⟨⟨ho, hs⟩, ht, htu⟩, n1, n2, n3, n4, n5⟩
  exact liftedChartMapsToDomain_of_standingHypotheses (C₁ := C₁) ⟨ok, ho, hs, ht, htu, Fact.out, n1 ok.constant_bounds.2.2.2.2.2.2.2.2.1, n2, n3, n4, n5⟩

instance instFactLiftedChartMapsToDomainHolds [Fact SmallOscillationOnChartsHolds] [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold]
    [Fact CollarTubePropertiesHold] [Fact CollarHeightSpec] : Fact LiftedChartMapsToDomainHolds := ⟨liftedChartMapsToDomainHolds_of_fact⟩

end MonopoleEquations.BubbleGluing
