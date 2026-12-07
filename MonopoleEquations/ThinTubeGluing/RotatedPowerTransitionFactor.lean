import MonopoleEquations.ThinTubeGluing.DiagonalFrameChange
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem complexCoord_ne_zero_of_one_lt_threeHalvesRadius [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hs : 1 < threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  intro h
  have e := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x).1
  rw [h, norm_zero, Real.zero_rpow (by norm_num)] at e
  linarith

theorem norm_complexCoord_fiberwiseExtension_eq_threeHalvesRadius [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : ‖planeComplexCoord (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x)‖ = threeHalvesRadius x := by
  rw [complexCoord_fiberwiseExtension, norm_rotatedThreeHalvesPow, ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x).1]

theorem diagonalFrameChange_mul_star_mul (β : ℝ) (y : RealFourSpace) (k : SpinGaugeMonoid 2 2) : diagonalFrameChange β y * (star (diagonalFrameChange β y) * k) = k := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem (diagonalFrameChange_mem_unitary β y), one_mul]

theorem star_quaternionExpJ_neg_half (a : ℝ) : star (quaternionExpJ (-a / 2)) = quaternionExpJ (a / 2) := by
  rw [star_quaternionExpJ]; congr 1; ring

theorem exists_isTransition_factor_of_one_lt_threeHalvesRadius [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
    [MeasurableSpace X] [BorelSpace X] {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}
    (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω) {x : RealFourSpace} (hs : 1 < threeHalvesRadius x)
    (hf : S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) {a : Fin 𝒜.numCharts} {k : RealFourSpace → SpinGaugeMonoid 2 2} {W : Set RealFourSpace}
    (hL : T.DiagonalLift a W k) (hxW : x ∈ W) :
    ∃ (U' : Set RealFourSpace) (ψc : RealFourSpace → RealFourSpace) (kc : RealFourSpace → SpinGaugeMonoid 2 2), IsOpen U' ∧ fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x ∈ U' ∧
      IsTransition (warpedMetric 0).orthonormalFrame U' (S.metric.frame a) (𝒜.chartTarget a) ψc kc ∧ (∀ z ∈ U', DiagonalTransitionInvariance.IsDiagonalUnitaryTransition (kc z)) ∧
      ψc (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x) = 𝒜.chart a (T.coveringMap x) ∧ (∀ z ∈ U', 𝒜.localize S.conformalFactor a (ψc z) = S.conformalFactor (T.coveringMap x)) ∧
      (∀ A : GaugePotential 2 2, transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k A x =
        transitionPotential branchedCoverMetric.orthonormalFrame (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x)))) (diagonalFrameChange (arg (planeComplexCoord x))) (transitionPotential (warpedMetric 0).orthonormalFrame ψc kc A) x) ∧
      k x = diagonalFrameChange (arg (planeComplexCoord x)) x * kc (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x) := by
  set β := arg (planeComplexCoord x) with hβ
  have hu0 := complexCoord_ne_zero_of_one_lt_threeHalvesRadius hs
  have hTS := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hok.hasDiagonalTransitions
  have hWo : IsOpen W := (hTS.2 a W k hL).1
  obtain ⟨s, hs1, hs2⟩ := hf.exists_mem
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.1 hs1
  have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  have hopen : IsOpen (W ∩ T.coveringMap ⁻¹' t) :=
    (T.continuousOn_coveringMap.mono fun y hy => (hL.subset hy).1).isOpen_inter_preimage hWo hto
  set W₂ := (W ∩ T.coveringMap ⁻¹' t) ∩ (planeComplexCoord ⁻¹' rotatedHalfPlane β ∩ {y | 1 < threeHalvesRadius y}) with hW₂
  have hW₂o : IsOpen W₂ :=
    hopen.inter (((isOpen_rotatedHalfPlane β).preimage contDiff_complexCoord.continuous).inter (isOpen_lt continuous_const hsR))
  have hW₂W : W₂ ⊆ W := fun y hy => hy.1.1
  have hxW₂ : x ∈ W₂ := ⟨⟨hxW, hxt⟩, mem_rotatedHalfPlane_arg hu0, hs⟩
  have hTC := (Fact.out : TransitionGroupoidLaws)
  have T1 := hTC.isTransition_of_subset hL.transition hW₂o hW₂W
  have TU := hTC.isTransition_of_subset (isTransition_fiberwiseExtension_rotatedThreeHalvesPow β) hW₂o fun y hy => hy.2.1
  set U' := planeComplexCoord ⁻¹' rotatedSlitPlane β ∩ fiberwiseExtension (rotatedTwoThirdsPow β) ⁻¹' W₂ with hU'
  have hU'o : IsOpen U' :=
    (contDiffOn_fiberwiseExtension_rotatedTwoThirdsPow β).continuousOn.isOpen_inter_preimage ((isOpen_rotatedSlitPlane β).preimage contDiff_complexCoord.continuous) hW₂o
  have TU' := isTransition_of_subset_target TU hU'o inter_subset_left (fun y hy => by
    refine ⟨?_, ?_⟩
    · show planeComplexCoord (fiberwiseExtension (rotatedThreeHalvesPow β) y) ∈ rotatedSlitPlane β
      rw [complexCoord_fiberwiseExtension]; exact rotatedThreeHalvesPow_mem_rotatedSlitPlane hy.2.1
    · show fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) y) ∈ W₂
      rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow hy.2.1]; exact hy)
  have Tinv := hTC.isTransition_inv TU' ((contDiffOn_fiberwiseExtension_rotatedTwoThirdsPow β).mono inter_subset_left) (fun z hz => hz.2)
    (fun z hz => fiberwiseExtension_threeHalvesPow_twoThirdsPow hz.1)
  have Tc := (hTC.isTransition_comp_and_potential_comp Tinv T1).1
  have hz0 : fiberwiseExtension (rotatedThreeHalvesPow β) x ∈ U' := ⟨by rw [mem_preimage, complexCoord_fiberwiseExtension]; exact rotatedThreeHalvesPow_mem_rotatedSlitPlane (mem_rotatedHalfPlane_arg hu0), by
    show fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) x) ∈ W₂
    rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow (mem_rotatedHalfPlane_arg hu0)]; exact hxW₂⟩
  refine ⟨U', (𝒜.chart a ∘ T.coveringMap) ∘ fiberwiseExtension (rotatedTwoThirdsPow β), fun z => star (diagonalFrameChange β (fiberwiseExtension (rotatedTwoThirdsPow β) z)) * k (fiberwiseExtension (rotatedTwoThirdsPow β) z),
    hU'o, hz0, Tc, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    set y := fiberwiseExtension (rotatedTwoThirdsPow β) z
    have hyW : y ∈ W := hz.2.1.1
    have hy1 : 1 < threeHalvesRadius y := hz.2.2.2
    have hdk := hL.diagonal y hyW
    have hN := ((hTS.2 a W k hL).2 y hyW univ isOpen_univ trivial).2.2.2.2.2.2 hy1 hok.normalizesImagIOn |>.1
    refine ⟨?_, mul_mem (Unitary.star_mem (diagonalFrameChange_mem_unitary β y)) (hL.transition.mem_unitary y hyW), ?_⟩
    · have e : star (diagonalFrameChange β y) * k y = diagonalGaugeElement (star (quaternionExpJ (-(rotatedHalfArg β (planeComplexCoord y)) / 2)) * (k y).1)
          (star (quaternionExpJ (rotatedHalfArg β (planeComplexCoord y) / 2)) * (k y).2.1) := by
        conv_lhs => rw [hdk]
        rw [show diagonalFrameChange β y = diagonalGaugeElement (quaternionExpJ (-(rotatedHalfArg β (planeComplexCoord y)) / 2)) (quaternionExpJ (rotatedHalfArg β (planeComplexCoord y) / 2)) from rfl, star_diagonalGaugeElement,
          QuasiChartPullback.diagonalGaugeElement_mul]
      show star (diagonalFrameChange β y) * k y = diagonalGaugeElement (star (diagonalFrameChange β y) * k y).1 (star (diagonalFrameChange β y) * k y).2.1
      rw [e]; rfl
    · have hpy : planeComplexCoord y ≠ 0 := complexCoord_ne_zero_of_one_lt_threeHalvesRadius hy1
      obtain ⟨m, hm⟩ := exists_int_rotatedHalfArg_sub_arg_eq_mul_pi_div_two β hpy
      show NormalizesImagI ((star (diagonalFrameChange β y)).1 * (k y).1)
      have e2 : (star (diagonalFrameChange β y)).1 = quaternionExpJ (rotatedHalfArg β (planeComplexCoord y) / 2) := by
        show star (quaternionExpJ (-(rotatedHalfArg β (planeComplexCoord y)) / 2)) = _
        exact star_quaternionExpJ_neg_half _
      have e3 : star (spinFrameChange (planeComplexCoord y)).1 = quaternionExpJ (arg (planeComplexCoord y) / 2 / 2) := by
        show star (quaternionExpJ (-(arg (planeComplexCoord y) / 2) / 2)) = _
        exact star_quaternionExpJ_neg_half _
      rw [e3] at hN
      rw [e2, show rotatedHalfArg β (planeComplexCoord y) / 2 = (rotatedHalfArg β (planeComplexCoord y) / 2 - arg (planeComplexCoord y) / 2 / 2) + arg (planeComplexCoord y) / 2 / 2 by ring,
        quaternionExpJ_add, mul_assoc, hm]
      exact normalizesImagI_quaternionExpJ_mul hN (sin_mul_cos_int_mul_pi_div_two m)
  · show 𝒜.chart a (T.coveringMap (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) x))) = _
    rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow (mem_rotatedHalfPlane_arg hu0)]
  · intro z hz
    have hyt : T.coveringMap (fiberwiseExtension (rotatedTwoThirdsPow β) z) ∈ t := hz.2.1.2
    have hya : T.coveringMap (fiberwiseExtension (rotatedTwoThirdsPow β) z) ∈ (𝒜.chart a).source := (hL.subset hz.2.1.1).2
    show S.conformalFactor ((𝒜.chart a).symm (𝒜.chart a (T.coveringMap (fiberwiseExtension (rotatedTwoThirdsPow β) z)))) = _
    rw [(𝒜.chart a).left_inv hya]
    exact hs2 (hts hyt)
  · intro A
    rw [((hTC.isTransition_comp_and_potential_comp TU' Tc).2 A x hxW₂)]
    refine transitionPotential_congr branchedCoverMetric.orthonormalFrame hW₂o (fun y hy => ?_) (fun y hy => ?_) A hxW₂
    · show 𝒜.chart a (T.coveringMap y) = 𝒜.chart a (T.coveringMap (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) y)))
      rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow hy.2.1]
    · show k y = diagonalFrameChange β y * (star (diagonalFrameChange β (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) y))) * k (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) y)))
      rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow hy.2.1, diagonalFrameChange_mul_star_mul]
  · show k x = diagonalFrameChange β x * (star (diagonalFrameChange β (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) x))) * k (fiberwiseExtension (rotatedTwoThirdsPow β) (fiberwiseExtension (rotatedThreeHalvesPow β) x)))
    rw [fiberwiseExtension_twoThirdsPow_threeHalvesPow (mem_rotatedHalfPlane_arg hu0), diagonalFrameChange_mul_star_mul]
end

end RotatedPowerFrameChange
end MonopoleEquations
