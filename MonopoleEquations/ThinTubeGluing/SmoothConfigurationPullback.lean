import MonopoleEquations.ThinTubeGluing.PushforwardPotential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact FrameChangeActionProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact TwoFormDecomposition]

theorem exists_localInverseWithLift (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b) :
    ∃ V W k χ, LocalInverseWithLift T b y V W k χ := by
  obtain ⟨x, W, k, h⟩ := exists_liftAtPreimage_of_mem_chartTargetOver T hB hy
  obtain ⟨V, χ, hA, -⟩ := exists_localInverseWithLift_of_liftAtPreimage T hB h
  exact ⟨V, W, k, χ, hA⟩

theorem exists_smoothConfiguration_pullback_eq (hB : B.HasDiagonalTransitions) (c' : RealFourSpace → FieldSpace) (hsm : ContDiffOn ℝ ∞ c' (tube ρ)) (hc : IsDeckEquivariantField L ρ screwMotionLift c') :
    ∃ c, M.IsSmoothConfigurationOn (T.coveringMap '' tube ρ) c ∧ EqOn (T.pullbackConfig c) c' (tube ρ) := by
  have hF := liftedSpinor_isDeckInvariant (L := L) (ρ := ρ) hc
  have hA' : ContDiffOn ℝ ∞ (potentialPart c') (tube ρ) :=
    ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hsm).congr fun _ _ => rfl
  set c : Configuration 𝒜 2 2 RepresentationSpace := ⟨fun b y => pushforwardPotential T c' b y, fun b y => pushForward T 0 (liftedSpinor c') b y⟩ with hcdef
  have valΦ : ∀ {a y x W k}, LiftAtPreimage T a y x W k → c.matterField a y = liftedSpinor c' (k x) x := fun h => pushForward_eq_of_liftAtPreimage T 0 hF h
  have valA : ∀ {a y V W k χ}, LocalInverseWithLift T a y V W k χ → c.potential a y = localInversePotential (M := M) c' a k χ y :=
    fun h => pushforwardPotential_eq_localInversePotential T hB hc h
  refine ⟨c, ⟨fun a => ?_, fun a => ?_, fun a b x hx => ⟨?_, ?_⟩⟩, fun x hx => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨V, W, k, χ, h⟩ := exists_localInverseWithLift T hB hy
    obtain ⟨oU, Ti⟩ := h.isOpen_and_isTransition_inverse
    refine ⟨V, h.isOpen, h.mem, ?_⟩
    have hsub : W ∩ (𝒜.chart a ∘ T.coveringMap) ⁻¹' V ⊆ tube ρ := fun z hz => ((h.liftAtPreimage y h.mem).diagonalLift.subset hz.1).1
    refine ((TransitionConnectionCovariance.contDiffOn_transitionPotential Ti (hA'.mono hsub)).mono inter_subset_right).congr fun y' hy' => ?_
    exact valA (LocalInverseWithLift.of_mem T h hy'.2)
  · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨V, W, k, χ, h⟩ := exists_localInverseWithLift T hB hy
    refine ⟨V, h.isOpen, h.mem, ?_⟩
    have hL := (h.liftAtPreimage y h.mem).diagonalLift
    have hk : ContDiffOn ℝ ∞ (fun y' => k (χ y')) V := hL.transition.contDiffOn.comp h.contDiffOn h.mapsTo
    have hcc : ContDiffOn ℝ ∞ (fun y' => c' (χ y')) V :=
      hsm.comp h.contDiffOn fun y' hy' => (hL.subset (h.mapsTo hy')).1
    have hsnd : ContDiffOn ℝ ∞ (fun y' => (c' (χ y')).snd) V :=
      ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcc).congr fun _ _ => rfl
    have hs : ContDiffOn ℝ ∞ (fun y' => liftedSpinor c' (k (χ y')) (χ y')) V :=
      ((contDiff_positiveAction.comp contDiff_star_spinGaugeMonoid).comp_contDiffOn hk).clm_apply hsnd
    refine (hs.mono inter_subset_right).congr fun y' hy' => ?_
    exact valΦ (h.liftAtPreimage y' hy'.2)
  · obtain ⟨V, W, k, χ, h⟩ := exists_localInverseWithLift T hB hx.2
    have d := h.liftAtPreimage x h.mem
    have hy₂ : 𝒜.transition a b x ∈ 𝒜.chartTargetOver (T.coveringMap '' tube ρ) b :=
      ⟨transition_mem_chartTarget hx.1, by rw [mem_preimage, chart_symm_transition hx.1]; exact hx.2.2⟩
    obtain ⟨V₂, W₂, k₂, χ₂, h₂⟩ := exists_localInverseWithLift T hB hy₂
    obtain ⟨o', hL⟩ := diagonalLift_mul_liftedTransition T hB (b := b) d.diagonalLift d.isOpen
    have hxW' : χ x ∈ W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := ⟨d.mem, by
      rw [mem_preimage, ← d.chart_symm_eq]; exact hx.1.2⟩
    rw [valA h, localInversePotential_eq_transitionPotential T hB hc h h₂ (M.isTransition a b) (isOpen_overlap a b) hx.1 rfl (fun y' hy' => chart_symm_transition hy')
      o' hxW' hL]
    exact transA_apply_eq_of_apply_eq _ _ _ (valA h₂).symm
  · obtain ⟨x₀, W, k, h⟩ := exists_liftAtPreimage_of_mem_chartTargetOver T hB hx.2
    have h' := liftAtPreimage_transition T hB h hx.1
    rw [valΦ h, valΦ h']
    have e : (𝒜.chart a ∘ T.coveringMap) x₀ = x := h.chart_coveringMap_eq
    simp only [e, liftedSpinor, LiftedPrincipalBundle.positiveActionCocycle]
    rw [star_mul, positiveAction_mul_apply, ← positiveAction_mul_apply (B.liftedTransition a b x), mul_star_self_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx.1), positiveAction_one]
    rfl
  · obtain ⟨W, d⟩ := liftAtPreimage_chosenLift T hB hx
    obtain ⟨V, χ, hA, hχ, hev⟩ := exists_localInverseWithLift_of_liftAtPreimage T hB d
    obtain ⟨oU, Ti⟩ := hA.isOpen_and_isTransition_inverse
    have T1 : IsTransition branchedCoverMetric.orthonormalFrame (W ∩ (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) ⁻¹' V) (M.frame (T.chartIndex x)) V (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) (T.chosenLift x) :=
      isTransition_restrict d.diagonalLift.transition oU inter_subset_left hA.isOpen (fun y' hy' => (hA.liftAtPreimage y' hy').mem_chartTarget)
        fun z hz => hz.2
    have hxU : x ∈ W ∩ (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) ⁻¹' V := ⟨d.mem, hA.mem⟩
    have C1 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T1 Ti).2 (potentialPart c') x hxU
    have hev2 : ∀ᶠ z in 𝓝 x, T.chosenLift x z * star (T.chosenLift x (χ ((𝒜.chart (T.chartIndex x) ∘ T.coveringMap) z))) =
        1 * (fun _ => (1 : SpinGaugeMonoid 2 2)) z := by
      filter_upwards [hev, d.isOpen.mem_nhds d.mem] with z hz hzW
      simp only [Function.comp_apply]
      rw [hz, mul_star_self_of_mem_unitary (d.diagonalLift.transition.mem_unitary z hzW), one_mul]
    have C2 := ((Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := branchedCoverMetric.orthonormalFrame) (ψ := id)
      (ψ' := χ ∘ (𝒜.chart (T.chartIndex x) ∘ T.coveringMap)) bifundamentalDoubletFirstRep_isQuaternionicUnitary ((Fact.out : TransitionGroupoidLaws).isIneffectiveCentral_group bifundamentalDoubletFirstRep_isQuaternionicUnitary).1 hev2
      (by simp only [Function.comp_apply]; exact hχ)).1 (potentialPart c')
    have hwf : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := (Fact.out : CoverCoordinateDeckProperties).1
    have hAx : transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) (T.chosenLift x) (c.potential (T.chartIndex x)) x = (c' x).fst := by
      rw [transA_apply_eq_of_apply_eq branchedCoverMetric.orthonormalFrame (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) (T.chosenLift x) (valA hA), localInversePotential, C1, C2, transitionPotential_id_one hwf]; rfl
    have hΦx : bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x)) = (c' x).snd := by
      rw [valΦ d, liftedSpinor, ← positiveAction_mul_apply, mul_star_self_of_mem_unitary d.mem_unitary, positiveAction_one]; rfl
    simp only [TubeCoveringChart.pullbackConfig]
    rw [hAx, hΦx]
    rfl
end

end MonopoleEquations.CoveringPushforward
