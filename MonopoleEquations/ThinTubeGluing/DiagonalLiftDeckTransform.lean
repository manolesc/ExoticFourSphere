import MonopoleEquations.ThinTubeGluing.DeckTransitions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem isTransition_of_eqOn_map {e e' : Frame} {U U' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}
    (h : IsTransition e U e' U' ψ k) (hU : IsOpen U) (hψ : ∀ x ∈ U, ψ' x = ψ x) : IsTransition e U e' U' ψ' k := by
  refine ⟨⟨h.isLocalIsometry.source_smoothOn, h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.contDiffOn.congr hψ, fun x hx => by rw [hψ x hx]; exact h.isLocalIsometry.mapsTo hx,
    h.isLocalIsometry.norm_frameChange_apply, fun x hx => ?_⟩, h.contDiffOn, h.mem_unitary⟩
  have hd : fderiv ℝ ψ' x = fderiv ℝ ψ x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) hψ)
  rw [hd, hψ x hx]
  exact h.isLocalIsometry.fderiv_comp_frame_eq x hx

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem diagonalLift_eventually_eq_sign_mul_deckTransform [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] {b : Fin 𝒜.numCharts} {W₁ W₂ : Set RealFourSpace}
    {k₁ k₂ : RealFourSpace → SpinGaugeMonoid 2 2} (h₁ : T.DiagonalLift b W₁ k₁) (h₂ : T.DiagonalLift b W₂ k₂) (o₁ : IsOpen W₁) (o₂ : IsOpen W₂)
    {x : RealFourSpace} (hx : x ∈ W₁) {m n : ℤ} (hx2 : L.deckTransform m n x ∈ W₂) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ z in 𝓝 x, k₁ z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (screwMotionDiagonalLift m * k₂ (L.deckTransform m n z)) := by
  set W0 := W₁ ∩ L.deckTransform m n ⁻¹' W₂
  have hW0 : IsOpen W0 := o₁.inter (o₂.preimage ((deckTransform_smoothAction_preserves_threeHalvesRadius L).2.2.2 m n).continuous)
  have hy : x ∈ W0 := ⟨hx, hx2⟩
  have sub1 : W₁ ⊆ tube ρ := fun z hz => (h₁.subset hz).1
  have sub2 : W₂ ⊆ tube ρ := fun z hz => (h₂.subset hz).1
  have T1 : IsTransition branchedCoverMetric.orthonormalFrame W0 branchedCoverMetric.orthonormalFrame W₂ (L.deckTransform m n) (fun _ => screwMotionDiagonalLift m) :=
    isTransition_restrict (isDeckTransition L ρ m n) hW0 (fun z hz => sub1 hz.1) o₂ sub2 (fun z hz => hz.2)
  set kk : RealFourSpace → SpinGaugeMonoid 2 2 := fun z => screwMotionDiagonalLift m * k₂ (L.deckTransform m n z) with hkk
  have TC : IsTransition branchedCoverMetric.orthonormalFrame W0 (M.frame b) (𝒜.chartTarget b) ((𝒜.chart b ∘ T.coveringMap) ∘ L.deckTransform m n) kk :=
    ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T1 h₂.transition).1
  have T3 : IsTransition branchedCoverMetric.orthonormalFrame W0 (M.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ T.coveringMap) k₁ :=
    isTransition_restrict h₁.transition hW0 (fun z hz => hz.1) (𝒜.chart b).open_target subset_rfl
      (h₁.transition.isLocalIsometry.mapsTo.mono_left (fun z hz => hz.1))
  have hψ : ∀ z ∈ W0, ((𝒜.chart b ∘ T.coveringMap) ∘ L.deckTransform m n) z = (𝒜.chart b ∘ T.coveringMap) z := fun z hz => by
    simp only [Function.comp_apply]
    rw [(T.eq_iff_exists_deckTransform z (sub1 hz.1) (L.deckTransform m n z) (deckTransform_mem_tube (sub1 hz.1) m n)).2 ⟨m, n, rfl⟩]
  have kdiag : ∀ z ∈ W0, kk z = diagonalGaugeElement (kk z).1 (kk z).2.1 := fun z hz => by
    simp only [hkk]; rw [h₂.diagonal _ hz.2, screwMotionDiagonalLift, diagonalGaugeElement_mul]; rfl
  have sgn : ∀ z ∈ W0, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (k₁ z).1 = (ε : ℍ) * (kk z).1 ∧
      k₁ z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * kk z := fun z hz => by
    have hO := frameChange_eq_of_isLocalIsometry TC.isLocalIsometry T3.isLocalIsometry hψ hz
    obtain ⟨u1, u2, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition TC hz
    obtain ⟨hnorm, hunit, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition T3 hz
    have h' := h₁.diagonal z hz.1
    rcases eq_or_eq_neg_of_leftRightMulCLM_eq (by rwa [norm_star]) (by rwa [norm_star]) (by rwa [norm_star])
      (by rwa [norm_star]) hO with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [star_injective a1]; simp
      · rw [h', ← star_injective a1, ← star_injective a2]
        conv_rhs => rw [kdiag z hz]
        rw [diagonalGaugeElement_mul]; simp
    · have b1 : (k₁ z).1 = -(kk z).1 := by
        rw [star_injective (a1.trans (star_neg _).symm), neg_neg]
      have b2 : (k₁ z).2.1 = -(kk z).2.1 := by
        rw [star_injective (a2.trans (star_neg _).symm), neg_neg]
      refine ⟨-1, Or.inr rfl, by rw [b1]; simp, ?_⟩
      rw [h', b1, b2]
      conv_rhs => rw [kdiag z hz]
      rw [diagonalGaugeElement_mul]; simp
  obtain ⟨ε, hε, h1y, -⟩ := sgn x hy
  have cm : ContinuousAt (fun z => (k₁ z).1 - (ε : ℍ) * (kk z).1) x := by
    have c1 : ContinuousAt k₁ x := T3.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    have c2 : ContinuousAt kk x := TC.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    exact (continuous_fst.continuousAt.comp c1).sub
      (continuousAt_const.mul (continuous_fst.continuousAt.comp c2))
  have small : ∀ᶠ z in 𝓝 x, ‖(k₁ z).1 - (ε : ℍ) * (kk z).1‖ < 1 :=
    cm.norm.eventually (gt_mem_nhds (show ‖(k₁ x).1 - (ε : ℍ) * (kk x).1‖ < 1 by
      rw [h1y, sub_self, norm_zero]; norm_num))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [small, hW0.mem_nhds hy] with z hz hzW
  obtain ⟨ε', hε', h1, h2⟩ := sgn z hzW
  obtain ⟨u1, -, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition TC hzW
  have : ε' = ε := by
    by_contra hne
    have hε'' : ε' = -ε := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | (exfalso; exact hne rfl) | norm_num
    rw [h1, hε'', ← sub_mul] at hz
    have : ‖((-ε : ℝ) : ℍ) - (ε : ℍ)‖ = 2 := by
      rw [show ((-ε : ℝ) : ℍ) - (ε : ℍ) = ((-2 * ε : ℝ) : ℍ) by rw [← Quaternion.coe_sub]; congr 1; ring,
        Quaternion.norm_coe]
      rcases hε with rfl | rfl <;> norm_num
    rw [norm_mul, this, u1] at hz
    norm_num at hz
  rw [h2, this]

theorem diagonalLift_mul_liftedTransition (hB : B.HasDiagonalTransitions) {a b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (h : T.DiagonalLift a W k)
    (o : IsOpen W) : IsOpen (W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) ∧
      T.DiagonalLift b (W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) (fun z => k z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z)) := by
  have sub : W ⊆ tube ρ := fun z hz => (h.subset hz).1
  have o' : IsOpen (W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :=
    (T.continuousOn_coveringMap.mono sub).isOpen_inter_preimage o (𝒜.chart b).open_source
  have src : ∀ z ∈ W ∩ T.coveringMap ⁻¹' (𝒜.chart b).source, (𝒜.chart a ∘ T.coveringMap) z ∈ 𝒜.overlap a b := fun z hz =>
    chart_apply_mem_overlap (h.subset hz.1).2 hz.2
  have T1 := isTransition_restrict h.transition o' inter_subset_left (isOpen_overlap a b) inter_subset_left src
  have TC := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T1 (M.isTransition a b)).1
  refine ⟨o', ⟨fun z hz => ⟨sub hz.1, hz.2⟩, isTransition_of_eqOn_map TC o' fun z hz => ?_, fun z hz => ?_⟩⟩
  · simp only [Function.comp_apply]
    exact (transition_apply_chart (h.subset hz.1).2).symm
  · have e1 := h.diagonal z hz.1
    have e2 := hB a b ((𝒜.chart a ∘ T.coveringMap) z) (src z hz)
    show k z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z) = diagonalGaugeElement (k z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z)).1 (k z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z)).2.1
    rw [e1, e2, diagonalGaugeElement_mul]
    rfl
end

end MonopoleEquations.CoveringPushforward
