import MonopoleEquations.ThinTubeGluing.TubeGaugeFibreRelation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem mul_star_mul_cancel_left_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : GaugeAmbientAlgebra 2 2) : g * (star g * x) = x := by
  rw [← mul_assoc, unitary_mul_star_self hg, one_mul]
theorem star_mul_mul_cancel_left_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : GaugeAmbientAlgebra 2 2) : star g * (g * x) = x := by
  rw [← mul_assoc, unitary_star_mul_self hg, one_mul]
theorem mul_mul_star_eq_of_isCentralUnitary {z : GaugeAmbientAlgebra 2 2} (hz : IsCentralUnitary z) (x : GaugeAmbientAlgebra 2 2) : z * x * star z = x := by
  rw [hz.2, mul_assoc, unitary_mul_star_self hz.1, mul_one]
theorem isCentralUnitary_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {c : GaugeAmbientAlgebra 2 2} (hc : c ∈ ineffectiveKernel) : IsCentralUnitary c := ⟨mem_unitary_of_mem_ineffectiveKernel hc, mul_comm_of_mem_ineffectiveKernel hc⟩
theorem isCentralUnitary_mul {z w : GaugeAmbientAlgebra 2 2} (hz : IsCentralUnitary z) (hw : IsCentralUnitary w) : IsCentralUnitary (z * w) :=
  ⟨unitary_mul_mem hz.1 hw.1, fun g => by rw [mul_assoc, hw.2, ← mul_assoc, hz.2, mul_assoc]⟩

theorem mul_star_eq_conj_of_screwMotion_intertwining [Fact CoverCoordinateDeckProperties] {h0 hY Hx Hd H'x H'd γ γ₁ : GaugeAmbientAlgebra 2 2} (h0u : h0 ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hHx : Hx ∈ unitary (GaugeAmbientAlgebra 2 2)) (hHd : Hd ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγ : γ ∈ ineffectiveKernel) (hγ₁ : γ₁ ∈ ineffectiveKernel)
    (e : Hx * hY = γ * h0 * Hd) (e' : H'x * hY = γ₁ * h0 * H'd) :
    H'd * star Hd = (star γ₁ * γ) * star h0 * (H'x * star Hx) * h0 := by
  have hYu : hY ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    have : hY = star Hx * (γ * h0 * Hd) := by rw [← e, star_mul_mul_cancel_left_of_mem_unitary hHx]
    rw [this]; exact unitary_mul_mem (star_mem_unitary hHx) (unitary_mul_mem (unitary_mul_mem (mem_unitary_of_mem_ineffectiveKernel hγ) h0u) hHd)
  have e1 : Hd = star h0 * star γ * (Hx * hY) := by
    rw [e]; simp only [mul_assoc]; rw [star_mul_mul_cancel_left_of_mem_unitary (mem_unitary_of_mem_ineffectiveKernel hγ), star_mul_mul_cancel_left_of_mem_unitary h0u]
  have e2 : H'd = star h0 * star γ₁ * (H'x * hY) := by
    rw [e']; simp only [mul_assoc]; rw [star_mul_mul_cancel_left_of_mem_unitary (mem_unitary_of_mem_ineffectiveKernel hγ₁), star_mul_mul_cancel_left_of_mem_unitary h0u]
  have hc : IsCentralUnitary (star γ₁ * γ) := isCentralUnitary_mul (isCentralUnitary_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel hγ₁)) (isCentralUnitary_of_mem_ineffectiveKernel hγ)
  rw [e1, e2]
  simp only [star_mul, star_star, mul_assoc]
  rw [mul_star_mul_cancel_left_of_mem_unitary hYu]
  have k1 : star Hx * (γ * h0) = γ * (star Hx * h0) := by
    rw [← mul_assoc, ← mul_comm_of_mem_ineffectiveKernel hγ, mul_assoc]
  have k2 : H'x * (γ * (star Hx * h0)) = γ * (H'x * (star Hx * h0)) := by
    rw [← mul_assoc, ← mul_comm_of_mem_ineffectiveKernel hγ, mul_assoc]
  rw [k1, k2]
  calc star h0 * (star γ₁ * (γ * (H'x * (star Hx * h0))))
      = star h0 * ((star γ₁ * γ) * (H'x * star Hx)) * h0 := by simp only [mul_assoc]
    _ = star γ₁ * γ * star h0 * (H'x * star Hx) * h0 := by
        rw [← mul_assoc (star h0) (star γ₁ * γ), ← hc.2 (star h0)]
  simp only [mul_assoc]

theorem deckTransform_zero_add_threeHalvesRadius [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧ (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x) :=
  let h := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L
  ⟨h.2.2.1, h.2.2.2.1, fun a b x => (h.2.2.2.2.1 a b x).1⟩

theorem deckTransform_mem_tube [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) : L.deckTransform a b x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform a b x) < ρ
  rw [(deckTransform_zero_add_threeHalvesRadius L).2.2]; exact hx

theorem conj_mul_star_conj_eq_star_of_sheet_relations [Fact CoverCoordinateDeckProperties] {K₁ K₂ Kt Kt' M G₁ G₂ c C Z : GaugeAmbientAlgebra 2 2} (hK₁ : K₁ ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hKt : Kt ∈ unitary (GaugeAmbientAlgebra 2 2)) (hG₁ : G₁ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hC : IsCentralUnitary C) (hZ : IsCentralUnitary Z) (hc : c ∈ ineffectiveKernel)
    (eC : Kt' * Kt = C) (eZ : Z = star K₂ * star M * K₁ * Kt) (eG : G₂ = c * star M * G₁ * M) :
    Kt' * (star K₁ * G₁ * K₁) * star Kt' * star (star K₂ * G₂ * K₂) = star c := by
  have s1 : Kt' = C * star Kt := by rw [← eC, mul_assoc, unitary_mul_star_self hKt, mul_one]
  have s2 : star K₂ * star M = Z * star Kt * star K₁ := by
    rw [eZ]; simp only [mul_assoc]; rw [mul_star_mul_cancel_left_of_mem_unitary hKt, unitary_mul_star_self hK₁, mul_one]
  have s3 : M * K₂ = K₁ * Kt * star Z := by
    have := congrArg star s2
    simpa [star_mul, mul_assoc] using this
  have s4 : star K₂ * G₂ * K₂ = c * (star Kt * (star K₁ * G₁ * K₁) * Kt) := by
    rw [eG]
    calc star K₂ * (c * star M * G₁ * M) * K₂ = (star K₂ * c) * (star M * G₁ * M * K₂) := by
          simp only [mul_assoc]
      _ = (c * star K₂) * (star M * G₁ * M * K₂) := by rw [← mul_comm_of_mem_ineffectiveKernel hc (star K₂)]
      _ = c * ((star K₂ * star M) * G₁ * (M * K₂)) := by simp only [mul_assoc]
      _ = c * (Z * (star Kt * (star K₁ * G₁ * K₁) * Kt) * star Z) := by
          rw [s2, s3]; simp only [mul_assoc]
      _ = c * (star Kt * (star K₁ * G₁ * K₁) * Kt) := by rw [mul_mul_star_eq_of_isCentralUnitary hZ]
  have s5 : Kt' * (star K₁ * G₁ * K₁) * star Kt' = star Kt * (star K₁ * G₁ * K₁) * Kt := by
    rw [s1, star_mul, star_star]
    calc C * star Kt * (star K₁ * G₁ * K₁) * (Kt * star C)
        = C * (star Kt * (star K₁ * G₁ * K₁) * Kt) * star C := by simp only [mul_assoc]
      _ = star Kt * (star K₁ * G₁ * K₁) * Kt := mul_mul_star_eq_of_isCentralUnitary hC _
  have hP : star Kt * (star K₁ * G₁ * K₁) * Kt ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    unitary_mul_mem (unitary_mul_mem (star_mem_unitary hKt) (unitary_mul_mem (unitary_mul_mem (star_mem_unitary hK₁) hG₁) hK₁)) hKt
  rw [s5, s4, star_mul, ← mul_assoc, unitary_mul_star_self hP, one_mul]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2}

theorem fibreRelated_screwMotion [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {yy : Fin 4 → ℝ} (heq : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H)
    (heq' : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H') {x : RealFourSpace} (hx : x ∈ tube ρ) : FibreRelated T H H' x (L.screwMotion x) := by
  have ops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  have h0u : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := ops.1
  have hdz : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube hx 1 0
  obtain ⟨γ, hγ, γ', hγ', he⟩ := heq.exists_kernel_intertwining
  obtain ⟨γ₁, hγ₁, γ₁', hγ₁', he'⟩ := heq'.exists_kernel_intertwining
  refine ⟨hx, hdz, (T.eq_iff_exists_deckTransform x hx _ hdz).2 ⟨1, 0, rfl⟩, screwMotionLift, h0u, star γ₁ * γ, mul_mem_ineffectiveKernel (star_mem_ineffectiveKernel hγ₁) hγ, ?_, ?_⟩
  · exact mul_star_eq_conj_of_screwMotion_intertwining h0u (heq.isSmoothUnitaryOn.mem_unitary x hx) (heq.isSmoothUnitaryOn.mem_unitary _ hdz) hγ hγ₁ (he x hx).1 (he' x hx).1
  · intro Y ξ hY hy hξ
    obtain ⟨-, -, hpl, -⟩ := ops.2.2.2.2.1 Y hY
    rw [((hpl ξ hξ).2 x ⟨hx, hy⟩).1, ← adjointAction_mul_apply, unitary_star_mul_self h0u, adjointAction_one_apply]

theorem fibreRelated_translation [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {yy : Fin 4 → ℝ} (heq : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H)
    (heq' : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H') {x : RealFourSpace} (hx : x ∈ tube ρ) : FibreRelated T H H' x (L.translation x) := by
  have ops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hdm : L.translation x ∈ tube ρ := deckTransform_mem_tube hx 0 1
  obtain ⟨γ, hγ, γ', hγ', he⟩ := heq.exists_kernel_intertwining
  obtain ⟨γ₁, hγ₁, γ₁', hγ₁', he'⟩ := heq'.exists_kernel_intertwining
  refine ⟨hx, hdm, (T.eq_iff_exists_deckTransform x hx _ hdm).2 ⟨0, 1, rfl⟩, 1, one_mem _, star γ₁' * γ',
    mul_mem_ineffectiveKernel (star_mem_ineffectiveKernel hγ₁') hγ', ?_, ?_⟩
  · have a1 : H (L.translation x) = star γ' * H x := by rw [(he x hx).2, star_mul_mul_cancel_left_of_mem_unitary (mem_unitary_of_mem_ineffectiveKernel hγ')]
    have a2 : H' (L.translation x) = star γ₁' * H' x := by rw [(he' x hx).2, star_mul_mul_cancel_left_of_mem_unitary (mem_unitary_of_mem_ineffectiveKernel hγ₁')]
    simp only [tubeGaugeMap, a1, a2, star_mul, star_star, star_one, mul_one, mul_assoc]
    rw [← mul_comm_of_mem_ineffectiveKernel hγ' (star (H x)), ← mul_assoc (H' x) γ', ← mul_comm_of_mem_ineffectiveKernel hγ' (H' x), mul_assoc]
  · intro Y ξ hY hy hξ
    obtain ⟨-, -, hpl, -⟩ := ops.2.2.2.2.1 Y hY
    rw [star_one, adjointAction_one_apply, ((hpl ξ hξ).2 x ⟨hx, hy⟩).2]

theorem fibreRelated_deckTransform [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {yy : Fin 4 → ℝ} (heq : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H)
    (heq' : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H') {x : RealFourSpace} (hx : x ∈ tube ρ) (m n : ℤ) : FibreRelated T H H' x (L.deckTransform m n x) := by
  have hdk := deckTransform_zero_add_threeHalvesRadius L
  have hn : ∀ n : ℤ, FibreRelated T H H' x (L.deckTransform 0 n x) := by
    intro n
    refine Int.induction_on n ?_ ?_ ?_
    · rw [hdk.1]; exact fibreRelated_refl hx
    · intro i ih
      have e : L.deckTransform 0 ((i : ℤ) + 1) x = L.translation (L.deckTransform 0 i x) := by
        show _ = L.deckTransform 0 1 (L.deckTransform 0 i x); rw [hdk.2.1]; congr 1 <;> ring
      rw [e]; exact fibreRelated_trans ih (fibreRelated_translation hd heq heq' (deckTransform_mem_tube hx 0 i))
    · intro i ih
      have e : L.deckTransform 0 (-(i : ℤ)) x = L.translation (L.deckTransform 0 (-(i : ℤ) - 1) x) := by
        show _ = L.deckTransform 0 1 _; rw [hdk.2.1]; congr 1 <;> ring
      have h2 := fibreRelated_translation hd heq heq' (T := T) (deckTransform_mem_tube (L := L) hx 0 (-(i : ℤ) - 1))
      rw [← e] at h2
      exact fibreRelated_trans ih (fibreRelated_symm h2)
  refine Int.induction_on m (hn n) ?_ ?_
  · intro i ih
    have e : L.deckTransform ((i : ℤ) + 1) n x = L.screwMotion (L.deckTransform i n x) := by
      show _ = L.deckTransform 1 0 (L.deckTransform i n x); rw [hdk.2.1]; congr 1 <;> ring
    rw [e]; exact fibreRelated_trans ih (fibreRelated_screwMotion hd heq heq' (deckTransform_mem_tube hx i n))
  · intro i ih
    have e : L.deckTransform (-(i : ℤ)) n x = L.screwMotion (L.deckTransform (-(i : ℤ) - 1) n x) := by
      show _ = L.deckTransform 1 0 _; rw [hdk.2.1]; congr 1 <;> ring
    have h2 := fibreRelated_screwMotion hd heq heq' (T := T) (deckTransform_mem_tube (L := L) hx (-(i : ℤ) - 1) n)
    rw [← e] at h2
    exact fibreRelated_trans ih (fibreRelated_symm h2)

theorem conj_tubeGaugeMap_sheets_mem_ineffectiveKernel [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {yy : Fin 4 → ℝ}
    (heq : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H) (heq' : IsDeckGaugeIntertwiner L ρ (typeIsotropy yy) screwMotionLift H') {x₁ x₂ : RealFourSpace} (hx₁ : x₁ ∈ tube ρ)
    (hx₂ : x₂ ∈ tube ρ) (hψ : T.coveringMap x₁ = T.coveringMap x₂) {b₁ : Fin 𝒜.numCharts} {W₁ : Set RealFourSpace} {k₁ : RealFourSpace → SpinGaugeMonoid 2 2}
    (hk₁ : T.DiagonalLift b₁ W₁ k₁) (h₁ : x₁ ∈ W₁) {b₂ : Fin 𝒜.numCharts} {W₂ : Set RealFourSpace} {k₂ : RealFourSpace → SpinGaugeMonoid 2 2}
    (hk₂ : T.DiagonalLift b₂ W₂ k₂) (h₂ : x₂ ∈ W₂) :
    transportGauge B b₂ b₁ (T.coveringMap x₁) (star (k₁ x₁).2.2 * tubeGaugeMap H H' x₁ * (k₁ x₁).2.2) *
      star (star (k₂ x₂).2.2 * tubeGaugeMap H H' x₂ * (k₂ x₂).2.2) ∈ ineffectiveKernel := by
  obtain ⟨m, n, hdk⟩ := (T.eq_iff_exists_deckTransform x₁ hx₁ x₂ hx₂).1 hψ
  have hrl : FibreRelated T H H' x₁ x₂ := by rw [hdk]; exact fibreRelated_deckTransform hd heq heq' hx₁ m n
  obtain ⟨-, -, -, M, hM, c, hc, hG, hL⟩ := hrl
  have hq₁ : T.coveringMap x₁ ∈ (𝒜.chart b₁).source := (hk₁.subset h₁).2
  have hq₂ : T.coveringMap x₁ ∈ (𝒜.chart b₂).source := hψ ▸ (hk₂.subset h₂).2
  have spec := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd).2
  have hK₁ := (mem_unitary_components_of_mem_unitary (hk₁.transition.mem_unitary x₁ h₁)).2
  have hK₂ := (mem_unitary_components_of_mem_unitary (hk₂.transition.mem_unitary x₂ h₂)).2
  have hKt := gaugeTransition_mem_unitary (B := B) hq₁ hq₂
  have hZad : ∀ ζ, InfinitesimalGaugeAlgebra.adjointAction (star (k₂ x₂).2.2 * star M * (k₁ x₁).2.2 * gaugeTransition B b₁ b₂ (T.coveringMap x₁)) ζ = ζ := by
    intro ζ
    have hξ := isSmoothSectionOn_adjointCocycle_adjointAction (B := B) b₂ ζ
    have e₁ := ((spec b₁ W₁ k₁ hk₁).2 x₁ h₁ _ (𝒜.chart b₂).open_source hq₂).2.2.2.1 _ hξ
    have e₂ := ((spec b₂ W₂ k₂ hk₂).2 x₂ h₂ _ (𝒜.chart b₂).open_source (hψ ▸ hq₂)).2.2.2.1 _ hξ
    have e₃ := hL _ _ (𝒜.chart b₂).open_source hq₂ hξ
    rw [e₁, e₂] at e₃
    beta_reduce at e₃
    have hs : InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition b₂ b₂ (𝒜.chart b₂ (T.coveringMap x₂))).2.2 ζ = ζ := by
      rw [← hψ]; exact adjointAction_apply_of_central (isCentralUnitary_gaugeTransition_self (B := B) hq₂).1 (isCentralUnitary_gaugeTransition_self (B := B) hq₂).2 ζ
    rw [hs] at e₃
    rw [adjointAction_mul_apply, adjointAction_mul_apply, adjointAction_mul_apply]
    show InfinitesimalGaugeAlgebra.adjointAction (star (k₂ x₂).2.2) (InfinitesimalGaugeAlgebra.adjointAction (star M) (InfinitesimalGaugeAlgebra.adjointAction (k₁ x₁).2.2
      (InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition b₁ b₂ (𝒜.chart b₁ (T.coveringMap x₁))).2.2 ζ))) = ζ
    rw [← e₃, ← adjointAction_mul_apply, unitary_star_mul_self hK₂, adjointAction_one_apply]
  have hZu : star (k₂ x₂).2.2 * star M * (k₁ x₁).2.2 * gaugeTransition B b₁ b₂ (T.coveringMap x₁) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    unitary_mul_mem (unitary_mul_mem (unitary_mul_mem (star_mem_unitary hK₂) (star_mem_unitary hM)) hK₁) hKt
  have hZ : IsCentralUnitary (star (k₂ x₂).2.2 * star M * (k₁ x₁).2.2 * gaugeTransition B b₁ b₂ (T.coveringMap x₁)) :=
    ⟨hZu, mul_comm_of_adjointAction_fixed hZu hZad⟩
  obtain ⟨z, hz, ez⟩ := gaugeTransition_cocycle (B := B) hq₂ hq₁ hq₂
  have hC : IsCentralUnitary (z * gaugeTransition B b₂ b₂ (T.coveringMap x₁)) := isCentralUnitary_mul hz (isCentralUnitary_gaugeTransition_self hq₂)
  have hG₁ : tubeGaugeMap H H' x₁ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    unitary_mul_mem (heq'.isSmoothUnitaryOn.mem_unitary x₁ hx₁) (star_mem_unitary (heq.isSmoothUnitaryOn.mem_unitary x₁ hx₁))
  show gaugeTransition B b₂ b₁ (T.coveringMap x₁) * (star (k₁ x₁).2.2 * tubeGaugeMap H H' x₁ * (k₁ x₁).2.2) * star (gaugeTransition B b₂ b₁ (T.coveringMap x₁)) *
      star (star (k₂ x₂).2.2 * tubeGaugeMap H H' x₂ * (k₂ x₂).2.2) ∈ ineffectiveKernel
  rw [conj_mul_star_conj_eq_star_of_sheet_relations hK₁ hKt hG₁ hC hZ hc ez rfl hG]
  exact star_mem_ineffectiveKernel hc

end
end RealizationUniqueness
end MonopoleEquations
