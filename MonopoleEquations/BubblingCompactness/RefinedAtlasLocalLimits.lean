import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RefinedAtlasGaugeLimit

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {ι : Type}

structure RefinedChartLimit (l : Filter ι) (M : ι → CompatibleMetric B) (M' : CompatibleMetric B) (c : ι → Configuration 𝒜 r s V)
    (S : Set X) (p : X) (a : Fin 𝒜.numCharts) (ρ : ℝ) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s)
    (Φ : RealFourSpace → V) : Prop where
  mem_chart_source : p ∈ (𝒜.chart a).source
  radius_pos : 0 < ρ
  ball_subset_domain : ball (𝒜.chart a p) ρ ⊆ 𝒜.chartTarget a
  eq_center_of_mem_ball : ∀ q ∈ S, q ∈ (𝒜.chart a).source → 𝒜.chart a q ∈ ball (𝒜.chart a p) ρ → q = p
  contDiffOn_potential : ContDiffOn ℝ ∞ A (ball (𝒜.chart a p) ρ)
  contDiffOn_spinor : ContDiffOn ℝ ∞ Φ (ball (𝒜.chart a p) ρ)
  convergesAfterGauge : ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) a) g
    ⟨ball (𝒜.chart a p) ρ ∩ (𝒜.chart a).symm ⁻¹' Sᶜ, M'.frame a, A, Φ⟩
  exists_ballFamily_of_mem : p ∈ S → ∃ κ E, BoundedEnergyOnBall l (fun n => (M n).localConfiguration (c n) a) (𝒜.chart a p) ρ (M'.frame a) κ E

theorem eventuallySmoothLocally_localConfiguration {l : Filter ι} {M : ι → CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {a : Fin 𝒜.numCharts} {U : Set RealFourSpace}
    (hc : ∀ᶠ n in l, (M n).IsSmoothConfiguration (c n)) (hU : U ⊆ 𝒜.chartTarget a) (hUo : IsOpen U) :
    EventuallySmoothLocally l (fun n => (M n).localConfiguration (c n) a) U := by
  intro x hx
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hUo x hx
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hc] with n hn
  have hs : ball x ρ ⊆ 𝒜.chartTarget a := hb.trans hU
  exact ⟨⟨isOpen_ball, ((M n).frame_isSmoothOn a).contDiffOn.mono hs, fun y hy => ((M n).frame_isSmoothOn a).isInvertible y (hs hy)⟩,
    (hn.isConnection.smooth a).mono hs, (hn.isSmoothSection.1 a).mono hs⟩

theorem boundedEnergyOnBall_mono {l : Filter ι} {D : ι → LocalConfiguration r s V} {z : RealFourSpace} {R R' : ℝ} {e' : Frame} {κ E : ℝ}
    (h : BoundedEnergyOnBall l D z R e' κ E) (h0 : 0 < R') (hR : R' ≤ R) : BoundedEnergyOnBall l D z R' e' κ E := by
  have hs : ball z R' ⊆ ball z R := ball_subset_ball hR
  refine ⟨h0, ⟨isOpen_ball, h.frame_isSmoothOn.contDiffOn.mono hs, fun y hy => h.frame_isSmoothOn.isInvertible y (hs hy)⟩,
    ⟨isOpen_ball, h.tendsto_frame.contDiffOn.mono hs, fun x hx k => h.tendsto_frame.tendsto_iteratedFDeriv x (hs hx) k⟩, ?_⟩
  filter_upwards [h.eventually_isSmooth_and_bounded] with n hn
  obtain ⟨hok, hκ, hi, hE⟩ := hn
  refine ⟨⟨⟨isOpen_ball, hok.frame_isSmoothOn.contDiffOn.mono hs, fun y hy => hok.frame_isSmoothOn.isInvertible y (hs hy)⟩,
    hok.potential_contDiffOn.mono hs, hok.spinor_contDiffOn.mono hs⟩, fun y hy => hκ y (hs hy), hi.mono_set hs, le_trans ?_ hE⟩
  refine setIntegral_mono_set hi (Eventually.of_forall fun y => ?_) hs.eventuallyLE
  show 0 ≤ (D n).fieldStrengthNormSq y
  unfold LocalConfiguration.fieldStrengthNormSq
  positivity

theorem exists_refinedChartLimit_of_not_mem [Fact StarConvexGaugeLimitExists] [FiniteDimensional ℝ V] [T2Space X] {l : Ultrafilter ι}
    {M : ι → CompatibleMetric B} {M' : CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {S : Set X} (hP : P.IsQuaternionicUnitary)
    (hfam : GlobalCompactnessHypotheses (l : Filter ι) M M' c S) {p : X} (hp : p ∉ S) :
    ∃ a ρ g A Φ, RefinedChartLimit (l : Filter ι) M M' c S p a ρ g A Φ := by
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  have hO : IsOpen ((𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' Sᶜ) :=
    (𝒜.chart a).isOpen_inter_preimage_symm hfam.finite_singularSet.isClosed.isOpen_compl
  have hz : 𝒜.chart a p ∈ (𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' Sᶜ :=
    ⟨(𝒜.chart a).map_source ha, by simpa [mem_preimage, (𝒜.chart a).left_inv ha] using hp⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hO _ hz
  have hbU : ball (𝒜.chart a p) ρ ⊆ 𝒜.chartTarget a := fun y hy => (hb hy).1
  have hbS : ball (𝒜.chart a p) ρ ⊆ 𝒜.chartTargetOver Sᶜ a := hb
  obtain ⟨g, A', Φ', hG, -⟩ := (Fact.out : StarConvexGaugeLimitExists) r s V P (fun _ => 0) hP ι l
    (fun n => (M n).localConfiguration (c n) a) (ball (𝒜.chart a p) ρ) (𝒜.chart a p) (M'.frame a)
    ⟨isOpen_ball, (M'.frame_isSmoothOn a).contDiffOn.mono hbU, fun y hy => (M'.frame_isSmoothOn a).isInvertible y (hbU hy)⟩
    ((convex_ball _ _).starConvex (mem_ball_self hρ)) (eventuallySmoothLocally_localConfiguration hfam.eventually_isSmoothConfiguration hbU isOpen_ball)
    ⟨isOpen_ball, (hfam.frame_tendstoSmoothLocally a).contDiffOn.mono hbU, fun x hx k => (hfam.frame_tendstoSmoothLocally a).tendsto_iteratedFDeriv x (hbU hx) k⟩
    (fun x hx => hfam.jetBounded_off_singularSet a x (hbS hx))
  have hinter : ball (𝒜.chart a p) ρ ∩ (𝒜.chart a).symm ⁻¹' Sᶜ = ball (𝒜.chart a p) ρ :=
    inter_eq_left.2 fun y hy => (hb hy).2
  refine ⟨a, ρ, g, A', Φ', ⟨ha, hρ, hbU, ?_, hG.tendsto_potential.contDiffOn, hG.tendsto_spinor.contDiffOn, ?_, fun h => absurd h hp⟩⟩
  · intro q hq hqs hqb
    have h2 := (hb hqb).2
    rw [mem_preimage, (𝒜.chart a).left_inv hqs] at h2
    exact absurd hq h2
  · rw [hinter]; exact hG

theorem exists_refinedChartLimit_of_mem [Fact PuncturedBallLimitEverywhere] [FiniteDimensional ℝ V] [T2Space X] {l : Ultrafilter ι}
    {M : ι → CompatibleMetric B} {M' : CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {S : Set X} (hP : P.IsQuaternionicUnitary)
    (hfam : GlobalCompactnessHypotheses (l : Filter ι) M M' c S) {p : X} (hp : p ∈ S) :
    ∃ a ρ g A Φ, RefinedChartLimit (l : Filter ι) M M' c S p a ρ g A Φ := by
  obtain ⟨a, ha, R, hR, hball, hjets, κ, E, hBF⟩ := hfam.boundedEnergyOnBall_near_singularPoint p hp
  set F : Set RealFourSpace := 𝒜.chart a '' ((S ∩ (𝒜.chart a).source) \ {p}) with hFdef
  have hF : F.Finite := ((hfam.finite_singularSet.subset inter_subset_left).subset sdiff_subset).image _
  have hzF : 𝒜.chart a p ∉ F := by
    rintro ⟨q, ⟨⟨-, hqs⟩, hqp⟩, hq⟩
    apply hqp
    rw [mem_singleton_iff, ← (𝒜.chart a).left_inv hqs, hq, (𝒜.chart a).left_inv ha]
  obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl _ hzF
  have hR'' : 0 < min R δ := lt_min hR hδ
  have hsub : ball (𝒜.chart a p) (min R δ) ⊆ ball (𝒜.chart a p) R := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (𝒜.chart a p) (min R δ) ⊆ 𝒜.chartTarget a := hsub.trans hball
  have hpunct : ball (𝒜.chart a p) (min R δ) \ {𝒜.chart a p} ⊆ 𝒜.chartTargetOver Sᶜ a := by
    rintro y ⟨hy, hyz⟩
    have hyt : y ∈ (𝒜.chart a).target := hsubU hy
    refine ⟨hyt, ?_⟩
    show (𝒜.chart a).symm y ∉ S
    intro hyS
    have hqs := (𝒜.chart a).map_target hyt
    by_cases hq : (𝒜.chart a).symm y = p
    · apply hyz
      rw [mem_singleton_iff, ← (𝒜.chart a).right_inv hyt, hq]
    · exact hbδ (ball_subset_ball (min_le_right _ _) hy) ⟨_, ⟨⟨hyS, hqs⟩, hq⟩, (𝒜.chart a).right_inv hyt⟩
  have hpo : IsOpen (ball (𝒜.chart a p) (min R δ) \ {𝒜.chart a p}) := isOpen_ball.sdiff isClosed_singleton
  have hpU : ball (𝒜.chart a p) (min R δ) \ {𝒜.chart a p} ⊆ 𝒜.chartTarget a := sdiff_subset.trans hsubU
  obtain ⟨g, A', Φ', hA, hΦ, hG⟩ := (Fact.out : PuncturedBallLimitEverywhere) (𝒜.chart a p) r s V P (fun _ => 0) hP ι l
    (fun n => (M n).localConfiguration (c n) a) (M'.frame a) (min R δ) hR''
    ⟨isOpen_ball, (M'.frame_isSmoothOn a).contDiffOn.mono hsubU, fun y hy => (M'.frame_isSmoothOn a).isInvertible y (hsubU hy)⟩
    (eventuallySmoothLocally_localConfiguration hfam.eventually_isSmoothConfiguration hpU hpo)
    ⟨hpo, (hfam.frame_tendstoSmoothLocally a).contDiffOn.mono hpU, fun x hx k => (hfam.frame_tendstoSmoothLocally a).tendsto_iteratedFDeriv x (hpU hx) k⟩
    (fun x hx => hfam.jetBounded_off_singularSet a x (hpunct hx))
    (fun d => by
      obtain ⟨t, ht⟩ := hjets d
      exact ⟨t, fun y hy => ht y ⟨hsub hy.1, hy.2⟩⟩)
  have hhalf : min R δ / 2 ≤ min R δ := half_le_self hR''.le
  have hρ2 : ball (𝒜.chart a p) (min R δ / 2) ⊆ ball (𝒜.chart a p) (min R δ) := ball_subset_ball hhalf
  have hinter : ball (𝒜.chart a p) (min R δ / 2) ∩ (𝒜.chart a).symm ⁻¹' Sᶜ =
      ball (𝒜.chart a p) (min R δ / 2) \ {𝒜.chart a p} := by
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      refine ⟨hy, fun hyz => ?_⟩
      rw [mem_singleton_iff] at hyz
      rw [hyz, mem_preimage, (𝒜.chart a).left_inv ha] at hyS
      exact hyS hp
    · rintro ⟨hy, hyz⟩
      exact ⟨hy, (hpunct ⟨hρ2 hy, hyz⟩).2⟩
  refine ⟨a, min R δ / 2, g, A', Φ', ⟨ha, half_pos hR'', hρ2.trans hsubU, ?_, hA, hΦ, ?_, ?_⟩⟩
  · intro q hq hqs hqb
    by_contra hqp
    exact hbδ (ball_subset_ball (hhalf.trans (min_le_right _ _)) hqb) ⟨q, ⟨⟨hq, hqs⟩, hqp⟩, rfl⟩
  · rw [hinter]; exact hG
  · intro _
    exact ⟨κ, E, boundedEnergyOnBall_mono hBF (half_pos hR'') (hhalf.trans (min_le_left _ _))⟩

theorem exists_chart_restrict_ball [IsManifold (𝓡 4) ∞ X] (e : OpenPartialHomeomorph X RealFourSpace)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X) (p : X) (ρ : ℝ)
    (hsub : ball (e p) ρ ⊆ e.target) :
    ∃ c : OpenPartialHomeomorph X RealFourSpace, c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X ∧
      c.source = e.source ∩ e ⁻¹' ball (e p) ρ ∧ c.target = ball (e p) ρ ∧
      (c : X → RealFourSpace) = e ∧ (c.symm : RealFourSpace → X) = e.symm := by
  set s : Set X := e.source ∩ e ⁻¹' ball (e p) ρ with hs
  have hsopen : IsOpen s := e.isOpen_inter_preimage isOpen_ball
  have hsrc : (e.restr s).source = s := by
    rw [e.restr_source' s hsopen, hs, ← inter_assoc, inter_self]
  have htgt : (e.restr s).target = ball (e p) ρ := by
    have h1 : (e.restr s).target = e.target ∩ e.symm ⁻¹' s := by
      have h := congrArg PartialEquiv.target (e.restr_toPartialEquiv' s hsopen)
      simpa using h
    rw [h1]
    ext x
    constructor
    · rintro ⟨hx, -, hx2⟩
      have h2 : e (e.symm x) = x := e.right_inv hx
      rw [mem_preimage, h2] at hx2
      exact hx2
    · intro hx
      have hxt := hsub hx
      refine ⟨hxt, e.map_target hxt, ?_⟩
      have h2 : e (e.symm x) = x := e.right_inv hxt
      rw [mem_preimage, h2]
      exact hx
  exact ⟨e.restr s, restr_mem_maximalAtlas _ he hsopen, hsrc, htgt, rfl, rfl⟩

theorem exists_gaugeLimitOnRefinedAtlas [Fact StarConvexGaugeLimitExists] [Fact PuncturedBallLimitEverywhere] [FiniteDimensional ℝ V] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {l : Ultrafilter ι}
    {M : ι → CompatibleMetric B} {M' : CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {S : Set X} (hP : P.IsQuaternionicUnitary)
    (hfam : GlobalCompactnessHypotheses (l : Filter ι) M M' c S) :
    ∃ 𝒜' τ g c', GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c' := by
  have key : ∀ p, ∃ a ρ g A Φ, RefinedChartLimit (l : Filter ι) M M' c S p a ρ g A Φ := fun p => by
    by_cases hp : p ∈ S
    · exact exists_refinedChartLimit_of_mem hP hfam hp
    · exact exists_refinedChartLimit_of_not_mem hP hfam hp
  choose a ρ g A Φ hD using key
  choose ch hch hsrc htgt hcoe hsymm using fun p =>
    exists_chart_restrict_ball (𝒜.chart (a p)) (𝒜.chart_mem_maximalAtlas (a p)) p (ρ p) (hD p).ball_subset_domain
  have center : ∀ p ∈ S, ∀ q, p ∈ (ch q).source → p = q := by
    intro p hp q h
    rw [hsrc] at h
    exact (hD q).eq_center_of_mem_ball p hp h.1 h.2
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => (ch p).source)
    fun p _ => (ch p).open_source.mem_nhds (by
      rw [hsrc]; exact ⟨(hD p).mem_chart_source, mem_ball_self (hD p).radius_pos⟩)
  let f : Fin t.card → X := fun j => (t.equivFin.symm j : X)
  have hcov : ∀ p, ∃ j, p ∈ (ch (f j)).source := by
    intro p
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    refine ⟨t.equivFin ⟨q, hq⟩, ?_⟩
    simpa [f] using hpq
  let 𝒜' : FiniteAtlas X := ⟨t.card, fun j => ch (f j), fun j => hch _, hcov⟩
  have hU : ∀ j, 𝒜'.chartTarget j = ball (𝒜.chart (a (f j)) (f j)) (ρ (f j)) := fun j => htgt (f j)
  have hUO : ∀ j, 𝒜'.chartTargetOver Sᶜ j = ball (𝒜.chart (a (f j)) (f j)) (ρ (f j)) ∩
      (𝒜.chart (a (f j))).symm ⁻¹' Sᶜ := by
    intro j
    show (ch (f j)).target ∩ (ch (f j)).symm ⁻¹' Sᶜ = _
    rw [htgt, hsymm]
  refine ⟨𝒜', fun j => a (f j), fun j => g (f j), ⟨fun j => A (f j), fun j => Φ (f j)⟩,
    ⟨hfam, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    refine ⟨?_, hcoe _, hsymm _⟩
    show (ch (f j)).source ⊆ _
    rw [hsrc]
    exact inter_subset_left
  · intro p hp j j' h h'
    have e1 := center p hp (f j) h
    have e2 := center p hp (f j') h'
    exact t.equivFin.symm.injective (Subtype.ext (e1.symm.trans e2))
  · intro j
    show ContDiffOn ℝ ∞ (A (f j)) (𝒜'.chartTarget j)
    rw [hU]
    exact (hD _).contDiffOn_potential
  · intro j
    show ContDiffOn ℝ ∞ (Φ (f j)) (𝒜'.chartTarget j)
    rw [hU]
    exact (hD _).contDiffOn_spinor
  · intro j
    show ConvergesAfterGauge P (l : Filter ι) _ _ ⟨𝒜'.chartTargetOver Sᶜ j, _, _, _⟩
    rw [hUO]
    exact (hD _).convergesAfterGauge
  · intro p hp j hj
    have e1 := center p hp (f j) hj
    refine ⟨fun p' hp' hj' => (center p' hp' (f j) hj').trans e1.symm, ρ (f j), ?_⟩
    obtain ⟨κ, E, hB⟩ := (hD (f j)).exists_ballFamily_of_mem (e1 ▸ hp)
    refine ⟨κ, E, ?_, ?_⟩
    · rw [hU]
      show _ = ball ((ch (f j)) p) _
      rw [hcoe, e1]
    · show BoundedEnergyOnBall _ _ ((ch (f j)) p) _ _ _ _
      rw [hcoe, e1]
      exact hB

end RefinedAtlasGaugeLimit

theorem localLimitCoverExists_holds [Fact StarConvexGaugeLimitExists] [Fact PuncturedBallLimitEverywhere] : LocalLimitCoverExists := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M M' c hP S hfam
  exact RefinedAtlasGaugeLimit.exists_gaugeLimitOnRefinedAtlas hP hfam

instance instFactLocalLimitCoverExists [Fact StarConvexGaugeLimitExists] [Fact PuncturedBallLimitEverywhere] : Fact LocalLimitCoverExists :=
  ⟨localLimitCoverExists_holds⟩

end MonopoleEquations
