import MonopoleEquations.BubblingCompactness.ChartBallRadialProfile
open scoped ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace IsomorphismExtensionAcrossPoints

def puncturedChartBallPreimage {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (R : X → ℝ) (p : X) :
    Set X :=
  ((𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (4 * R p)) \ {p}

def chartSourceDiffBallPreimages {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (S : Set X) (R : X → ℝ)
    (b : Fin 𝒜.numCharts) : Set X :=
  (𝒜.chart b).source \ ⋃ q ∈ S, chartClosedBall 𝒜 q (2 * R q)

theorem exists_isOpen_isIsoOver_compl_of_finite [Fact IsoOverProperties] (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (r s : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (S : Set X)
    (hP : P.IsQuaternionicUnitary) (hS : S.Finite) : ∃ Ω : Set X, IsOpen Ω ∧ closure Ω ⊆ Sᶜ ∧
      ∀ (B₁ B₂ : LiftedPrincipalBundle P 𝒜) g, HasSameSpinAndCocycleDefect B₁ B₂ → IsIsoOver B₁ B₂ Ω g → ∃ g', IsIsoOver B₁ B₂ Sᶜ g' := by
  obtain ⟨R, hR, hdis⟩ := exists_radii_disjoint_chartClosedBall 𝒜 hS
  have hK : ∀ p ρ, ρ ≤ 4 * R p → IsClosed (chartClosedBall 𝒜 p ρ) := fun p ρ h =>
    isClosed_chartClosedBall 𝒜 p ((closedBall_subset_closedBall h).trans (hR p).2)
  have hΩo : IsOpen (⋃ q ∈ S, chartClosedBall 𝒜 q (R q))ᶜ :=
    (hS.isClosed_biUnion fun q _ => hK q _ (by linarith [(hR q).1])).isOpen_compl
  refine ⟨(⋃ q ∈ S, chartClosedBall 𝒜 q (R q))ᶜ, hΩo, ?_, ?_⟩
  · intro p hpc hpS
    have ho := (𝒜.chart (𝒜.chartIndex p)).isOpen_inter_preimage (isOpen_ball (x := 𝒜.chart (𝒜.chartIndex p) p)
      (ε := R p))
    obtain ⟨y, ⟨hy1, hy2⟩, hyΩ⟩ :=
      mem_closure_iff.1 hpc _ ho ⟨mem_chart_chartIndex_source 𝒜 p, by simpa using (hR p).1⟩
    exact hyΩ (mem_biUnion hpS ⟨hy1, ball_subset_closedBall hy2⟩)
  intro B₁ B₂ g hsib hiso
  have hO2Ω : ∀ b, chartSourceDiffBallPreimages 𝒜 S R b ⊆ (⋃ q ∈ S, chartClosedBall 𝒜 q (R q))ᶜ := fun b y hy hmem => by
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hmem
    exact hy.2 (mem_biUnion hq (chartClosedBall_mono 𝒜 q (by linarith [(hR q).1]) hyq))
  have hO1 : ∀ p, ∀ x ∈ 𝒜.chartTargetOver (puncturedChartBallPreimage 𝒜 R p) (𝒜.chartIndex p),
      x ≠ 𝒜.chart (𝒜.chartIndex p) p ∧ ‖x - 𝒜.chart (𝒜.chartIndex p) p‖ < 4 * R p := by
    intro p x hx
    obtain ⟨hxU, ⟨_, hb⟩, hne⟩ := hx
    have e : 𝒜.chart (𝒜.chartIndex p) ((𝒜.chart (𝒜.chartIndex p)).symm x) = x := (𝒜.chart _).right_inv hxU
    rw [mem_preimage, e, mem_ball, dist_eq_norm] at hb
    refine ⟨fun h => hne ?_, hb⟩
    rw [h, (𝒜.chart _).left_inv (mem_chart_chartIndex_source 𝒜 p)]
    exact mem_singleton p
  have hmaps : ∀ p ∈ S, MapsTo (radialPushToAnnulus (𝒜.chart (𝒜.chartIndex p) p) (R p)) (𝒜.chartTargetOver (puncturedChartBallPreimage 𝒜 R p) (𝒜.chartIndex p))
      (𝒜.chartTargetOver (⋃ q ∈ S, chartClosedBall 𝒜 q (R q))ᶜ (𝒜.chartIndex p)) := by
    intro p hp x hx
    obtain ⟨hne, hlt⟩ := hO1 p x hx
    have hn := norm_radialPushToAnnulus_sub (R := R p) (hR p).1 hne
    have h1 := lt_radialProfile (hR p).1 (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have h2 := radialProfile_lt (hR p).1 hlt
    have htc : radialPushToAnnulus (𝒜.chart (𝒜.chartIndex p) p) (R p) x ∈ closedBall (𝒜.chart (𝒜.chartIndex p) p) (4 * R p) := by
      rw [mem_closedBall, dist_eq_norm, hn]; exact h2.le
    have htU := (hR p).2 htc
    refine ⟨htU, fun hmem => ?_⟩
    obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.1 hmem
    have hpK : (𝒜.chart (𝒜.chartIndex p)).symm (radialPushToAnnulus (𝒜.chart (𝒜.chartIndex p) p) (R p) x) ∈ chartClosedBall 𝒜 p (4 * R p) :=
      ⟨(𝒜.chart _).map_target htU, by rw [mem_preimage, (𝒜.chart _).right_inv htU]; exact htc⟩
    by_cases hpq : p = q
    · subst hpq
      have := hqK.2
      rw [mem_preimage, (𝒜.chart _).right_inv htU, mem_closedBall, dist_eq_norm, hn] at this
      linarith
    · exact disjoint_left.1 (hdis p hp q hq hpq) hpK (chartClosedBall_mono 𝒜 q (by linarith [(hR q).1]) hqK)
  refine Exists.imp (fun g' h => h.1) (((Fact.out : IsoOverProperties) X r s V P 𝒜 B₁ B₂ B₂ hP).2.2.2.2.2.2 hsib Sᶜ
    (S ⊕ Fin 𝒜.numCharts) (Sum.elim (fun p => 𝒜.chartIndex p.1) id) (Sum.elim (fun p => puncturedChartBallPreimage 𝒜 R p.1) (chartSourceDiffBallPreimages 𝒜 S R))
    (Sum.elim (fun p x => g (𝒜.chartIndex p.1) (radialPushToAnnulus (𝒜.chart (𝒜.chartIndex p.1) p.1) (R p.1) x)) g) ?_ ?_ ?_)
  · rintro (⟨p, hp⟩ | b)
    · refine ⟨((𝒜.chart _).isOpen_inter_preimage isOpen_ball).sdiff isClosed_singleton,
        sdiff_subset.trans inter_subset_left, ?_⟩
      exact ⟨(hiso.isSmoothUnitaryOn _).contDiffOn.comp ((contDiffOn_radialPushToAnnulus _ _).mono fun x hx => (hO1 p x hx).1)
        (hmaps p hp), fun x hx => (hiso.isSmoothUnitaryOn _).mem_unitary _ (hmaps p hp hx)⟩
    · refine ⟨(𝒜.chart b).open_source.sdiff
        (hS.isClosed_biUnion fun q _ => hK q _ (by linarith [(hR q).1])), sdiff_subset, ?_⟩
      exact ⟨(hiso.isSmoothUnitaryOn b).contDiffOn.mono fun x hx => ⟨hx.1, hO2Ω b hx.2⟩,
        fun x hx => (hiso.isSmoothUnitaryOn b).mem_unitary x ⟨hx.1, hO2Ω b hx.2⟩⟩
  · ext y
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hy
      by_cases h : y ∈ ⋃ q ∈ S, chartClosedBall 𝒜 q (2 * R q)
      · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 h
        refine ⟨Sum.inl ⟨q, hq⟩, ⟨⟨hyq.1, ?_⟩, ?_⟩⟩
        · have := hyq.2
          rw [mem_preimage, mem_closedBall] at this
          rw [mem_preimage, mem_ball]
          linarith [(hR q).1]
        · rintro rfl
          exact hy hq
      · exact ⟨Sum.inr (𝒜.chartIndex y), mem_chart_chartIndex_source 𝒜 y, h⟩
    · rintro ⟨(⟨p, hp⟩ | b), hy⟩ hyS
      · obtain ⟨⟨hs, hb⟩, hne⟩ := hy
        apply hne
        by_contra hyp
        have hpK : y ∈ chartClosedBall 𝒜 p (4 * R p) := ⟨hs, ball_subset_closedBall hb⟩
        exact disjoint_left.1 (hdis p hp y hyS (by rintro rfl; exact hyp (mem_singleton _))) hpK
          (self_mem_chartClosedBall 𝒜 y (by linarith [(hR y).1]))
      · exact hy.2 (mem_biUnion hyS (self_mem_chartClosedBall 𝒜 y (by linarith [(hR y).1])))
  · rintro (⟨p, hp⟩ | b) (⟨q, hq⟩ | b') x ⟨hxU, hx1, hx2⟩
    · dsimp only [Sum.elim_inl] at hxU hx1 hx2 ⊢
      by_cases hpq : p = q
      · subst hpq
        obtain ⟨z, hz, e1, e2⟩ := exists_shared_self_transition hsib hxU
        have hψ : 𝒜.transition (𝒜.chartIndex p) (𝒜.chartIndex p) x = x := (𝒜.chart _).right_inv hxU
        rw [hψ]
        unfold SpinGaugeMonoid.gaugePart
        rw [e1, e2]
        exact mul_gaugePart_comm_of_central hz.2.1 _
      · exact (disjoint_left.1 (hdis p hp q hq hpq) ⟨hx1.1.1, ball_subset_closedBall hx1.1.2⟩
          ⟨hx2.1.1, ball_subset_closedBall hx2.1.2⟩).elim
    · dsimp only [Sum.elim_inl, Sum.elim_inr, id] at hxU hx1 hx2 ⊢
      have e : 𝒜.chart (𝒜.chartIndex p) ((𝒜.chart (𝒜.chartIndex p)).symm x) = x := (𝒜.chart _).right_inv hxU
      have hfar : 2 * R p ≤ ‖x - 𝒜.chart (𝒜.chartIndex p) p‖ := by
        by_contra h
        replace h := not_le.1 h
        exact hx2.2 (mem_biUnion hp ⟨hx1.1.1, by
          rw [mem_preimage, e, mem_closedBall, dist_eq_norm]; exact h.le⟩)
      rw [radialPushToAnnulus_eq_self (hR p).1 hfar]
      exact hiso.intertwines_transition _ _ x ⟨⟨hxU, hx2.1⟩, ⟨hxU, hO2Ω b' hx2⟩⟩
    · dsimp only [Sum.elim_inl, Sum.elim_inr, id] at hxU hx1 hx2 ⊢
      have hfar : 2 * R q ≤ ‖𝒜.transition b (𝒜.chartIndex q) x - 𝒜.chart (𝒜.chartIndex q) q‖ := by
        by_contra h
        replace h := not_le.1 h
        exact hx1.2 (mem_biUnion hq ⟨hx2.1.1, by
          rw [mem_preimage, mem_closedBall, dist_eq_norm]; exact h.le⟩)
      rw [radialPushToAnnulus_eq_self (hR q).1 hfar]
      exact hiso.intertwines_transition _ _ x ⟨⟨hxU, hx2.1.1⟩, ⟨hxU, hO2Ω b hx1⟩⟩
    · dsimp only [Sum.elim_inr, id] at hxU hx1 hx2 ⊢
      exact hiso.intertwines_transition b b' x ⟨⟨hxU, hx2.1⟩, ⟨hxU, hO2Ω b hx1⟩⟩

end IsomorphismExtensionAcrossPoints

theorem isoExtendsOffFiniteSet [Fact IsoOverProperties] : IsoExtendsOffFiniteSet := IsomorphismExtensionAcrossPoints.exists_isOpen_isIsoOver_compl_of_finite

instance instFactIsoOverExtension [Fact IsoOverProperties] : Fact IsoExtendsOffFiniteSet := ⟨isoExtendsOffFiniteSet⟩

end MonopoleEquations
