import MonopoleEquations.BubblingCompactness.LintegralConcentrationCriterion
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

structure IsolatingBumpFamily (𝒜 : FiniteAtlas X) (S : Finset X) (a : X → Fin 𝒜.numCharts) (r : X → ℝ) (β : X → X → ℝ) :
    Prop where
  mem_chart_source : ∀ p ∈ S, p ∈ (𝒜.chart (a p)).source
  radius_pos : ∀ p ∈ S, 0 < r p
  ball_subset_chartTarget : ∀ p ∈ S, ball (𝒜.chart (a p) p) (2 * r p) ⊆ 𝒜.chartTarget (a p)
  eq_of_mem_ball : ∀ p ∈ S, ∀ q ∈ S, q ∈ (𝒜.chart (a p)).source →
    𝒜.chart (a p) q ∈ Metric.ball (𝒜.chart (a p) p) (2 * r p) → q = p
  continuous : ∀ p ∈ S, Continuous (β p)
  apply_self : ∀ p ∈ S, β p p = 1
  mem_closedBall_of_mem_tsupport : ∀ p ∈ S, ∀ x ∈ tsupport (β p),
    x ∈ (𝒜.chart (a p)).source ∧ 𝒜.chart (a p) x ∈ closedBall (𝒜.chart (a p) p) (r p)
  exists_nhds_eq_one_and_eq_zero : ∀ p ∈ S, ∃ N ∈ 𝓝 p, ∀ x ∈ N, β p x = 1 ∧ ∀ q ∈ S, q ≠ p → β q x = 0

theorem exists_isolatingBumpFamily [T2Space X] [CompactSpace X] (𝒜 : FiniteAtlas X) (S : Finset X) (a : X → Fin 𝒜.numCharts)
    (ha : ∀ p ∈ S, p ∈ (𝒜.chart (a p)).source) (R : X → ℝ) (hR : ∀ p ∈ S, 0 < R p) :
    ∃ (r : X → ℝ) (β : X → X → ℝ), IsolatingBumpFamily 𝒜 S a r β ∧ ∀ p ∈ S, 2 * r p ≤ R p := by
  obtain ⟨W, hW, hdisj⟩ := (S.finite_toSet).t2_separation
  have key : ∀ p ∈ S, ∃ (rp : ℝ) (βp : X → ℝ), 0 < rp ∧ 2 * rp ≤ R p ∧
      Metric.ball (𝒜.chart (a p) p) (2 * rp) ⊆ (𝒜.chart (a p)).target ∧
      (∀ y ∈ Metric.ball (𝒜.chart (a p) p) (2 * rp), (𝒜.chart (a p)).symm y ∈ W p) ∧
      Continuous βp ∧ βp p = 1 ∧
      (∀ x ∈ tsupport βp, x ∈ (𝒜.chart (a p)).source ∧ 𝒜.chart (a p) x ∈ closedBall (𝒜.chart (a p) p) rp) ∧
      ∃ N ∈ 𝓝 p, ∀ x ∈ N, βp x = 1 ∧ x ∈ W p := by
    intro p hp
    set φa := 𝒜.chart (a p) with hφa
    set z := φa p with hzdef
    have hz : z ∈ φa.target := φa.map_source (ha p hp)
    have hsymm : φa.symm z = p := φa.left_inv (ha p hp)
    have hN : φa.target ∩ φa.symm ⁻¹' W p ∈ 𝓝 z :=
      inter_mem (φa.open_target.mem_nhds hz) ((φa.continuousAt_symm hz).preimage_mem_nhds
        (by rw [hsymm]; exact (hW p).2.mem_nhds (hW p).1))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
    set rp := min δ (R p) / 2 with hrp
    have hrp0 : 0 < rp := by have := hR p hp; positivity
    have h2δ : 2 * rp ≤ δ := by rw [hrp]; linarith [min_le_left δ (R p)]
    have h2R : 2 * rp ≤ R p := by rw [hrp]; linarith [min_le_right δ (R p)]
    have hb2 : Metric.ball z (2 * rp) ⊆ φa.target ∩ φa.symm ⁻¹' W p :=
      (ball_subset_ball h2δ).trans hball
    have hcl : closedBall z rp ⊆ Metric.ball z (2 * rp) := closedBall_subset_ball (by linarith)
    have hcl2 : closedBall z (rp / 2) ⊆ closedBall z rp := closedBall_subset_closedBall (by linarith)
    have hC1 : IsClosed (φa.symm '' closedBall z (rp / 2)) :=
      ((isCompact_closedBall z (rp / 2)).image_of_continuousOn
        (φa.continuousOn_symm.mono fun y hy => (hb2 (hcl (hcl2 hy))).1)).isClosed
    have hC0 : IsClosed (φa.source ∩ φa ⁻¹' Metric.ball z rp)ᶜ :=
      (φa.isOpen_inter_preimage isOpen_ball).isClosed_compl
    have hd : Disjoint (φa.source ∩ φa ⁻¹' Metric.ball z rp)ᶜ (φa.symm '' closedBall z (rp / 2)) := by
      rw [Set.disjoint_left]
      rintro x hx0 ⟨y, hy, rfl⟩
      have hyT : y ∈ φa.target := (hb2 (hcl (hcl2 hy))).1
      apply hx0
      refine ⟨φa.map_target hyT, ?_⟩
      rw [mem_preimage, φa.right_inv hyT]
      exact closedBall_subset_ball (by linarith) hy
    obtain ⟨fb, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hC0 hC1 hd
    refine ⟨rp, fb, hrp0, h2R, fun y hy => (hb2 hy).1, fun y hy => (hb2 hy).2, fb.continuous,
      h1 ⟨z, mem_closedBall_self (by positivity), hsymm⟩, ?_, ?_⟩
    · have hK : IsClosed (φa.symm '' closedBall z rp) :=
        ((isCompact_closedBall z rp).image_of_continuousOn
          (φa.continuousOn_symm.mono fun y hy => (hb2 (hcl hy)).1)).isClosed
      have hsupp : tsupport fb ⊆ φa.symm '' closedBall z rp := by
        refine closure_minimal (fun x hx => ?_) hK
        by_contra hxK
        apply hx
        refine h0 fun hx1 => hxK ⟨φa x, ball_subset_closedBall hx1.2, φa.left_inv hx1.1⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hsupp hx
      have hyT : y ∈ φa.target := (hb2 (hcl hy)).1
      exact ⟨φa.map_target hyT, by rw [φa.right_inv hyT]; exact hy⟩
    · refine ⟨φa.source ∩ φa ⁻¹' Metric.ball z (rp / 2),
        (φa.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨ha p hp, mem_ball_self (by positivity)⟩,
        fun x hx => ⟨h1 ⟨φa x, ball_subset_closedBall hx.2, φa.left_inv hx.1⟩, ?_⟩⟩
      have := (hb2 (ball_subset_ball (by linarith) hx.2)).2
      rwa [mem_preimage, φa.left_inv hx.1] at this
  choose! r β hrβ using key
  have hW' : ∀ p ∈ S, ∀ q ∈ S, ∀ x, x ∈ W p → x ∈ W q → q = p := by
    intro p hp q hq x hxp hxq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hp) hne) hxq hxp
  have htW : ∀ q ∈ S, ∀ x ∈ tsupport (β q), x ∈ W q := by
    intro q hq x hx
    obtain ⟨hxs, hxb⟩ := (hrβ q hq).2.2.2.2.2.2.1 x hx
    have := (hrβ q hq).2.2.2.1 _ (closedBall_subset_ball (by linarith [(hrβ q hq).1]) hxb)
    rwa [(𝒜.chart (a q)).left_inv hxs] at this
  refine ⟨r, β, ⟨ha, fun p hp => (hrβ p hp).1, fun p hp => (hrβ p hp).2.2.1,
    fun p hp q hq hqs hqb => ?_, fun p hp => (hrβ p hp).2.2.2.2.1,
    fun p hp => (hrβ p hp).2.2.2.2.2.1, fun p hp => (hrβ p hp).2.2.2.2.2.2.1,
    fun p hp => ?_⟩, fun p hp => (hrβ p hp).2.1⟩
  · have := (hrβ p hp).2.2.2.1 _ hqb
    rw [(𝒜.chart (a p)).left_inv hqs] at this
    exact hW' p hp q hq q this (hW q).1
  · obtain ⟨N, hN, hN1⟩ := (hrβ p hp).2.2.2.2.2.2.2
    refine ⟨N, hN, fun x hx => ⟨(hN1 x hx).1, fun q hq hqp => ?_⟩⟩
    refine image_eq_zero_of_notMem_tsupport fun hxt => hqp ?_
    exact hW' p hp q hq x (hN1 x hx).2 (htW q hq x hxt)

end

end PointMassDecomposition
end MonopoleEquations
