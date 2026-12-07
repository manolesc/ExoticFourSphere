import MonopoleEquations.ThinTubeGluing.TubeChartPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace TubeCoveringTopology

section
variable [Fact CoverCoordinateDeckProperties]

theorem threeHalvesRadius_deckTransform (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) : threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ((hL L).2.2.2.2.1 a b x).1

theorem exists_deckTransform_mem_fundamentalCell (L : DeckLattice) (x : RealFourSpace) : ∃ a b : ℤ, L.deckTransform a b x ∈ L.fundamentalCell := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨p, hp, -⟩ := (hL L).2.2.2.2.2.2.2.1 x
  exact ⟨p.1, p.2, hp⟩

theorem abs_le_mesh_of_mem_fundamentalCell (L : DeckLattice) (x : RealFourSpace) (hx : x ∈ L.fundamentalCell) : |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (hL L).2.2.2.2.2.2.2.2.2 x hx

theorem isOpen_tube (r : ℝ) : IsOpen (tube r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (hTT r).1

theorem isCompact_box (a r : ℝ) : IsCompact (box a r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (hbox a r).1

theorem threeHalvesRadius_nonneg (x : RealFourSpace) : 0 ≤ threeHalvesRadius x := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h6 x).2.1

theorem complexCoord_ne_zero_of_threeHalvesRadius_pos (x : RealFourSpace) (h : 0 < threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  intro h0
  have := (h6 x).1
  rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at this
  linarith

theorem contDiffOn_threeHalvesRadius : ContDiffOn ℝ ∞ threeHalvesRadius {x | planeComplexCoord x ≠ 0} := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact h5

theorem isOpen_complexCoord_ne_zero : IsOpen {x : RealFourSpace | planeComplexCoord x ≠ 0} := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact isOpen_ne_fun h9.continuous continuous_const

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem radius_coveringMap [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hx : x ∈ tube ρ) : T.radius (T.coveringMap x) = threeHalvesRadius x := by
  have h : ∃ y ∈ tube ρ, T.coveringMap y = T.coveringMap x := ⟨x, hx, rfl⟩
  unfold TubeCoveringChart.radius
  rw [dif_pos h]
  obtain ⟨hy, hyx⟩ := h.choose_spec
  obtain ⟨a, b, hab⟩ := (T.eq_iff_exists_deckTransform _ hy x hx).1 hyx
  have := threeHalvesRadius_deckTransform L a b h.choose
  rw [← hab] at this
  exact this.symm

theorem radius_eq_of_forall_coveringMap_ne {p : X} (h : ∀ x ∈ tube ρ, T.coveringMap x ≠ p) : T.radius p = ρ := by
  unfold TubeCoveringChart.radius
  rw [dif_neg]
  rintro ⟨x, hx, hxp⟩
  exact h x hx hxp

theorem radius_le [Fact CoverCoordinateDeckProperties] (p : X) : T.radius p ≤ ρ := by
  by_cases h : ∃ x ∈ tube ρ, T.coveringMap x = p
  · obtain ⟨x, hx, rfl⟩ := h
    rw [radius_coveringMap T hx]
    exact le_of_lt hx
  · push Not at h
    rw [radius_eq_of_forall_coveringMap_ne T h]

theorem radius_nonneg [Fact CoverCoordinateDeckProperties] (hρ : 0 ≤ ρ) (p : X) : 0 ≤ T.radius p := by
  by_cases h : ∃ x ∈ tube ρ, T.coveringMap x = p
  · obtain ⟨x, hx, rfl⟩ := h
    rw [radius_coveringMap T hx]
    exact threeHalvesRadius_nonneg x
  · push Not at h
    rw [radius_eq_of_forall_coveringMap_ne T h]
    exact hρ

theorem setOf_radius_lt_eq_image_tube [Fact CoverCoordinateDeckProperties] {r : ℝ} (hr : r ≤ ρ) : {p | T.radius p < r} = T.coveringMap '' tube r := by
  ext p
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hp
    by_cases h : ∃ x ∈ tube ρ, T.coveringMap x = p
    · obtain ⟨x, hx, rfl⟩ := h
      rw [radius_coveringMap T hx] at hp
      exact ⟨x, hp, rfl⟩
    · push Not at h
      rw [radius_eq_of_forall_coveringMap_ne T h] at hp
      linarith
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ tube ρ := show threeHalvesRadius x < ρ from lt_of_lt_of_le (show threeHalvesRadius x < r from hx) hr
    rw [radius_coveringMap T hx']
    exact hx

theorem setOf_radius_le_eq_image_box [Fact CoverCoordinateDeckProperties] {r : ℝ} (hr : r < ρ) : {p | T.radius p ≤ r} = T.coveringMap '' box L.mesh r := by
  ext p
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hp
    by_cases h : ∃ x ∈ tube ρ, T.coveringMap x = p
    · obtain ⟨x, hx, rfl⟩ := h
      rw [radius_coveringMap T hx] at hp
      obtain ⟨a, b, hc⟩ := exists_deckTransform_mem_fundamentalCell L x
      have hy : L.deckTransform a b x ∈ tube ρ := show threeHalvesRadius _ < ρ by rw [threeHalvesRadius_deckTransform]; exact hx
      refine ⟨L.deckTransform a b x, ⟨(abs_le_mesh_of_mem_fundamentalCell L _ hc).1, (abs_le_mesh_of_mem_fundamentalCell L _ hc).2, by rw [threeHalvesRadius_deckTransform]; exact hp⟩, ?_⟩
      exact ((T.eq_iff_exists_deckTransform x hx _ hy).2 ⟨a, b, rfl⟩).symm
    · push Not at h
      rw [radius_eq_of_forall_coveringMap_ne T h] at hp
      linarith
  · rintro ⟨x, ⟨-, -, hx⟩, rfl⟩
    have hx' : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
    rw [radius_coveringMap T hx']
    exact hx

theorem isClosed_setOf_radius_le [Fact CoverCoordinateDeckProperties] [T2Space X] {r : ℝ} (hr : r < ρ) : IsClosed {p | T.radius p ≤ r} := by
  rw [setOf_radius_le_eq_image_box T hr]
  refine ((isCompact_box _ _).image_of_continuousOn (T.continuousOn_coveringMap.mono ?_)).isClosed
  rintro x ⟨-, -, hx⟩
  show threeHalvesRadius x < ρ
  linarith

end
end TubeCoveringTopology
end MonopoleEquations
