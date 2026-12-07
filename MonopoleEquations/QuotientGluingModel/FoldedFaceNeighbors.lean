import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldCutoffExcision

theorem map_nhds_eq_of_isLocalDiffeomorphAt {E H F G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {n : WithTop ℕ∞} {f : M → N} {x : M} (h : IsLocalDiffeomorphAt I J n f x) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, heq⟩ := h
  have h1 : f =ᶠ[𝓝 x] Φ := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) heq
  rw [Filter.map_congr h1, h1.eq_of_nhds]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx

theorem isOpen_image_of_map_nhds_eq {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}
    {W : Set α} (hW : IsOpen W) (h : ∀ x ∈ W, Filter.map f (𝓝 x) = 𝓝 (f x)) :
    IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← h x hx, Filter.mem_map]
  exact Filter.mem_of_superset (hW.mem_nhds hx) (subset_preimage_image f W)

theorem isOpenEmbedding_restrict_of_map_nhds_eq {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → β} {S : Set α} (hS : IsOpen S)
    (h : ∀ x ∈ S, Filter.map g (𝓝 x) = 𝓝 (g x)) (hi : InjOn g S) :
    Topology.IsOpenEmbedding (fun p : S => g p.1) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · rw [continuous_iff_continuousAt]; intro p
    exact ContinuousAt.comp (f := Subtype.val) (show ContinuousAt g p.1 from (h p.1 p.2).le)
      continuousAt_subtype_val
  · intro p q hpq; exact Subtype.ext (hi p.2 q.2 hpq)
  · intro W hW
    have : (fun p : S => g p.1) '' W = g '' (Subtype.val '' W) := by rw [image_image]
    rw [this]
    exact isOpen_image_of_map_nhds_eq (hS.isOpenMap_subtype_val W hW) (by
      rintro _ ⟨p, -, rfl⟩; exact h p.1 p.2)

def IsHorizontalOrVerticalInvDeckFace (D : TubeFace) : Prop := D = .horizontal ∨ D = .verticalInvDeck
def IsFoldedFace (D : TubeFace) : Prop := D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck

theorem isFoldedFace_neighbor {D : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) (j : Fin 3) : IsFoldedFace (MonopoleEquations.BubbleGluing.neighbor D j) := by
  rcases hD with rfl | rfl <;> fin_cases j <;> simp [IsFoldedFace, MonopoleEquations.BubbleGluing.neighbor]

theorem not_isFoldedFace_of_eq_or_eq {D : TubeFace} (h : IsFoldedFace D) (hD : D = .horizontal ∨ D = .horizontalNegDeck ∨ D = .verticalInvDeck ∨ D = .vertical) : False := by
  rcases hD with rfl | rfl | rfl | rfl <;> rcases h with h | h | h | h <;> cases h

theorem isFoldedFace_ne {D D' : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) (hD' : IsFoldedFace D') : D' ≠ D := by
  rintro rfl; rcases hD with rfl | rfl
  · exact not_isFoldedFace_of_eq_or_eq hD' (Or.inl rfl)
  · exact not_isFoldedFace_of_eq_or_eq hD' (Or.inr (Or.inr (Or.inl rfl)))

theorem neighbor_inj {D : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) {i j : Fin 3} (h : MonopoleEquations.BubbleGluing.neighbor D i = MonopoleEquations.BubbleGluing.neighbor D j) : i = j := by
  rcases hD with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp_all [MonopoleEquations.BubbleGluing.neighbor]

theorem neighborLogRadius_zero_pos_iff {D : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) (j : Fin 3) (e : ℝ) : 0 < neighborLogRadius D j 0 e ↔ 0 < e := by
  rcases hD with rfl | rfl <;> fin_cases j <;> simp [neighborLogRadius]

section
variable {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hNb : g.TubeNeighborProperties) (hMt : g.MiddleDomainProperties)

include hNb in
theorem normalizedTubeChart_ne_of_ne {D D' : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) (hD' : D' = .horizontal ∨ D' = .horizontalNegDeck ∨ D' = .verticalInvDeck ∨ D' = .vertical)
    (hne : D ≠ D') {p q : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hq : q ∈ g.normalizedTubeDomain D') : g.normalizedTubeChart D p ≠ g.normalizedTubeChart D' q := by
  intro h
  obtain ⟨j, hj, -⟩ := hNb.neighbor_of_normalizedTubeChart_eq D D' hne p hp q hq h
  have := isFoldedFace_neighbor hD j
  rw [← hj] at this
  exact not_isFoldedFace_of_eq_or_eq this hD'

include hS hNb in
theorem truncLogRadius_pos_of_neighborLogRadius_pos {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (her : ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) {D' : TubeFace}
    (hD : D' ≠ D) : 0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := by
  by_cases hu : g.normalizedTubeChart D p ∈ tube g.params D'
  · rw [← hS.image_normalizedTubeChart D'] at hu
    obtain ⟨p', hp', hpe⟩ := hu
    rw [← hpe, hS.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    obtain ⟨j, -, hj, -⟩ := hNb.neighbor_of_normalizedTubeChart_eq D D' hD.symm p hp p' hp' hpe.symm
    rw [hj]; exact lt_min (her j) one_pos
  · rw [hS.truncLogRadius_of_not_mem_tube D' 1 _ hu]; exact one_pos

include hS in
theorem exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero {D : TubeFace} {u : ComplexTwoSpace} (h : g.truncLogRadius D 1 u = 0) :
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 = 0 := by
  by_cases hu : u ∈ tube g.params D
  · rw [← hS.image_normalizedTubeChart D] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp] at h
    refine ⟨p, hp, rfl, ?_⟩
    rcases min_choice (g.scaledLogNorm p.1) 1 with h' | h' <;> rw [h'] at h
    · exact h
    · norm_num at h
  · rw [hS.truncLogRadius_of_not_mem_tube D 1 _ hu] at h; norm_num at h

include hMt in
theorem mem_tubeStrip_of_mem_middleDomain {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  obtain ⟨a, b, c, d, -, f⟩ := (hMt.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨a, b, c, d, hl, f⟩

include hMt in
theorem mem_middleDomain_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain := by
  obtain ⟨a, b, c, d, e, f⟩ := hp
  exact (hMt.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).2 ⟨a, b, c, d, by linarith, f⟩

end

theorem pairGluingCutoff_middle_eq (g : GluingData) (b : Bool) (u : ComplexTwoSpace) : g.pairGluingCutoff ((.middle, b), u) =
    min (min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)) (min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u)) := if_pos rfl
theorem foldCutoff_middle_eq (g : GluingData) (b : Bool) (u : ComplexTwoSpace) : g.foldCutoff ((.middle, b), u) =
    min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) := if_pos rfl

theorem foldCutoff_middle_le_truncLogRadius (g : GluingData) {D : TubeFace} (hD : IsFoldedFace D) (b : Bool) (u : ComplexTwoSpace) : g.foldCutoff ((.middle, b), u) ≤ g.truncLogRadius D 1 u := by
  rw [foldCutoff_middle_eq]
  rcases hD with rfl | rfl | rfl | rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end MonopoleEquations.FoldCutoffExcision
