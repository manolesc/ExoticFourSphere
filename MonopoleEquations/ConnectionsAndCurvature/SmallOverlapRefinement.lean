import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Manifold Topology Uniformity
open Set
noncomputable section
namespace MonopoleEquations
namespace SmallOverlapCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]

theorem exists_open_cover_small_overlaps (𝒜 : FiniteAtlas X) (N : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → Set RealFourSpace)
    (hN : ∀ a b, ∀ x ∈ 𝒜.overlap a b, N a b x ∈ 𝓝 x) :
    ∃ (a : X → Fin 𝒜.numCharts) (S : X → Set X), (∀ q, IsOpen (S q)) ∧ (∀ q, q ∈ S q) ∧
      (∀ q, S q ⊆ (𝒜.chart (a q)).source) ∧
      ∀ q q' z, z ∈ S q → z ∈ S q' → ∃ p, p ∈ (𝒜.chart (a q)).source ∧ p ∈ (𝒜.chart (a q')).source ∧
        ∀ w ∈ S q ∩ S q', 𝒜.chart (a q) w ∈ N (a q) (a q') (𝒜.chart (a q) p) := by
  classical
  obtain ⟨V, hVU, hVo, hVcl⟩ := exists_iUnion_eq_closure_subset
    (u := fun a : Fin 𝒜.numCharts => (𝒜.chart a).source) (fun a => (𝒜.chart a).open_source)
    (fun _ => Set.toFinite _) (by
      ext p; simp only [mem_iUnion, mem_univ, iff_true]; exact 𝒜.exists_mem_chart_source p)
  set C : Fin 𝒜.numCharts → Set X := fun a => closure (V a) with hC
  let O : X → Set X := fun p =>
    (⋂ a, ⋂ b, if p ∈ (𝒜.chart a).source ∧ p ∈ (𝒜.chart b).source then
        (𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' interior (N a b (𝒜.chart a p)) else univ) ∩
      ⋂ a, if p ∈ C a then univ else (C a)ᶜ
  have hOo : ∀ p, IsOpen (O p) := by
    intro p
    refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
      (isOpen_iInter_of_finite fun a => ?_)
    · split_ifs
      · exact (𝒜.chart a).isOpen_inter_preimage isOpen_interior
      · exact isOpen_univ
    · split_ifs
      · exact isOpen_univ
      · exact isClosed_closure.isOpen_compl
  have hpO : ∀ p, p ∈ O p := by
    intro p
    refine ⟨mem_iInter.2 fun a => mem_iInter.2 fun b => ?_, mem_iInter.2 fun a => ?_⟩
    · split_ifs with h
      · refine ⟨h.1, ?_⟩
        rw [mem_preimage, mem_interior_iff_mem_nhds]
        apply hN
        exact ⟨(𝒜.chart a).map_source h.1, by simpa [mem_preimage, (𝒜.chart a).left_inv h.1] using h.2⟩
      · exact mem_univ _
    · split_ifs with h
      · exact mem_univ _
      · exact h
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  obtain ⟨V', hV', hleb⟩ := lebesgue_number_lemma (isCompact_univ (X := X)) hOo
    (fun p _ => mem_iUnion.2 ⟨p, hpO p⟩)
  obtain ⟨W, hW, hWo, hWs, hWV⟩ := comp_open_symm_mem_uniformity_sets hV'
  have hcov : ∀ q, ∃ a, q ∈ V a := fun q => by
    have : q ∈ ⋃ a, V a := hVU ▸ mem_univ q
    simpa using this
  choose a ha using hcov
  refine ⟨a, fun q => (𝒜.chart (a q)).source ∩ UniformSpace.ball q W,
    fun q => (𝒜.chart (a q)).open_source.inter (UniformSpace.isOpen_ball q hWo),
    fun q => ⟨hVcl _ (subset_closure (ha q)), refl_mem_uniformity hW⟩,
    fun q => inter_subset_left, ?_⟩
  intro q q' z hz hz'
  obtain ⟨p, hp⟩ := hleb z (mem_univ z)
  have hsub : ∀ r, z ∈ (𝒜.chart (a r)).source ∩ UniformSpace.ball r W →
      (𝒜.chart (a r)).source ∩ UniformSpace.ball r W ⊆ O p := by
    intro r hr w hw
    apply hp
    have h1 : (r, w) ∈ W := hw.2
    have h2 : (r, z) ∈ W := hr.2
    have h3 : (z, r) ∈ W := SetRel.symm W h2
    exact hWV ⟨r, h3, h1⟩
  have hcore : ∀ r, z ∈ (𝒜.chart (a r)).source ∩ UniformSpace.ball r W → p ∈ (𝒜.chart (a r)).source := by
    intro r hr
    have hrO : r ∈ O p := hsub r hr ⟨hVcl _ (subset_closure (ha r)), refl_mem_uniformity hW⟩
    have h2 := mem_iInter.1 hrO.2 (a r)
    by_cases hpc : p ∈ C (a r)
    · exact hVcl _ hpc
    · rw [if_neg hpc] at h2
      exact absurd (subset_closure (ha r)) h2
  have hp1 := hcore q hz
  have hp2 := hcore q' hz'
  refine ⟨p, hp1, hp2, fun w hw => ?_⟩
  have hwO : w ∈ O p := hsub q hz hw.1
  have h := mem_iInter.1 (mem_iInter.1 hwO.1 (a q)) (a q')
  rw [if_pos ⟨hp1, hp2⟩] at h
  exact interior_subset h.2

end SmallOverlapCover

theorem existsRefinementSmallOverlaps : ExistsRefinementSmallOverlaps := by
  intro X _ _ _ _ _ 𝒜 N hN
  obtain ⟨a, S, hSo, hSq, hSsrc, hkey⟩ := SmallOverlapCover.exists_open_cover_small_overlaps 𝒜 N hN
  let c : X → OpenPartialHomeomorph X RealFourSpace := fun q => (𝒜.chart (a q)).restr (S q)
  have hcsrc : ∀ q, (c q).source = (𝒜.chart (a q)).source ∩ S q := fun q =>
    (𝒜.chart (a q)).restr_source' _ (hSo q)
  have hcS : ∀ q, (c q).source = S q := fun q => by
    rw [hcsrc]; exact inter_eq_right.2 (hSsrc q)
  have hcmem : ∀ q, c q ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X := fun q =>
    restr_mem_maximalAtlas _ (𝒜.chart_mem_maximalAtlas (a q)) (hSo q)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun q => (c q).source)
    fun q _ => (c q).open_source.mem_nhds (by rw [hcS]; exact hSq q)
  let f : Fin t.card → X := fun j => (t.equivFin.symm j : X)
  let 𝒜' : FiniteAtlas X := ⟨t.card, fun j => c (f j), fun j => hcmem _, fun p => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    refine ⟨t.equivFin ⟨q, hq⟩, ?_⟩
    simpa [f] using hpq⟩
  refine ⟨𝒜', fun j => a (f j), fun j => ⟨?_, rfl, rfl⟩, fun j l => ?_⟩
  · show (c (f j)).source ⊆ _
    rw [hcsrc]; exact inter_subset_left
  · show (c (f j)).target ∩ (c (f j)).symm ⁻¹' (c (f l)).source = ∅ ∨
      ∃ x ∈ 𝒜.overlap (a (f j)) (a (f l)),
        (c (f j)).target ∩ (c (f j)).symm ⁻¹' (c (f l)).source ⊆ N (a (f j)) (a (f l)) x
    rcases eq_empty_or_nonempty ((c (f j)).target ∩ (c (f j)).symm ⁻¹' (c (f l)).source) with
      h | ⟨y, hy1, hy2⟩
    · exact Or.inl h
    right
    have hz1 : (c (f j)).symm y ∈ S (f j) := by rw [← hcS]; exact (c (f j)).map_target hy1
    have hz2 : (c (f j)).symm y ∈ S (f l) := by rw [← hcS]; exact hy2
    obtain ⟨p, hp1, hp2, hN'⟩ := hkey (f j) (f l) _ hz1 hz2
    refine ⟨𝒜.chart (a (f j)) p, ⟨(𝒜.chart (a (f j))).map_source hp1, ?_⟩, ?_⟩
    · simpa [mem_preimage, (𝒜.chart (a (f j))).left_inv hp1] using hp2
    · rintro y' ⟨hy1', hy2'⟩
      have hw1 : (c (f j)).symm y' ∈ S (f j) := by rw [← hcS]; exact (c (f j)).map_target hy1'
      have hw2 : (c (f j)).symm y' ∈ S (f l) := by rw [← hcS]; exact hy2'
      have := hN' _ ⟨hw1, hw2⟩
      have hr : (c (f j)) ((c (f j)).symm y') = y' := (c (f j)).right_inv hy1'
      exact hr ▸ this

instance instFactExistsFineOverlapRefinement : Fact ExistsRefinementSmallOverlaps := ⟨existsRefinementSmallOverlaps⟩

end MonopoleEquations
