import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace ChartBallRestriction

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [IsManifold (𝓡 4) ∞ X]

theorem exists_chart_restriction_target_ball (𝒜 : FiniteAtlas X) {ι : Type} (O : ι → Set X) (hO : ∀ i, IsOpen (O i))
    (hcov : ∀ p, ∃ i, p ∈ O i) (p : X) :
    ∃ (a : Fin 𝒜.numCharts) (c : OpenPartialHomeomorph X RealFourSpace),
      c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X ∧ p ∈ c.source ∧ c.source ⊆ (𝒜.chart a).source ∧
      (c : X → RealFourSpace) = 𝒜.chart a ∧ (c.symm : RealFourSpace → X) = (𝒜.chart a).symm ∧
      (∃ i, closure c.source ⊆ O i) ∧ closure c.source ⊆ (𝒜.chart a).source ∧
      ∃ x ρ, 0 < ρ ∧ c.target = Metric.ball x ρ := by
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  obtain ⟨i, hi⟩ := hcov p
  set e := 𝒜.chart a with he
  have hS : IsOpen (e.target ∩ e.symm ⁻¹' O i) := e.isOpen_inter_preimage_symm (hO i)
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' O i :=
    ⟨e.map_source ha, by simpa [mem_preimage, e.left_inv ha] using hi⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hmem)
  have hsub : Metric.ball (e p) ρ ⊆ e.target := fun x hx =>
    (hball (Metric.ball_subset_closedBall hx)).1
  set s : Set X := e.source ∩ e ⁻¹' Metric.ball (e p) ρ with hs
  have hsopen : IsOpen s := e.isOpen_inter_preimage Metric.isOpen_ball
  have hsrc : (e.restr s).source = s := by
    rw [e.restr_source' s hsopen, hs, ← inter_assoc, inter_self]
  have htgt : (e.restr s).target = Metric.ball (e p) ρ := by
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
  set K : Set X := e.symm '' Metric.closedBall (e p) ρ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun x hx => (hball hx).1)
  have hsK : s ⊆ K := fun q hq => ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
  have hcl : closure s ⊆ K := closure_minimal hsK hKc.isClosed
  refine ⟨a, e.restr s, ?_, ?_, ?_, rfl, rfl, ⟨i, ?_⟩, ?_, e p, ρ, hρ, htgt⟩
  · exact restr_mem_maximalAtlas _ (𝒜.chart_mem_maximalAtlas a) hsopen
  · rw [hsrc]; exact ⟨ha, Metric.mem_ball_self hρ⟩
  · rw [hsrc]; exact inter_subset_left
  · rw [hsrc]; rintro q hq
    obtain ⟨x, hx, rfl⟩ := hcl hq
    exact (hball hx).2
  · rw [hsrc]; rintro q hq
    obtain ⟨x, hx, rfl⟩ := hcl hq
    exact e.map_target (hball hx).1

end ChartBallRestriction

theorem existsFineRefinement : ExistsFineRefinement := by
  intro X _ _ _ _ _ 𝒜 ι O hO hcov
  choose a c hmem hp hsub hcoe hsymm hclO hcl hball using ChartBallRestriction.exists_chart_restriction_target_ball 𝒜 O hO hcov
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => (c p).source)
    fun p _ => (c p).open_source.mem_nhds (hp p)
  let f : Fin t.card → X := fun j => (t.equivFin.symm j : X)
  refine ⟨⟨t.card, fun j => c (f j), fun j => hmem _, fun p => ?_⟩, fun j => a (f j),
    fun j => ⟨hsub _, hcoe _, hsymm _⟩, fun j => ⟨hclO _, hcl _, hball _⟩⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (ht (mem_univ p))
  refine ⟨t.equivFin ⟨q, hq⟩, ?_⟩
  simpa [f] using hpq

instance instFactExistsFineRefinement : Fact ExistsFineRefinement := ⟨existsFineRefinement⟩

end MonopoleEquations
