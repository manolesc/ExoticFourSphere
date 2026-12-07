import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FiniteCoverAgreement

theorem exists_perm_of_map_eq {α : Type*} {m : ℕ} (f g : Fin m → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ π : Equiv.Perm (Fin m), ∀ j, f j = g (π j) := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)),
    fun j => (Equiv.ofFiberEquiv_map _ j).symm⟩

theorem eq_of_mem_closure_of_eqOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} {S : Set X} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ y ∈ S, f y = g y) (hx : x ∈ closure S) : f x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (h y hy).symm))

theorem exists_isOpen_nonempty_subset_of_subset_biUnion {X ι : Type*} [TopologicalSpace X] (U : Set X) (A : ι → Set X)
    (hA : ∀ i, ∀ y ∈ U, y ∈ closure (A i) → y ∈ A i) (s : Finset ι) :
    ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ U → V ⊆ ⋃ i ∈ s, A i →
      ∃ i ∈ s, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ A i ∧ W ⊆ V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V _ hne _ hcov
    obtain ⟨y, hy⟩ := hne
    simpa using hcov hy
  | insert a s _ ih =>
    intro V hVo hne hVU hcov
    by_cases hV : (V \ closure (A a)).Nonempty
    · obtain ⟨i, hi, W, hWo, hWne, hWsub, hWV⟩ := ih (V \ closure (A a))
        (hVo.sdiff isClosed_closure) hV (sdiff_subset.trans hVU) (by
          intro y hy
          have h1 := hcov hy.1
          simp only [Finset.mem_insert, mem_iUnion, exists_prop] at h1
          rcases h1 with ⟨k, hk | hk, hyk⟩
          · subst hk; exact absurd (subset_closure hyk) hy.2
          · exact mem_biUnion hk hyk)
      exact ⟨i, Finset.mem_insert_of_mem hi, W, hWo, hWne, hWsub, hWV.trans sdiff_subset⟩
    · refine ⟨a, Finset.mem_insert_self _ _, V, hVo, hne, fun y hy => ?_, subset_rfl⟩
      refine hA a y (hVU hy) ?_
      by_contra hc
      exact hV ⟨y, hy, hc⟩

end FiniteCoverAgreement

open FiniteCoverAgreement in
theorem branchJetsMatchUpToPermutation_holds : BranchJetsMatchUpToPermutation := by
  intro E F _ _ _ _ _ m U b b' hU hb hb' hmap x hx
  classical
  let C : Equiv.Perm (Fin m) → Set E := fun π => {y | y ∈ U ∧ ∀ j, b j y = b' (π j) y}
  have hc : ∀ j, ∀ y ∈ U, ContinuousAt (b j) y := fun j y hy =>
    (hb j).continuousOn.continuousAt (hU.mem_nhds hy)
  have hc' : ∀ j, ∀ y ∈ U, ContinuousAt (b' j) y := fun j y hy =>
    (hb' j).continuousOn.continuousAt (hU.mem_nhds hy)
  have hd : ∀ j, ∀ y ∈ U, ContinuousAt (fderiv ℝ (b j)) y := fun j y hy =>
    ((hb j).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
  have hd' : ∀ j, ∀ y ∈ U, ContinuousAt (fderiv ℝ (b' j)) y := fun j y hy =>
    ((hb' j).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hy)
  have hclosed : ∀ π, ∀ y ∈ U, y ∈ closure (C π) → y ∈ C π := by
    intro π y hy hcl
    exact ⟨hy, fun j => eq_of_mem_closure_of_eqOn (hc j y hy) (hc' (π j) y hy)
      (fun z hz => hz.2 j) hcl⟩
  have hcover : ∀ y ∈ U, y ∈ ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), C π := by
    intro y hy
    obtain ⟨π, hπ⟩ := exists_perm_of_map_eq (fun j => b j y) (fun j => b' j y) (hmap y hy)
    exact mem_biUnion (Finset.mem_univ π) ⟨hy, hπ⟩
  have hdense : x ∈ closure (⋃ π, interior (C π)) := by
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨π, -, W, hWo, ⟨w, hw⟩, hWsub, hWV⟩ := exists_isOpen_nonempty_subset_of_subset_biUnion U C hclosed Finset.univ (o ∩ U)
      (ho.inter hU) ⟨x, hxo, hx⟩ inter_subset_right (fun y hy => hcover y hy.2)
    exact ⟨w, (hWV hw).1, mem_iUnion.2 ⟨π, interior_maximal hWsub hWo hw⟩⟩
  rw [closure_iUnion_of_finite] at hdense
  obtain ⟨π, hπ⟩ := mem_iUnion.1 hdense
  refine ⟨π, fun j => ⟨(hclosed π x hx (closure_mono interior_subset hπ)).2 j, ?_⟩⟩
  refine eq_of_mem_closure_of_eqOn (hd j x hx) (hd' (π j) x hx) (fun z hz => ?_) hπ
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [mem_interior_iff_mem_nhds.1 hz] with y hy
  exact hy.2 j

instance instFactBranchJetsMatchUpToPermutation : Fact BranchJetsMatchUpToPermutation := ⟨branchJetsMatchUpToPermutation_holds⟩

end MonopoleEquations
