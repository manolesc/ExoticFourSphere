import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace MultisetWeightedSums

theorem pi_map_eq_map_pi {α : Type*} [DecidableEq α] {β γ : α → Type*} (m : Multiset α)
    (t : ∀ a, Multiset (β a)) (h : ∀ a, β a → γ a) :
    m.pi (fun a => (t a).map (h a)) = (m.pi t).map (fun f a ha => h a (f a ha)) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.pi_zero, Multiset.map_singleton, Multiset.singleton_inj]
    funext a ha
    exact absurd ha (Multiset.notMem_zero a)
  | cons a m ih =>
    rw [Multiset.pi_cons, Multiset.pi_cons, ih, Multiset.map_bind, Multiset.bind_map]
    congr 1
    funext b
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    funext f
    exact Multiset.Pi.cons_map b f h

variable {J : Type} [Fintype J] [DecidableEq J] {V W : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

def weightedSums (S : J → Multiset V) (c : J → ℝ) : Multiset V :=
  ((Finset.univ : Finset J).val.pi S).map (fun f => ∑ j, c j • f j (Finset.mem_univ j))

theorem mem_weightedSums_iff (S : J → Multiset V) (c : J → ℝ) (u : V) :
    u ∈ weightedSums S c ↔ ∃ v : J → V, (∀ j, v j ∈ S j) ∧ u = ∑ j, c j • v j := by
  unfold weightedSums
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Multiset.mem_pi] at hf
    exact ⟨fun j => f j (Finset.mem_univ j), fun j => hf j _, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun j _ => v j, ?_, rfl⟩
    rw [Multiset.mem_pi]
    exact fun j _ => hv j

theorem weightedSums_map {F : Type*} [FunLike F V W] [LinearMapClass F ℝ V W] (A : F)
    (S : J → Multiset V) (c : J → ℝ) :
    weightedSums (fun j => (S j).map A) c = (weightedSums S c).map A := by
  unfold weightedSums
  rw [pi_map_eq_map_pi (β := fun _ => V) (γ := fun _ => W) _ S (fun _ => A), Multiset.map_map,
    Multiset.map_map]
  congr 1
  funext f
  simp [map_sum, map_smul]

theorem univ_val_pi_eq_map_pi {m : J → ℕ} :
    (Finset.univ : Finset (∀ j, Fin (m j))).val =
      ((Finset.univ : Finset J).val.pi (fun j => (Finset.univ : Finset (Fin (m j))).val)).map
        (fun f j => f j (Finset.mem_univ j)) := by
  rw [← Fintype.piFinset_univ]
  rfl

theorem weightedSums_univ_map {m : J → ℕ} (b : ∀ j, Fin (m j) → V) (c : J → ℝ) :
    weightedSums (fun j => (Finset.univ : Finset (Fin (m j))).val.map (b j)) c =
      (Finset.univ : Finset (∀ j, Fin (m j))).val.map (fun τ => ∑ j, c j • b j (τ j)) := by
  unfold weightedSums
  rw [pi_map_eq_map_pi (β := fun j => Fin (m j)) (γ := fun _ => V) _ _ b, Multiset.map_map, univ_val_pi_eq_map_pi,
    Multiset.map_map]
  rfl

theorem univ_val_map_comp_equiv_symm {A B X : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : A → X) :
    (Finset.univ : Finset B).val.map (fun a => F (e.symm a)) = (Finset.univ : Finset A).val.map F := by
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  congr 1
  funext a
  simp

end MultisetWeightedSums

open MultisetWeightedSums in
theorem existsWeightedPullbackMultisection_holds : ExistsWeightedPullbackMultisection := by
  intro r Y _ K J _ E _ _ R M g w hsec hsm hw
  classical
  have hn : Fintype.card (∀ j, Fin (M j).numBranches) = ∏ j, (M j).numBranches := by simp
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨⟨∏ j, (M j).numBranches, Finset.prod_pos fun j _ => (M j).numBranches_pos,
    fun i y => weightedSums (fun j => (M j).values (g j i y)) (fun j => w j y), ?_, ?_⟩, ?_⟩
  · intro i i' y hy
    have h1 : ∀ j, (M j).values (g j i y) = ((M j).values (g j i' y)).map (K.transition i i' y) := by
      intro j
      rw [hsec j i i' y hy]
      exact (M j).values_map_eq_map_values _ (K.transition_mem_unitary i i' y hy) _
    simp only [h1]
    exact weightedSums_map (K.transition i i' y) _ _
  · intro i x₀ hx₀
    choose U b hU hmem hsmb heq using fun j => (M j).exists_smooth_local_branches (g j i ((K.chart i).symm x₀))
    refine ⟨(K.chart i).target ∩ ⋂ j, ((K.chart i).target ∩ (g j i ∘ (K.chart i).symm) ⁻¹' U j),
      fun a x => ∑ j, w j ((K.chart i).symm x) • b j (e.symm a j) (g j i ((K.chart i).symm x)),
      ?_, ?_, inter_subset_left, ?_, ?_⟩
    · exact (K.chart i).open_target.inter (isOpen_iInter_of_finite fun j =>
        ((hsm j i).continuousOn.isOpen_inter_preimage (K.chart i).open_target (hU j)))
    · exact ⟨hx₀, mem_iInter.2 fun j => ⟨hx₀, hmem j⟩⟩
    · intro a
      refine ContDiffOn.sum fun j _ => ?_
      have hsub : (K.chart i).target ∩ ⋂ j, ((K.chart i).target ∩ (g j i ∘ (K.chart i).symm) ⁻¹' U j) ⊆
          (K.chart i).target ∩ (g j i ∘ (K.chart i).symm) ⁻¹' U j :=
        fun x hx => mem_iInter.1 hx.2 j
      refine ((hw j i).mono (hsub.trans inter_subset_left)).smul ?_
      exact (hsmb j _).comp ((hsm j i).mono (hsub.trans inter_subset_left))
        (fun x hx => (hsub hx).2)
    · intro x hx
      have hxj : ∀ j, g j i ((K.chart i).symm x) ∈ U j := fun j => (mem_iInter.1 hx.2 j).2
      simp only [fun j => heq j _ (hxj j)]
      rw [weightedSums_univ_map]
      exact (univ_val_map_comp_equiv_symm e _).symm
  · intro i y u
    exact mem_weightedSums_iff _ _ u

instance instFactExistsWeightedPullbackMultisection : Fact ExistsWeightedPullbackMultisection := ⟨existsWeightedPullbackMultisection_holds⟩

end MonopoleEquations
