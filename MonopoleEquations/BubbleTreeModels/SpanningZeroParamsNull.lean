import MonopoleEquations.BubbleTreeModels.EndZerosCompactnessEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndZerosCompactness

theorem exists_branch_eq_of_mem {r : ℕ} {E : Type} {m : ℕ} {σ : E → Multiset (StandardInnerSpace r)} {U : Set E} {b : Fin m → E → StandardInnerSpace r}
    (heq : ∀ e ∈ U, σ e = (Finset.univ.val.map fun k => b k e)) {e : E} (he : e ∈ U) {v : StandardInnerSpace r}
    (hv : v ∈ σ e) : ∃ k, b k e = v := by
  rw [heq e he] at hv
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hv
  exact ⟨k, hk⟩

theorem apply_mem_of_eq_map_univ {r : ℕ} {E : Type} {m : ℕ} {σ : E → Multiset (StandardInnerSpace r)} {U : Set E} {b : Fin m → E → StandardInnerSpace r}
    (heq : ∀ e ∈ U, σ e = (Finset.univ.val.map fun k => b k e)) {e : E} (he : e ∈ U) (k : Fin m) :
    b k e ∈ σ e := by
  rw [heq e he]
  exact Multiset.mem_map.2 ⟨k, Finset.mem_univ_val k, rfl⟩

theorem volume_spanningZeroParams_eq_zero [Fact VolumeVanishingParametersEqZero] {r : ℕ} {J : Type} [Fintype J] (E : J → Type)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)] (R : ∀ j, OrthogonalRep r (E j))
    (M : ∀ j, EquivariantMultisection (R j)) (d : ℕ) (A : Set (StandardInnerSpace d)) (cs : StandardInnerSpace d → StandardInnerSpace r) (c : StandardInnerSpace d → ∀ j, E j)
    (hd : d < r) (hcs : ∀ x ∈ A, ∃ L, ∃ U ∈ 𝓝[A] x, LipschitzOnWith L cs U)
    (hc : ∀ j, ∀ x ∈ A, ∃ L, ∃ U ∈ 𝓝[A] x, LipschitzOnWith L (fun z => c z j) U) :
    volume {w : EuclideanSpace ℝ J | ∃ x ∈ A, ∃ v : J → StandardInnerSpace r, (∀ j, v j ∈ (M j).values (c x j)) ∧
      Submodule.span ℝ (range v) = ⊤ ∧ cs x + ∑ j, w j • v j = 0} = 0 := by
  classical
  choose U b hUo hmem hsm heq using fun (x : StandardInnerSpace d) (j : J) => (M j).exists_smooth_local_branches (c x j)
  let f : StandardInnerSpace d → Set (StandardInnerSpace d) := fun x => {z | z ∈ A ∧ ∀ j, c z j ∈ U x j}
  have hf : ∀ x ∈ A, f x ∈ 𝓝[A] x := fun x hx => by
    have : f x = A ∩ ⋂ j, (fun z => c z j) ⁻¹' U x j := by ext z; simp [f]
    rw [this]
    exact inter_mem self_mem_nhdsWithin (iInter_mem.2 fun j =>
      (continuousWithinAt_of_dist_le_mul hx (hc j x hx)) ((hUo x j).mem_nhds (hmem x j)))
  obtain ⟨T, hTA, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hf
  let Nb : StandardInnerSpace d → (∀ j, Fin (M j).numBranches) → Set (EuclideanSpace ℝ J) := fun x κ =>
    {w | ∃ z ∈ f x, Submodule.span ℝ (range fun j => b x j (κ j) (c z j)) = ⊤ ∧
      cs z + ∑ j, w j • b x j (κ j) (c z j) = 0}
  have hNb : ∀ x, ∀ κ, volume (Nb x κ) = 0 := fun x κ => by
    refine (Fact.out : VolumeVanishingParametersEqZero) d r J (f x) cs (fun j z => b x j (κ j) (c z j)) hd ?_
    intro z hz
    have hfA : f x ⊆ A := fun y hy => hy.1
    obtain ⟨K, V, hV, hL⟩ := exists_uniform_dist_le_mul_of_finite (𝓝[f x] z)
      (fun o : Option J => o.elim cs (fun j z' => b x j (κ j) (c z' j))) (fun o => by
        cases o with
        | none =>
          obtain ⟨L, V, hV, hL⟩ := hcs z hz.1
          exact ⟨L, V, nhdsWithin_mono _ hfA hV, hL⟩
        | some j =>
          obtain ⟨L, V, hV, hL⟩ := exists_dist_comp_le_mul_of_contDiffOn hz.1 (hc j z hz.1) (hUo x j) (hz.2 j) (hsm x j (κ j))
          exact ⟨L, V, nhdsWithin_mono _ hfA hV, hL⟩)
    exact ⟨K, V, hV, hL none, fun j => hL (some j)⟩
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun x _ =>
    measure_iUnion_null fun κ => hNb x κ)
  rintro w ⟨z, hz, v, hv, hspan, hsum⟩
  obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 (hcov hz)
  have hk : ∀ j, ∃ k, b x j k (c z j) = v j := fun j => exists_branch_eq_of_mem (heq x j) (hzx.2 j) (hv j)
  choose κ hκ using hk
  have hv' : v = fun j => b x j (κ j) (c z j) := funext fun j => (hκ j).symm
  subst hv'
  exact mem_iUnion₂.2 ⟨x, hxT, mem_iUnion.2 ⟨κ, z, hzx, hspan, hsum⟩⟩

theorem volume_spanningZeroParams_eq_zero_of_countable [Fact VolumeVanishingParametersEqZero] {r : ℕ} {J : Type} [Fintype J] (E : J → Type)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)] (R : ∀ j, OrthogonalRep r (E j))
    (M : ∀ j, EquivariantMultisection (R j)) (N : Type) [Countable N] (d : N → ℕ) (A : ∀ n, Set (StandardInnerSpace (d n)))
    (cs : ∀ n, StandardInnerSpace (d n) → StandardInnerSpace r) (c : ∀ n, StandardInnerSpace (d n) → ∀ j, E j) (hd : ∀ n, d n < r)
    (hcs : ∀ n, ∀ x ∈ A n, ∃ L, ∃ U ∈ 𝓝[A n] x, LipschitzOnWith L (cs n) U)
    (hc : ∀ n j, ∀ x ∈ A n, ∃ L, ∃ U ∈ 𝓝[A n] x, LipschitzOnWith L (fun z => c n z j) U) :
    volume {w : EuclideanSpace ℝ J | ∃ n, ∃ x ∈ A n, ∃ v : J → StandardInnerSpace r, (∀ j, v j ∈ (M j).values (c n x j)) ∧
      Submodule.span ℝ (range v) = ⊤ ∧ cs n x + ∑ j, w j • v j = 0} = 0 := by
  have : {w : EuclideanSpace ℝ J | ∃ n, ∃ x ∈ A n, ∃ v : J → StandardInnerSpace r, (∀ j, v j ∈ (M j).values (c n x j)) ∧
      Submodule.span ℝ (range v) = ⊤ ∧ cs n x + ∑ j, w j • v j = 0} = ⋃ n,
      {w : EuclideanSpace ℝ J | ∃ x ∈ A n, ∃ v : J → StandardInnerSpace r, (∀ j, v j ∈ (M j).values (c n x j)) ∧
      Submodule.span ℝ (range v) = ⊤ ∧ cs n x + ∑ j, w j • v j = 0} := by ext w; simp
  rw [this]
  exact measure_iUnion_null fun n =>
    volume_spanningZeroParams_eq_zero E R M (d n) (A n) (cs n) (c n) (hd n) (hcs n) (hc n)

end EndZerosCompactness
end MonopoleEquations
