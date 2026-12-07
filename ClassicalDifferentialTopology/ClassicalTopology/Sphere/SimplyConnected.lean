import Mathlib
import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.SimplyConnectedUnion

open Metric Module Submodule Set

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.UnitSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stereographicHomeomorph (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  ((stereographic (norm_eq_of_mem_sphere v)).homeomorphOfImageSubsetSource
      (s := {v}ᶜ) (t := univ)
      (by rw [stereographic_source])
      (by
        rw [← stereographic_target (norm_eq_of_mem_sphere v),
          ← OpenPartialHomeomorph.image_source_eq_target, stereographic_source])).trans
    (Homeomorph.Set.univ _)

@[simp]
theorem stereographicHomeomorph_apply (v : sphere (0 : E) 1) (x : ({v}ᶜ : Set (sphere (0 : E) 1))) :
    stereographicHomeomorph v x = stereographic (norm_eq_of_mem_sphere v) x := rfl

instance instContractibleSpaceComplSingletonUnitSphere (v : sphere (0 : E) 1) :
    ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (stereographicHomeomorph v).contractibleSpace

omit [InnerProductSpace ℝ E] in
theorem isOpen_compl_singleton_sphere (v : sphere (0 : E) 1) : IsOpen ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  isOpen_compl_singleton

theorem ne_neg (v : sphere (0 : E) 1) : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v

theorem compl_singleton_union_compl_singleton_neg (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ∪ {-v}ᶜ = univ := by
  rw [← compl_inter, compl_univ_iff, Set.singleton_inter_eq_empty]
  simpa using ne_neg v

theorem compl_singleton_inter_compl_singleton_neg_eq_image (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ =
      (stereographic (norm_eq_of_mem_sphere v)).symm '' {0}ᶜ := by
  set e := stereographic (norm_eq_of_mem_sphere v) with he
  have hsrc : e.source = {v}ᶜ := by simp [he, stereographic_source]
  have htgt : e.target = univ := stereographic_target _
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_image]
  constructor
  · rintro ⟨hxv, hxnv⟩
    have hxs : x ∈ e.source := by rw [hsrc]; exact hxv
    refine ⟨e x, ?_, e.left_inv hxs⟩
    intro h0
    apply hxnv
    have hnv : -v ∈ e.source := by rw [hsrc]; exact (ne_neg v).symm
    exact e.injOn hxs hnv (by rw [h0, he, stereographic_apply_neg])
  · rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := by rw [htgt]; exact mem_univ _
    refine ⟨?_, ?_⟩
    · have := e.map_target hwt
      rw [hsrc] at this
      exact this
    · intro h
      apply hw
      have := e.right_inv hwt
      rw [h, he, stereographic_apply_neg] at this
      exact this.symm

theorem finrank_orthogonal_span_mem_sphere (n : ℕ) [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1) :
    finrank ℝ (ℝ ∙ (v : E))ᗮ = n :=
  finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)

theorem isPathConnected_compl_singleton_inter_compl_singleton_neg (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (hn : 2 ≤ n) (v : sphere (0 : E) 1) :
    IsPathConnected (({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rw [compl_singleton_inter_compl_singleton_neg_eq_image]
  have hrank : 1 < Module.rank ℝ (ℝ ∙ (v : E))ᗮ := by
    rw [← finrank_eq_rank, finrank_orthogonal_span_mem_sphere n v]
    exact_mod_cast hn
  exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).image'
    ((stereographic (norm_eq_of_mem_sphere v)).continuousOn_symm.mono
      (by rw [stereographic_target]; exact subset_univ _))

theorem simplyConnectedSpace_sphere (n : ℕ) [Fact (finrank ℝ E = n + 1)] (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨v⟩ := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := E) zero_le_one
  exact ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion.simplyConnectedSpace_of_isOpen_union (isOpen_compl_singleton_sphere v)
    (isOpen_compl_singleton_sphere (-v)) (compl_singleton_union_compl_singleton_neg v)
    (isPathConnected_compl_singleton_inter_compl_singleton_neg n hn v)

theorem simplyConnectedSpace_sphere_coordinateSpace (n : ℕ) (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  simplyConnectedSpace_sphere n hn

end ClassicalDifferentialTopology.ClassicalTopology.UnitSphere
