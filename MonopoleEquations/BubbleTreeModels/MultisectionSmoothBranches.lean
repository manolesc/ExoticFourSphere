import MonopoleEquations.BubbleTreeModels.MultisectionOfVector
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultisectionSpan

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isCompact_unitary : IsCompact (unitary (StandardInnerSpaceEnd r) : Set (StandardInnerSpaceEnd r)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun g hg => ?_⟩
  rw [mem_closedBall_zero_iff]
  exact ContinuousLinearMap.opNorm_le_bound g zero_le_one fun x => by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hg, one_mul]

lemma isClosed_orbitTube (R : OrthogonalRep r E) {K : Set E} (hK : IsCompact K) : IsClosed (orbitTube R K) := by
  have : orbitTube R K = (fun p : StandardInnerSpaceEnd r × E => R.toFun p.1 p.2) '' ((unitary (StandardInnerSpaceEnd r) : Set (StandardInnerSpaceEnd r)) ×ˢ K) := by
    ext e; constructor
    · rintro ⟨g, hg, x, hx, rfl⟩; exact ⟨(g, x), ⟨hg, hx⟩, rfl⟩
    · rintro ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩; exact ⟨g, hg, x, hx, rfl⟩
  rw [this]
  exact ((isCompact_unitary.prod hK).image
    ((R.contDiff.continuous.comp continuous_fst).clm_apply continuous_snd)).isClosed

variable {R : OrthogonalRep r E} {e₀ : E} {Γ : Finset (StandardInnerSpaceEnd r)} {S : Set E}

lemma contDiffOn_smoothBumpBelowSq_smul {U : Set E} {k : E → StandardInnerSpaceEnd r} (hk : ContDiffOn ℝ ∞ k U) (c : ℝ) (v : StandardInnerSpace r) :
    ContDiffOn ℝ ∞ (fun e => smoothBumpBelowSq c (‖R.toFun (star (k e)) e - e₀‖ ^ 2) • k e v) U := by
  have hstar : ContDiffOn ℝ ∞ (fun e => star (k e)) U :=
    (starL' ℝ : StandardInnerSpaceEnd r ≃L[ℝ] StandardInnerSpaceEnd r).contDiff.comp_contDiffOn hk
  have happ : ContDiffOn ℝ ∞ (fun e => R.toFun (star (k e)) e) U :=
    (R.contDiff.comp_contDiffOn hstar).clm_apply contDiffOn_id
  have hn : ContDiffOn ℝ ∞ (fun e => ‖R.toFun (star (k e)) e - e₀‖ ^ 2) U :=
    (contDiff_norm_sq ℝ).comp_contDiffOn (happ.sub contDiffOn_const)
  exact ((contDiff_smoothBumpBelowSq c).comp_contDiffOn hn).smul (hk.clm_apply contDiffOn_const)

lemma exists_smooth_branches_multisectionOfVector (hΓ : ∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀)
    (hS : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ S, R.toFun g e ∈ S ↔ g ∈ Γ) {c : ℝ}
    (hcpt : IsCompact (S ∩ closedBall e₀ c)) (hc : 0 ≤ c)
    (hbr : ∀ g₁ ∈ unitary (StandardInnerSpaceEnd r), ∀ x₁ ∈ S, ∃ (U : Set E) (k : E → StandardInnerSpaceEnd r), IsOpen U ∧
      R.toFun g₁ x₁ ∈ U ∧ ContDiffOn ℝ ∞ k U ∧ k (R.toFun g₁ x₁) = g₁ ∧
      ∀ e ∈ U, k e ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun (star (k e)) e ∈ S)
    (w : StandardInnerSpace r) (e' : E) : ∃ (U : Set E) (b : Fin Γ.card → E → StandardInnerSpace r), IsOpen U ∧ e' ∈ U ∧
      (∀ j, ContDiffOn ℝ ∞ (b j) U) ∧
      ∀ e ∈ U, multisectionOfVector R e₀ Γ S c w e = (Finset.univ.val.map fun j => b j e) := by
  by_cases he' : e' ∈ orbitTube R (S ∩ closedBall e₀ c)
  · obtain ⟨g₁, hg₁, x₁, hx₁, rfl⟩ := he'
    obtain ⟨U, k, hUo, hmem, hk, -, hkU⟩ := hbr g₁ hg₁ x₁ hx₁.1
    refine ⟨U, fun j e => smoothBumpBelowSq c (‖R.toFun (star (k e)) e - e₀‖ ^ 2) • k e ((Γ.equivFin.symm j : StandardInnerSpaceEnd r) w),
      hUo, hmem, fun j => contDiffOn_smoothBumpBelowSq_smul hk c _, fun e he => ?_⟩
    conv_lhs => rw [← orthogonalRep_apply_star_apply R (hkU e he).1 e]
    rw [multisectionOfVector_orthogonalRep_apply hΓ hS c w (hkU e he).1 (hkU e he).2, val_map_eq_univ_map_equivFin_symm]
  · refine ⟨(orbitTube R (S ∩ closedBall e₀ c))ᶜ, fun _ _ => 0, (isClosed_orbitTube R hcpt).isOpen_compl, he',
      fun j => contDiffOn_const, fun e he => ?_⟩
    rw [← val_map_eq_univ_map_equivFin_symm Γ (fun _ => (0 : StandardInnerSpace r))]
    by_cases hT : e ∈ orbitTube R S
    · obtain ⟨g, hg, x, hx, rfl⟩ := hT
      have hxb : x ∉ closedBall e₀ c := fun hxb => he ⟨g, hg, x, ⟨hx, hxb⟩, rfl⟩
      rw [mem_closedBall, not_le, dist_eq_norm] at hxb
      rw [multisectionOfVector_orthogonalRep_apply hΓ hS c w hg hx, smoothBumpBelowSq_eq_zero (by nlinarith)]
      simp
    · exact multisectionOfVector_eq_zero_of_not_mem_orbitTube c w hT

end EquivariantMultisectionSpan
end MonopoleEquations
