import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationSignComp
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvertibleCompactPerturbationPaths

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem inverse_mem_invertibleCompactPerturbations (hC : ApproximableIsClosedIdeal) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) : T.inverse ∈ invertibleCompactPerturbations E := by
  refine ⟨hT.1.inverse, ?_⟩
  have : T.inverse - 1 = -(T.inverse ∘L (T - 1)) := by
    ext x; simp [map_sub, hT.1.inverse_apply_self]
  rw [this]; exact isFiniteRankLimit_neg hC (isFiniteRankLimit_comp hC _ hT.2)

theorem compactPerturbationSign_inverse (hC : ApproximableIsClosedIdeal) (hF : SignFiniteRankEqDetSign) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) :
    compactPerturbationSign T.inverse = compactPerturbationSign T := by
  have h1 : T ∘L T.inverse = 1 := by ext x; simp [hT.1.self_apply_inverse]
  have h := compactPerturbationSign_comp hC hF hT (inverse_mem_invertibleCompactPerturbations hC hT)
  rw [h1, compactPerturbationSign_one] at h
  rcases compactPerturbationSign_eq_one_or_eq_neg_one T with h2 | h2 <;> rcases compactPerturbationSign_eq_one_or_eq_neg_one T.inverse with h3 | h3 <;>
    rw [h2, h3] at h ⊢ <;> simp_all

theorem eventually_compactPerturbationSign_eq (hC : ApproximableIsClosedIdeal) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) :
    ∀ᶠ S in 𝓝[invertibleCompactPerturbations E] T, compactPerturbationSign S = compactPerturbationSign T := by
  obtain ⟨r, hr, hball⟩ := exists_ball_subset_isInvertible hT.1
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds T hr), self_mem_nhdsWithin]
    with S hS hSG
  exact (compactPerturbationSign_eq_of_joinedIn (joinedIn_of_dist_lt hC hball hT hSG.2 (Metric.mem_ball.1 hS))).symm

theorem conjugate_one (a : E ≃L[ℝ] F) : conjugate a a (1 : E →L[ℝ] E) = 1 := by ext x; simp [conjugate]

theorem conjugate_sub (a : E ≃L[ℝ] F) (X Y : E →L[ℝ] E) : conjugate a a (X - Y) = conjugate a a X - conjugate a a Y := by
  ext x; simp [conjugate]

theorem conjugate_symm_conjugate (a : E ≃L[ℝ] F) (X : E →L[ℝ] E) : conjugate a.symm a.symm (conjugate a a X) = X := by
  ext x; simp [conjugate]

theorem continuous_conjugate (a : E ≃L[ℝ] F) : Continuous fun X : E →L[ℝ] E => conjugate a a X := by
  unfold conjugate; exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem conjugate_mem_invertibleCompactPerturbations (hC : ApproximableIsClosedIdeal) (a : E ≃L[ℝ] F) {X : E →L[ℝ] E} (hX : X ∈ invertibleCompactPerturbations E) :
    conjugate a a X ∈ invertibleCompactPerturbations F := by
  refine ⟨ContinuousLinearMap.isInvertible_equiv.comp
    (hX.1.comp ContinuousLinearMap.isInvertible_equiv), ?_⟩
  have : conjugate a a X - 1 = conjugate a a (X - 1) := by rw [conjugate_sub, conjugate_one]
  rw [this]; unfold conjugate
  exact (hC F E F).2.2.2.2.1 _ (a : E →L[ℝ] F) ((hC F E E).2.2.2.2.2.1 _ _ hX.2)

theorem compactPerturbationSign_conjugate (hC : ApproximableIsClosedIdeal) (a : E ≃L[ℝ] F) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) :
    compactPerturbationSign (conjugate a a T) = compactPerturbationSign T := by
  apply int_eq_of_eq_one_iff (compactPerturbationSign_eq_one_or_eq_neg_one _) (compactPerturbationSign_eq_one_or_eq_neg_one _)
  rw [compactPerturbationSign_eq_one_iff_joinedIn, compactPerturbationSign_eq_one_iff_joinedIn]
  constructor
  · intro h
    have := joinedIn_map (continuous_conjugate a.symm) (fun X hX => conjugate_mem_invertibleCompactPerturbations hC a.symm hX) h
    rwa [conjugate_one, conjugate_symm_conjugate] at this
  · intro h
    have := joinedIn_map (continuous_conjugate a) (fun X hX => conjugate_mem_invertibleCompactPerturbations hC a hX) h
    rwa [conjugate_one] at this

theorem prodMap_mem_invertibleCompactPerturbations (hC : ApproximableIsClosedIdeal) {T : E →L[ℝ] E} {S : F →L[ℝ] F} (hT : T ∈ invertibleCompactPerturbations E)
    (hS : S ∈ invertibleCompactPerturbations F) : T.prodMap S ∈ invertibleCompactPerturbations (E × F) := by
  obtain ⟨e, he⟩ := hT.1
  obtain ⟨f, hf⟩ := hS.1
  refine ⟨⟨e.prodCongr f, ?_⟩, ?_⟩
  · rw [← he, ← hf]; ext p <;> simp
  · have : T.prodMap S - 1 = ((T - 1) ∘L ContinuousLinearMap.fst ℝ E F).prod
        ((S - 1) ∘L ContinuousLinearMap.snd ℝ E F) := by
      ext p <;> simp
    rw [this]
    exact (hC (E × F) E F).2.2.2.2.2.2.1 _ _ ((hC (E × F) E E).2.2.2.2.2.1 _ _ hT.2)
      ((hC (E × F) F F).2.2.2.2.2.1 _ _ hS.2)

end InvertibleCompactPerturbationPaths
end MonopoleEquations
