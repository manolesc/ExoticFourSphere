import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvertibleCompactCorrection

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_add (hc : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hc E F F).2.1 K K' h h'

theorem isFiniteRankLimit_sub (hc : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have h2 : IsFiniteRankLimit ((-1 : ℝ) • K') := (hc E F F).2.2.1 (-1) K' h'
  rw [neg_one_smul] at h2
  rw [sub_eq_add_neg]
  exact isFiniteRankLimit_add hc h h2

theorem isFiniteRankLimit_clm_comp (hc : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hc E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_clm (hc : ApproximableIsClosedIdeal) {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  (hc E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_of_isFiniteRank (hc : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsFiniteRankLimit K :=
  (hc E F F).1 K h
end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isOpen_setOf_isInvertible : IsOpen {T : E →L[ℝ] F | T.IsInvertible} := by
  have : {T : E →L[ℝ] F | T.IsInvertible} = Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    ext T
    exact ⟨fun ⟨e, he⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨e, he⟩⟩
  rw [this]
  exact ContinuousLinearEquiv.isOpen

theorem comp_inverse_of_isInvertible {T : E →L[ℝ] F} (h : T.IsInvertible) :
    T ∘L T.inverse = ContinuousLinearMap.id ℝ F := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  ext x
  simp

theorem inverse_comp_of_isInvertible {T : E →L[ℝ] F} (h : T.IsInvertible) :
    T.inverse ∘L T = ContinuousLinearMap.id ℝ E := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  ext x
  simp

theorem isInvertible_inverse {T : E →L[ℝ] F} (h : T.IsInvertible) : T.inverse.IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearMap.isInvertible_equiv

def HasInvertibleLiftOn (R : ℝ → E →L[ℝ] F) (a : ℝ) : Prop :=
  ∃ S : ℝ → E →L[ℝ] F, ContinuousOn S (Set.Icc 0 a) ∧
    ∀ t ∈ Set.Icc (0:ℝ) a, (S t).IsInvertible ∧ IsFiniteRankLimit (S t - R t)

theorem hasInvertibleLiftOn_of_isInvertible_add_on_Icc (hc : ApproximableIsClosedIdeal) (R : ℝ → E →L[ℝ] F) (hR : Continuous R) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a ≤ b) (ha : HasInvertibleLiftOn R a) (K : E →L[ℝ] F) (hK : IsFiniteRankLimit K)
    (hinv : ∀ s ∈ Set.Icc a b, (R s + K).IsInvertible) : HasInvertibleLiftOn R b := by
  obtain ⟨S, hS, hSt⟩ := ha
  have haa : a ∈ Set.Icc (0:ℝ) a := ⟨h0, le_rfl⟩
  have hIa : (R a + K).IsInvertible := hinv a ⟨le_rfl, hab⟩
  set V := (R a + K).inverse with hV
  refine ⟨fun t => ((R (max t a) + K) ∘L V) ∘L S (min t a), ?_, ?_⟩
  · have h1 : Continuous fun t => (R (max t a) + K) ∘L V :=
      ((hR.comp (continuous_id.max continuous_const)).add continuous_const).clm_comp
        continuous_const
    have h2 : ContinuousOn (fun t => S (min t a)) (Set.Icc 0 b) := by
      refine hS.comp (continuous_id.min continuous_const).continuousOn ?_
      intro t ht
      exact ⟨le_min ht.1 h0, min_le_right _ _⟩
    exact h1.continuousOn.clm_comp h2
  · intro t ht
    rcases le_total t a with hta | hta
    · have e1 : max t a = a := max_eq_right hta
      have e2 : min t a = t := min_eq_left hta
      simp only [e1, e2]
      rw [hV, comp_inverse_of_isInvertible hIa, ContinuousLinearMap.id_comp]
      exact hSt t ⟨ht.1, hta⟩
    · have e1 : max t a = t := max_eq_left hta
      have e2 : min t a = a := min_eq_right hta
      simp only [e1, e2]
      obtain ⟨hSa, hSc⟩ := hSt a haa
      refine ⟨((hinv t ⟨hta, ht.2⟩).comp (isInvertible_inverse hIa)).comp hSa, ?_⟩
      have key : ((R t + K) ∘L V) ∘L S a - R t =
          R t ∘L (V ∘L (S a - (R a + K))) + K ∘L (V ∘L S a) := by
        rw [ContinuousLinearMap.comp_sub, hV, inverse_comp_of_isInvertible hIa, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.add_comp]
        abel
      rw [key]
      refine isFiniteRankLimit_add hc (isFiniteRankLimit_clm_comp hc _ (isFiniteRankLimit_clm_comp hc _ ?_)) (isFiniteRankLimit_comp_clm hc _ hK)
      rw [sub_add_eq_sub_sub]
      exact isFiniteRankLimit_sub hc hSc hK

theorem hasInvertibleLiftOn_one_of_index_eq_zero (hc : ApproximableIsClosedIdeal) (hi : IndexCalculus) (R : ℝ → E →L[ℝ] F) (hR : Continuous R)
    (hF : ∀ t ∈ Set.Icc (0:ℝ) 1, IsFiniteIndex (R t) ∧ index (R t) = 0) : HasInvertibleLiftOn R 1 := by
  have hex : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ K : E →L[ℝ] F, IsFiniteRank K ∧ (R t + K).IsInvertible :=
    fun t ht => (hi E F (R t)).2.2.1 (hF t ht).1 (hF t ht).2
  choose! K hK using hex
  let c : Set.Icc (0:ℝ) 1 → Set ℝ := fun i => {s | (R s + K i).IsInvertible}
  have hco : ∀ i, IsOpen (c i) := fun i =>
    isOpen_setOf_isInvertible.preimage (hR.add continuous_const)
  have hcov : Set.Icc (0:ℝ) 1 ⊆ ⋃ i, c i := fun t ht =>
    Set.mem_iUnion.2 ⟨⟨t, ht⟩, (hK t ht).2⟩
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hco hcov
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set M : ℝ := (N : ℝ) + 1 with hM
  have hMpos : 0 < M := by positivity
  have hind : ∀ n : ℕ, n ≤ N + 1 → HasInvertibleLiftOn R (n / M) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨i, hi⟩ := hL 0 ⟨le_rfl, zero_le_one⟩
      have h0 : (R 0 + K i).IsInvertible := hi (Metric.mem_ball_self hδ)
      refine ⟨fun _ => R 0 + K i, continuousOn_const, ?_⟩
      intro t ht
      have : t = 0 := by
        simp only [Nat.cast_zero, zero_div] at ht
        exact le_antisymm ht.2 ht.1
      subst this
      refine ⟨h0, ?_⟩
      rw [add_sub_cancel_left]
      exact isFiniteRankLimit_of_isFiniteRank hc (hK i i.2).1
    | succ n ih =>
      intro hn
      have ha0 : 0 ≤ (n : ℝ) / M := by positivity
      have ha1 : (n : ℝ) / M ≤ 1 := by
        rw [div_le_one hMpos, hM]
        have : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hn
        linarith
      have hb : ((n + 1 : ℕ) : ℝ) / M = n / M + 1 / M := by push_cast; ring
      obtain ⟨i, hi⟩ := hL _ ⟨ha0, ha1⟩
      refine hasInvertibleLiftOn_of_isInvertible_add_on_Icc hc R hR ha0 ?_ (ih (by omega)) (K i) (isFiniteRankLimit_of_isFiniteRank hc (hK i i.2).1) ?_
      · rw [hb]; linarith [one_div_pos.2 hMpos]
      · intro s hs
        apply hi
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [hb] at hs
        have : 1 / M < δ := by rw [hM]; exact hN
        constructor <;> linarith [hs.1, hs.2]
  have := hind (N + 1) le_rfl
  rwa [show ((N + 1 : ℕ) : ℝ) / M = 1 by rw [hM]; push_cast; exact div_self hMpos.ne'] at this

end InvertibleCompactCorrection

open InvertibleCompactCorrection in
theorem indexZeroPathInvertibleLift_of_indexCalculus [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] : IndexZeroPathInvertibleLift := by
  intro E _ _ _ F _ _ _ R hR hF
  let R' : ℝ → E →L[ℝ] F := fun t => R (Set.projIcc 0 1 zero_le_one t)
  have hR' : Continuous R' :=
    hR.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => Subtype.mem _)
  have hRR : ∀ t ∈ Set.Icc (0:ℝ) 1, R' t = R t := fun t ht => by
    simp only [R', Set.projIcc_of_mem zero_le_one ht]
  obtain ⟨S, hS, hSt⟩ := hasInvertibleLiftOn_one_of_index_eq_zero (Fact.out : ApproximableIsClosedIdeal) (Fact.out : IndexCalculus) R' hR'
    (fun t ht => by rw [hRR t ht]; exact hF t ht)
  refine ⟨S, hS, fun t ht => ?_⟩
  rw [← hRR t ht]
  exact hSt t ht

instance instFactIndexZeroPathInvertibleLift [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] :
    Fact IndexZeroPathInvertibleLift := ⟨indexZeroPathInvertibleLift_of_indexCalculus⟩

end MonopoleEquations
