import MonopoleEquations.QuotientGluingModel.IteratedFibrePush
import FourManifoldQuotient.RankSumHomology.GenericLocusRankSumStatement
open Set FourManifoldQuotient
open scoped ContinuousMap
noncomputable section
namespace MonopoleEquations.RetractionHomotopy
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

def completePushesOtherFaces : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ)) :=
  [(.horizontalNeg, id, fun _ => 1), (.horizontalDeck, id, fun _ => 1), (.horizontal, id, fun _ => 1), (.verticalInvDeck, id, fun _ => 1),
   (.verticalInv, id, fun _ => 1), (.verticalDeck, id, fun _ => 1), (.vertical, id, fun _ => 1)]

lemma admissibleParameterList_completePushesOtherFaces : AdmissibleParameterList completePushesOtherFaces := by
  intro e he
  simp only [completePushesOtherFaces, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨continuous_id, continuous_const, fun τ hτ => ⟨hτ.2, zero_le_one, le_rfl⟩⟩

theorem existsRetractionFamily_of_pushMonotone (hP : g.FibrePushProperties) (hM : g.PushMonotone) : g.ExistsRetractionFamily := by
  have h24 := continuousOn_fibrePush_comp (g := g) hP .horizontalNegDeck (A := id) (S := fun _ => 1) continuous_id continuous_const
    (fun τ hτ => ⟨hτ.2, zero_le_one, le_rfl⟩) continuousOn_snd (fun x hx => hx.2)
  obtain ⟨hc, hm⟩ := continuousOn_iteratedPush_evalPushes hP completePushesOtherFaces admissibleParameterList_completePushesOtherFaces _ h24.1 h24.2
  refine ⟨fun x => iteratedPush g (evalPushes completePushesOtherFaces x.1) (g.fibrePush .horizontalNegDeck (id x.1) 1 x.2), hc, fun t ht => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
  · have hmem := hm (t, u) ⟨ht, hu⟩
    refine (hM.forall_le_rhoT_iff_mem_setOfLogRadiusGe t (by linarith [ht.1]) ht.2 _ hmem).1.1 fun D => ?_
    have hin : g.fibrePush .horizontalNegDeck t 1 u ∈ genericLocus := hP.push_mem_genericLocus _ _ _ _ ht.2 ⟨zero_le_one, le_rfl⟩ hu
    refine le_cappedTubeHeight_iteratedPush hP hM t (evalPushes completePushesOtherFaces t) (admissiblePushes_evalPushes admissibleParameterList_completePushesOtherFaces ht) ?_ _ hin D ?_
    · intro e he
      simp only [evalPushes, completePushesOtherFaces, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl, le_rfl⟩
    · by_cases hD : D = .horizontalNegDeck
      · subst hD; exact Or.inr (le_cappedTubeHeight_fibrePush_one hP ht.2 hu)
      · left; cases D <;> simp_all [evalPushes, completePushesOtherFaces]
  · have hall := (hM.forall_le_rhoT_iff_mem_setOfLogRadiusGe t (by linarith [ht.1]) ht.2 u hu.1).1.2 hu
    have h1 : g.fibrePush .horizontalNegDeck t 1 u = u := hP.push_eq_self_of_eq_zero_or_le _ _ _ _ ht.2 (Or.inr (hall _))
    show iteratedPush g (evalPushes completePushesOtherFaces t) (g.fibrePush .horizontalNegDeck t 1 u) = u
    rw [h1]; apply iteratedPush_eq_self hP u
    intro e he
    simp only [evalPushes, completePushesOtherFaces, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨ht.2, Or.inr (hall _)⟩

def clampedPhase (i : ℕ) (s : ℝ) : ℝ := max 0 (min 1 (9 * s - i))

lemma continuous_clampedPhase (i : ℕ) : Continuous (clampedPhase i) :=
  continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))

lemma clampedPhase_mem_Icc (i : ℕ) (s : ℝ) : clampedPhase i s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clampedPhase_zero (i : ℕ) : clampedPhase i 0 = 0 := by
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [clampedPhase, max_eq_left]; exact (min_le_right _ _).trans (by linarith)

lemma clampedPhase_one (i : ℕ) (hi : i ≤ 8) : clampedPhase i 1 = 1 := by
  have : (i : ℝ) ≤ 8 := by exact_mod_cast hi
  rw [clampedPhase, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma clampedPhase_zero_eq_one_of_ne_zero {s : ℝ} (h : clampedPhase 1 s ≠ 0) : clampedPhase 0 s = 1 := by
  have h' : 0 < min 1 (9 * s - ((1 : ℕ) : ℝ)) := by
    rcases le_or_gt (min 1 (9 * s - ((1 : ℕ) : ℝ))) 0 with h0 | h0
    · exact absurd (max_eq_left h0) h
    · exact h0
  have h2 := (lt_min_iff.1 h').2
  simp only [Nat.cast_one] at h2
  rw [clampedPhase, Nat.cast_zero, sub_zero, min_eq_left (by linarith), max_eq_right zero_le_one]

def phasedPushesOtherFaces : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ)) :=
  [(.horizontalDeck, fun _ => 1 / 2, clampedPhase 8), (.horizontal, fun _ => 1 / 2, clampedPhase 7), (.verticalInvDeck, fun _ => 1 / 2, clampedPhase 6),
   (.verticalInv, fun _ => 1 / 2, clampedPhase 5), (.verticalDeck, fun _ => 1 / 2, clampedPhase 4), (.vertical, fun _ => 1 / 2, clampedPhase 3),
   (.horizontalNeg, fun _ => 1, clampedPhase 2)]

lemma admissibleParameterList_phasedPushesOtherFaces : AdmissibleParameterList phasedPushesOtherFaces := by
  intro e he
  simp only [phasedPushesOtherFaces, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨continuous_const, continuous_clampedPhase _, fun τ _ => ⟨by norm_num, clampedPhase_mem_Icc _ _⟩⟩

lemma evalPushes_phasedPushesOtherFaces_ne_horizontalNegDeck (τ : ℝ) : ∀ e ∈ evalPushes phasedPushesOtherFaces τ, e.1 ≠ .horizontalNegDeck := by
  intro e he
  simp only [evalPushes, phasedPushesOtherFaces, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def retractionHomotopy (g : GluingData) (x : ℝ × ComplexTwoSpace) : ComplexTwoSpace :=
  iteratedPush g (evalPushes phasedPushesOtherFaces x.1) (g.fibrePush .horizontalNegDeck (1 / 2) (clampedPhase 1 x.1) (g.fibrePush .horizontalNeg 1 (clampedPhase 0 x.1) x.2))

lemma continuousOn_retractionHomotopy (hP : g.FibrePushProperties) : ContinuousOn (retractionHomotopy g) (Icc 0 1 ×ˢ genericLocus) ∧
    ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ genericLocus, retractionHomotopy g x ∈ genericLocus := by
  have i1 := continuousOn_fibrePush_comp (g := g) hP .horizontalNeg (A := fun _ => 1) (S := clampedPhase 0) continuous_const (continuous_clampedPhase 0)
    (fun τ _ => ⟨le_rfl, clampedPhase_mem_Icc _ _⟩) continuousOn_snd (fun x hx => hx.2)
  have i2 := continuousOn_fibrePush_comp (g := g) hP .horizontalNegDeck (A := fun _ => 1 / 2) (S := clampedPhase 1) continuous_const (continuous_clampedPhase 1)
    (fun τ _ => ⟨by norm_num, clampedPhase_mem_Icc _ _⟩) i1.1 i1.2
  exact continuousOn_iteratedPush_evalPushes hP phasedPushesOtherFaces admissibleParameterList_phasedPushesOtherFaces _ i2.1 i2.2

lemma retractionHomotopy_zero (hP : g.FibrePushProperties) (u : ComplexTwoSpace) : retractionHomotopy g (0, u) = u := by
  have e1 : g.fibrePush .horizontalNeg 1 (clampedPhase 0 0) u = u := hP.push_eq_self_of_eq_zero_or_le _ _ _ _ le_rfl (Or.inl (clampedPhase_zero 0))
  have e2 : g.fibrePush .horizontalNegDeck (1 / 2) (clampedPhase 1 0) u = u := hP.push_eq_self_of_eq_zero_or_le _ _ _ _ (by norm_num) (Or.inl (clampedPhase_zero 1))
  show iteratedPush g (evalPushes phasedPushesOtherFaces 0) (g.fibrePush .horizontalNegDeck (1 / 2) (clampedPhase 1 0) (g.fibrePush .horizontalNeg 1 (clampedPhase 0 0) u)) = u
  rw [e1, e2]; apply iteratedPush_eq_self hP u
  intro e he
  simp only [evalPushes, phasedPushesOtherFaces, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, Or.inl (clampedPhase_zero _)⟩

lemma truncLogRadius_one_pos_iff_two_pos (D : TubeFace) (u : ComplexTwoSpace) : 0 < g.truncLogRadius D 1 u ↔ 0 < g.truncLogRadius D 2 u := by
  unfold GluingData.truncLogRadius; split_ifs <;> simp

lemma mem_positiveLogRadiusLocus_iff (hM : g.PushMonotone) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : u ∈ g.positiveLogRadiusLocus ↔ ∀ D, 0 < g.cappedTubeHeight D u := by
  rw [(hM.forall_le_rhoT_iff_mem_setOfLogRadiusGe 0 (by norm_num) (by norm_num) u hu).2]
  simp only [GluingData.positiveLogRadiusLocus, mem_sep_iff, hu, true_and]
  exact forall_congr' fun D => truncLogRadius_one_pos_iff_two_pos D u

end MonopoleEquations.RetractionHomotopy
