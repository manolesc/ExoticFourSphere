import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
open Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RetractionHomotopy
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

noncomputable def iteratedPush (g : GluingData) : List (TubeFace × ℝ × ℝ) → ComplexTwoSpace → ComplexTwoSpace
  | [], u => u
  | e :: l, u => g.fibrePush e.1 e.2.1 e.2.2 (iteratedPush g l u)

def AdmissiblePushes (l : List (TubeFace × ℝ × ℝ)) : Prop := ∀ e ∈ l, e.2.1 ≤ 1 ∧ e.2.2 ∈ Icc (0 : ℝ) 1

lemma admissiblePushes_tail {e : TubeFace × ℝ × ℝ} {l : List (TubeFace × ℝ × ℝ)} (h : AdmissiblePushes (e :: l)) : AdmissiblePushes l :=
  fun e' he' => h e' (List.mem_cons_of_mem _ he')

lemma admissiblePushes_head {e : TubeFace × ℝ × ℝ} {l : List (TubeFace × ℝ × ℝ)} (h : AdmissiblePushes (e :: l)) :
    e.2.1 ≤ 1 ∧ e.2.2 ∈ Icc (0 : ℝ) 1 := h e (by simp)

lemma iteratedPush_mem_genericLocus (hP : g.FibrePushProperties) : ∀ l : List (TubeFace × ℝ × ℝ), AdmissiblePushes l → ∀ u ∈ genericLocus, iteratedPush g l u ∈ genericLocus
  | [], _, _, hu => hu
  | e :: l, h, u, hu => hP.push_mem_genericLocus _ _ _ _ (admissiblePushes_head h).1 (admissiblePushes_head h).2 (iteratedPush_mem_genericLocus hP l (admissiblePushes_tail h) u hu)

lemma iteratedPush_eq_self (hP : g.FibrePushProperties) (u : ComplexTwoSpace) : ∀ l : List (TubeFace × ℝ × ℝ),
    (∀ e ∈ l, e.2.1 ≤ 1 ∧ (e.2.2 = 0 ∨ e.2.1 ≤ g.cappedTubeHeight e.1 u)) → iteratedPush g l u = u
  | [], _ => rfl
  | e :: l, h => by
      have ih := iteratedPush_eq_self hP u l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      have he := h e (by simp)
      show g.fibrePush e.1 e.2.1 e.2.2 (iteratedPush g l u) = u
      rw [ih]; exact hP.push_eq_self_of_eq_zero_or_le _ _ _ _ he.1 he.2

lemma cappedTubeHeight_le_fibrePush (hP : g.FibrePushProperties) (hM : g.PushMonotone) {D D' : TubeFace} {a s : ℝ} {u : ComplexTwoSpace}
    (hD : ¬ (D = .horizontalNegDeck ∧ D' = .horizontalNeg)) (ha : a ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ genericLocus) :
    g.cappedTubeHeight D' u ≤ g.cappedTubeHeight D' (g.fibrePush D a s u) := by
  by_cases h : D = D'
  · subst h; rw [hP.push_level_spec D a s u ha hs hu]
    exact le_add_of_nonneg_right (mul_nonneg hs.1 (le_max_left _ _))
  · exact hM.rhoT_le_rhoT_push_of_ne D D' a s u h ha hs hu hD

lemma le_cappedTubeHeight_fibrePush_one (hP : g.FibrePushProperties) {D : TubeFace} {a : ℝ} {u : ComplexTwoSpace} (ha : a ≤ 1) (hu : u ∈ genericLocus) :
    a ≤ g.cappedTubeHeight D (g.fibrePush D a 1 u) := by
  rw [hP.push_level_spec D a 1 u ha ⟨zero_le_one, le_rfl⟩ hu, one_mul]
  linarith [le_max_right 0 (a - g.cappedTubeHeight D u)]

lemma cappedTubeHeight_le_iteratedPush (hP : g.FibrePushProperties) (hM : g.PushMonotone) : ∀ l : List (TubeFace × ℝ × ℝ), AdmissiblePushes l →
    (∀ e ∈ l, e.1 ≠ .horizontalNegDeck) → ∀ u ∈ genericLocus, ∀ D, g.cappedTubeHeight D u ≤ g.cappedTubeHeight D (iteratedPush g l u)
  | [], _, _, _, _, _ => le_rfl
  | e :: l, h, h24, u, hu, D => by
      have ih := cappedTubeHeight_le_iteratedPush hP hM l (admissiblePushes_tail h) (fun e' he' => h24 e' (List.mem_cons_of_mem _ he')) u hu D
      have hne : e.1 ≠ .horizontalNegDeck := h24 e (by simp)
      exact ih.trans (cappedTubeHeight_le_fibrePush hP hM (fun hh => hne hh.1) (admissiblePushes_head h).1 (admissiblePushes_head h).2
        (iteratedPush_mem_genericLocus hP l (admissiblePushes_tail h) u hu))

lemma le_cappedTubeHeight_iteratedPush (hP : g.FibrePushProperties) (hM : g.PushMonotone) (t : ℝ) : ∀ l : List (TubeFace × ℝ × ℝ), AdmissiblePushes l →
    (∀ e ∈ l, e.1 ≠ .horizontalNegDeck ∧ e.2.2 = 1 ∧ t ≤ e.2.1) → ∀ u ∈ genericLocus, ∀ D,
    (D ∈ l.map Prod.fst ∨ t ≤ g.cappedTubeHeight D u) → t ≤ g.cappedTubeHeight D (iteratedPush g l u)
  | [], _, _, _, _, _, hD => by
      rcases hD with hD | hD
      · simp at hD
      · exact hD
  | e :: l, h, hl, u, hu, D, hD => by
      have he := hl e (by simp)
      have hm := iteratedPush_mem_genericLocus hP l (admissiblePushes_tail h) u hu
      show t ≤ g.cappedTubeHeight D (g.fibrePush e.1 e.2.1 e.2.2 (iteratedPush g l u))
      by_cases hE : e.1 = D
      · subst hE; rw [he.2.1]
        exact he.2.2.trans (le_cappedTubeHeight_fibrePush_one hP (admissiblePushes_head h).1 hm)
      · have hD' : D ∈ l.map Prod.fst ∨ t ≤ g.cappedTubeHeight D u := by
          rcases hD with hD | hD
          · rw [List.map_cons, List.mem_cons] at hD
            rcases hD with hD | hD
            · exact absurd hD.symm hE
            · exact Or.inl hD
          · exact Or.inr hD
        have ih := le_cappedTubeHeight_iteratedPush hP hM t l (admissiblePushes_tail h) (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) u hu D hD'
        exact ih.trans (cappedTubeHeight_le_fibrePush hP hM (fun hh => he.1 hh.1) (admissiblePushes_head h).1 (admissiblePushes_head h).2 hm)

def evalPushes (l : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ))) (τ : ℝ) : List (TubeFace × ℝ × ℝ) :=
  l.map fun e => (e.1, e.2.1 τ, e.2.2 τ)

def AdmissibleParameterList (l : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ))) : Prop := ∀ e ∈ l, Continuous e.2.1 ∧
  Continuous e.2.2 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, e.2.1 τ ≤ 1 ∧ e.2.2 τ ∈ Icc (0 : ℝ) 1

lemma admissiblePushes_evalPushes {l : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ))} (h : AdmissibleParameterList l) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AdmissiblePushes (evalPushes l τ) := by
  intro e he
  simp only [evalPushes, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact (h e' he').2.2 τ hτ

lemma continuousOn_fibrePush_comp (hP : g.FibrePushProperties) (D : TubeFace) {A S : ℝ → ℝ} (hA : Continuous A) (hS : Continuous S)
    (hAS : ∀ τ ∈ Icc (0 : ℝ) 1, A τ ≤ 1 ∧ S τ ∈ Icc (0 : ℝ) 1) {F : ℝ × ComplexTwoSpace → ComplexTwoSpace}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ genericLocus)) (hFm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ genericLocus, F x ∈ genericLocus) :
    ContinuousOn (fun x => g.fibrePush D (A x.1) (S x.1) (F x)) (Icc 0 1 ×ˢ genericLocus) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ genericLocus, g.fibrePush D (A x.1) (S x.1) (F x) ∈ genericLocus := by
  refine ⟨?_, fun x hx => hP.push_mem_genericLocus _ _ _ _ (hAS _ hx.1).1 (hAS _ hx.1).2 (hFm x hx)⟩
  have hc : ContinuousOn (fun x : ℝ × ComplexTwoSpace => (A x.1, S x.1, F x)) (Icc 0 1 ×ˢ genericLocus) :=
    (hA.comp continuous_fst).continuousOn.prodMk ((hS.comp continuous_fst).continuousOn.prodMk hF)
  exact (hP.continuousOn_push D).comp hc fun x hx => ⟨mem_Iic.2 (hAS _ hx.1).1, (hAS _ hx.1).2, hFm x hx⟩

lemma continuousOn_iteratedPush_evalPushes (hP : g.FibrePushProperties) : ∀ l : List (TubeFace × (ℝ → ℝ) × (ℝ → ℝ)), AdmissibleParameterList l →
    ∀ F : ℝ × ComplexTwoSpace → ComplexTwoSpace, ContinuousOn F (Icc 0 1 ×ˢ genericLocus) → (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ genericLocus, F x ∈ genericLocus) →
    ContinuousOn (fun x => iteratedPush g (evalPushes l x.1) (F x)) (Icc 0 1 ×ˢ genericLocus) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ genericLocus, iteratedPush g (evalPushes l x.1) (F x) ∈ genericLocus
  | [], _, F, hF, hFm => ⟨hF, hFm⟩
  | e :: l, h, F, hF, hFm => by
      obtain ⟨ih1, ih2⟩ := continuousOn_iteratedPush_evalPushes hP l (fun e' he' => h e' (List.mem_cons_of_mem _ he')) F hF hFm
      have he := h e (by simp)
      exact continuousOn_fibrePush_comp hP e.1 he.1 he.2.1 he.2.2 ih1 ih2

end MonopoleEquations.RetractionHomotopy
