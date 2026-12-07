import MonopoleEquations.NeckSplicingLimits.AffineChartForest
noncomputable section
namespace MonopoleEquations
namespace AttachmentForest

section
variable {At Nd X S : Type} (nx : Nd → X → At) (pick : At → Nd) (a₀ : S → At) (K : Nd → Finset X)

noncomputable def atomAlongPath (p : S) : List X → At
  | [] => a₀ p
  | y :: l => nx (pick (atomAlongPath p l)) y

noncomputable def IsAttachedPath (p : S) : List X → Prop
  | [] => True
  | y :: l => IsAttachedPath p l ∧ y ∈ K (pick (atomAlongPath nx pick a₀ p l))

theorem isAttachedPath_cons (p : S) (y : X) (l : List X) :
    IsAttachedPath nx pick a₀ K p (y :: l) ↔ IsAttachedPath nx pick a₀ K p l ∧ y ∈ K (pick (atomAlongPath nx pick a₀ p l)) :=
  Iff.rfl

theorem isAttachedPath_nil (p : S) : IsAttachedPath nx pick a₀ K p [] := trivial

theorem atomAlongPath_cons (p : S) (y : X) (l : List X) :
    atomAlongPath nx pick a₀ p (y :: l) = nx (pick (atomAlongPath nx pick a₀ p l)) y := rfl

def ForestNode := {q : S × List X // IsAttachedPath nx pick a₀ K q.1 q.2}

def parent : ForestNode nx pick a₀ K → Option (ForestNode nx pick a₀ K)
  | ⟨(_, []), _⟩ => none
  | ⟨(p, _ :: l), h⟩ => some ⟨(p, l), ((isAttachedPath_cons nx pick a₀ K p _ l).1 h).1⟩

theorem atomAlongPath_good_and_length_le {N : At → ℕ} {Good : At → Prop} {Res : At → Nd → Prop}
    (hpick : ∀ a, Good a → Res a (pick a) ∧
      ∀ y ∈ K (pick a), Good (nx (pick a) y) ∧ N (nx (pick a) y) < N a)
    (h0 : ∀ p, Good (a₀ p)) (p : S) : ∀ l, IsAttachedPath nx pick a₀ K p l →
      Good (atomAlongPath nx pick a₀ p l) ∧ N (atomAlongPath nx pick a₀ p l) + l.length ≤ N (a₀ p)
  | [], _ => ⟨h0 p, by simp [atomAlongPath]⟩
  | y :: l, h => by
    rw [isAttachedPath_cons] at h
    obtain ⟨hg, hn⟩ := atomAlongPath_good_and_length_le hpick h0 p l h.1
    have := (hpick _ hg).2 y h.2
    refine ⟨by rw [atomAlongPath_cons]; exact this.1, ?_⟩
    rw [atomAlongPath_cons, List.length_cons]; omega

theorem finite_setOf_isAttachedPath_length_le (p : S) :
    ∀ k, {l : List X | IsAttachedPath nx pick a₀ K p l ∧ l.length ≤ k}.Finite
  | 0 => (Set.finite_singleton ([] : List X)).subset (by
      rintro (_ | ⟨y, l⟩) ⟨-, hl⟩
      · simp
      · simp at hl)
  | k + 1 => by
    refine ((Set.finite_singleton ([] : List X)).union ((finite_setOf_isAttachedPath_length_le p k).biUnion
      fun l _ => (K (pick (atomAlongPath nx pick a₀ p l))).finite_toSet.image (fun y => y :: l))).subset ?_
    rintro (_ | ⟨y, l⟩) ⟨hv, hl⟩
    · simp
    · right
      rw [isAttachedPath_cons] at hv
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨l, ⟨hv.1, by simp at hl; omega⟩, y, hv.2, rfl⟩

end

theorem exists_finite_forest {At Nd X S : Type} [Fintype S] (N : At → ℕ) (Good : At → Prop) (K : Nd → Finset X)
    (nx : Nd → X → At) (Res : At → Nd → Prop) (pick : At → Nd)
    (hpick : ∀ a, Good a → Res a (pick a) ∧
      ∀ y ∈ K (pick a), Good (nx (pick a) y) ∧ N (nx (pick a) y) < N a)
    (a₀ : S → At) (h0 : ∀ p, Good (a₀ p)) (x₀ : X) :
    ∃ (J : Type) (_ : Fintype J) (par : J → Option J) (rt : J → S) (att : J → X) (nd : J → Nd)
      (d : J → ℕ),
      (∀ v u, par v = some u → d u < d v ∧ rt v = rt u ∧ att v ∈ K (nd u) ∧
        Res (nx (nd u) (att v)) (nd v)) ∧
      (∀ v, par v = none → Res (a₀ (rt v)) (nd v)) ∧ (∀ p, ∃! v, par v = none ∧ rt v = p) ∧
      ∀ u, ∀ y ∈ K (nd u), ∃! v, par v = some u ∧ att v = y := by
  have hfin : Finite (ForestNode nx pick a₀ K) := by
    have : {q : S × List X | IsAttachedPath nx pick a₀ K q.1 q.2}.Finite :=
      (Set.finite_iUnion fun p => (finite_setOf_isAttachedPath_length_le nx pick a₀ K p (N (a₀ p))).image
        (fun l => (p, l))).subset (by
        rintro ⟨p, l⟩ hv
        simp only [Set.mem_iUnion, Set.mem_image]
        have := (atomAlongPath_good_and_length_le nx pick a₀ K hpick h0 p l hv).2
        exact ⟨p, l, ⟨hv, by omega⟩, rfl⟩)
    exact this.to_subtype
  refine ⟨ForestNode nx pick a₀ K, Fintype.ofFinite _, parent nx pick a₀ K, fun v => v.1.1,
    fun v => v.1.2.headD x₀, fun v => pick (atomAlongPath nx pick a₀ v.1.1 v.1.2), fun v => v.1.2.length,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨p, _ | ⟨y, l⟩⟩, hv⟩ u h
    · simp [parent] at h
    · simp only [parent] at h
      cases h
      have hv' := (isAttachedPath_cons nx pick a₀ K p y l).1 hv
      have hg := (atomAlongPath_good_and_length_le nx pick a₀ K hpick h0 p (y :: l) hv).1
      refine ⟨by simp, rfl, hv'.2, ?_⟩
      exact (hpick _ hg).1
  · rintro ⟨⟨p, _ | ⟨y, l⟩⟩, hv⟩ h
    · exact (hpick _ (h0 p)).1
    · simp [parent] at h
  · intro p
    refine ⟨⟨(p, []), isAttachedPath_nil nx pick a₀ K p⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨p', _ | ⟨y, l⟩⟩, hv⟩ ⟨h1, h2⟩
    · simp only at h2
      subst h2; rfl
    · simp [parent] at h1
  · rintro ⟨⟨p, l⟩, hv⟩ y hy
    refine ⟨⟨(p, y :: l), (isAttachedPath_cons nx pick a₀ K p y l).2 ⟨hv, hy⟩⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨p', _ | ⟨y', l'⟩⟩, hv'⟩ ⟨h1, h2⟩
    · simp [parent] at h1
    · simp only [parent] at h1
      simp only [List.headD_cons] at h2
      obtain ⟨rfl, rfl⟩ := h1
      subst h2; rfl

theorem exists_equiv_fin_lt_of_lt {J : Type} [Fintype J] (d : J → ℕ) :
    ∃ n, ∃ e : Fin n ≃ J, ∀ i j, d (e i) < d (e j) → i < j := by
  let f : J → Lex (ℕ × Fin (Fintype.card J)) := fun j => toLex (d j, Fintype.equivFin J j)
  have hf : Function.Injective f := by
    intro a b h
    have := congrArg (fun x => (ofLex x).2) h
    simpa [f] using this
  let _ : LinearOrder J := LinearOrder.lift' f hf
  let o := Fintype.orderIsoFinOfCardEq J (rfl : Fintype.card J = Fintype.card J)
  refine ⟨Fintype.card J, o.toEquiv, fun i j h => ?_⟩
  by_contra hji
  push Not at hji
  have h1 : o j ≤ o i := o.le_iff_le.2 hji
  have h2 : f (o j) ≤ f (o i) := h1
  simp only [f, Prod.Lex.toLex_le_toLex] at h2
  change d (o i) < d (o j) at h
  rcases h2 with h2 | ⟨h2, -⟩ <;> omega

theorem option_map_symm_eq_some_iff {J : Type} {n : ℕ} (e : Fin n ≃ J) (x : Option J) (u : Fin n) :
    x.map e.symm = some u ↔ x = some (e u) := by
  cases x with
  | none => simp
  | some a => simp [Equiv.symm_apply_eq]

end AttachmentForest

open AttachmentForest in
theorem existsFiniteForestResolution : ExistsFiniteForestResolution := by
  intro At Nd N Good K nx Res H S _ a₀ h0
  by_cases hNd : Nonempty Nd
  · have : ∀ a, ∃ v, Good a → Res a v ∧ ∀ y ∈ K v, Good (nx v y) ∧ N (nx v y) < N a := by
      intro a
      by_cases hg : Good a
      · obtain ⟨v, hv⟩ := H a hg
        exact ⟨v, fun _ => hv⟩
      · exact ⟨Classical.choice hNd, fun h => absurd h hg⟩
    choose pick hpick using this
    obtain ⟨J, _, par, rt, att, nd, d, h1, h2, h3, h4⟩ :=
      exists_finite_forest N Good K nx Res pick hpick a₀ h0 (0 : RealFourSpace)
    obtain ⟨n, e, he⟩ := exists_equiv_fin_lt_of_lt d
    refine ⟨n, fun i => (par (e i)).map e.symm, fun i => rt (e i), fun i => att (e i),
      fun i => nd (e i), ?_, ?_, ?_, ?_⟩
    · intro v u h
      rw [option_map_symm_eq_some_iff] at h
      obtain ⟨a, b, c, d'⟩ := h1 _ _ h
      exact ⟨he _ _ a, b, c, d'⟩
    · intro v h
      rw [Option.map_eq_none_iff] at h
      exact h2 _ h
    · intro p
      obtain ⟨w, hw, hu⟩ := h3 p
      refine ⟨e.symm w, by simpa using hw, fun v hv => ?_⟩
      dsimp only at hv
      rw [Option.map_eq_none_iff] at hv
      rw [← hu (e v) hv]; simp
    · intro u y hy
      obtain ⟨w, hw, hu⟩ := h4 (e u) y hy
      refine ⟨e.symm w, ?_, fun v hv => ?_⟩
      · dsimp only
        rw [option_map_symm_eq_some_iff]; simpa using hw
      · dsimp only at hv
        rw [option_map_symm_eq_some_iff] at hv
        rw [← hu (e v) hv]; simp
  · have hS : IsEmpty S := ⟨fun p => hNd ⟨(H _ (h0 p)).choose⟩⟩
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun v => v.elim0, fun v => v.elim0, fun p => hS.elim p, fun u => u.elim0⟩

instance instFactExistsFiniteForestResolution : Fact ExistsFiniteForestResolution := ⟨existsFiniteForestResolution⟩

end MonopoleEquations
