import MonopoleEquations.NeckSplicingLimits.RescaledBallConvergence
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeBallEstimates
variable {J : Type} {par : J → Option J} {d : J → ℕ}

lemma depth_le_of_isDescendant (hd : ∀ v u, par v = some u → d u < d v) {w v : J} (h : IsDescendant par w v) :
    d v ≤ d w := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (hd _ _ h).le.trans ih

lemma isDescendant_or_isDescendant_of_common {w a b : J} (ha : IsDescendant par w a) (hb : IsDescendant par w b) :
    IsDescendant par a b ∨ IsDescendant par b a :=
  Relation.ReflTransGen.total_of_right_unique
    (fun _ _ _ h1 h2 => Option.some_injective _ (h1.symm.trans h2)) ha hb

lemma eq_of_isDescendant_of_parent_eq (hd : ∀ v u, par v = some u → d u < d v) {a b v : J} (h : IsDescendant par a b)
    (ha : par a = some v) (hb : par b = some v) : a = b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨x, h1, h2⟩
  · exact h
  · obtain rfl : v = x := Option.some_injective _ (ha.symm.trans h1)
    exact absurd (depth_le_of_isDescendant hd h2) (not_le.2 (hd _ _ hb))

lemma subtreeSum_eq_add_sum_children [Fintype J] [DecidableEq J] (hd : ∀ v u, par v = some u → d u < d v) (m : J → ℝ)
    (v : J) : subtreeMass par m v = m v + ∑ c : {c // par c = some v}, subtreeMass par m c := by
  classical
  unfold subtreeMass
  rw [Finset.sum_comm]
  have e : m v = ∑ w, if w = v then m w else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ∃ c : {c // par c = some v}, IsDescendant par w c
  · obtain ⟨c, hc⟩ := h
    have h1 : w ≠ v := by
      rintro rfl
      exact absurd (depth_le_of_isDescendant hd hc) (not_le.2 (hd _ _ c.2))
    rw [if_pos (show IsDescendant par w v from Relation.ReflTransGen.tail hc c.2), if_neg h1, zero_add,
      Finset.sum_eq_single c, if_pos hc]
    · intro b _ hb
      refine if_neg fun h2 => hb (Subtype.ext ?_)
      rcases isDescendant_or_isDescendant_of_common hc h2 with h3 | h3
      · exact (eq_of_isDescendant_of_parent_eq hd h3 c.2 b.2).symm
      · exact eq_of_isDescendant_of_parent_eq hd h3 b.2 c.2
    · simp
  · rw [Finset.sum_eq_zero fun c _ => if_neg fun hc => h ⟨c, hc⟩, add_zero]
    refine if_congr ⟨fun h1 => ?_, fun h1 => h1 ▸ Relation.ReflTransGen.refl⟩ rfl rfl
    rcases Relation.ReflTransGen.cases_tail h1 with h2 | ⟨c, h2, h3⟩
    · exact h2.symm
    · exact absurd ⟨⟨c, h3⟩, h2⟩ h

end BubbleTreeBallEstimates
open BubbleTreeBallEstimates

theorem subtreeMassConcentration : SubtreeMassConcentration := by
  intro ι J _ _ l par att base z lam L L₀ T u u' D
  obtain ⟨d, hd⟩ := T.exists_depth_lt_of_parent
  have hρ : ∀ v n, 0 < parentScale par lam v n := by
    intro v n
    unfold parentScale
    cases par v with
    | none => exact one_pos
    | some p => exact (T.shrinkingAffineChart p).scale_pos n
  have hlam : ∀ v, Tendsto (fun n => lam v n / parentScale par lam v n) (l : Filter ι) (𝓝 0) := by
    intro v
    unfold parentScale
    cases h : par v with
    | none => simpa using (T.shrinkingAffineChart v).tendsto_scale_zero
    | some p => exact (T.compatible_of_parent v p h).2.2.1
  have key : ∀ v, (∀ c, par c = some v → MassConcentratesAt (l : Filter ι) (u c) (z c) (parentScale par lam c)
      (|(L₀ c).det| * subtreeMass par (fun w => ∫ y, u' w y) c)) → ∀ w : ι → RealFourSpace,
      Tendsto (fun n => dist (z v n) (w n) / parentScale par lam v n) (l : Filter ι) (𝓝 0) →
      MassConcentratesAt (l : Filter ι) (u v) w (parentScale par lam v)
        (|(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v) := by
    intro v ih w hw
    choose y hy using fun c : {c // par c = some v} => (T.compatible_of_parent c v c.2).2.2.2
    have V : RescaledConvergence (l : Filter ι) (u v) (z v) (lam v) (L v) (base v) (L₀ v) (u' v)
        (fun c : {c // par c = some v} => att c) y (fun c => z c) :=
      { shrinkingAffineChart := T.shrinkingAffineChart v
        eventually_continuousOn_ball := D.exists_continuousOn_ball v
        tendstoUniformlyOn_rescale := fun K hK => D.tendstoUniformlyOn_rescaledDensity v K fun x hx ⟨c, hc, e⟩ => hK hx ⟨⟨c, hc⟩, e⟩
        integrable_limit := D.integrable_profile v
        tendsto_attachingPoint := fun c => (hy c).1
        eventually_eq_affineRescale := fun c => (hy c).2
        injective_attachPoints := fun a b hab => by
          by_contra hne
          exact T.attachment_ne_of_siblings a b v (fun e => hne (Subtype.ext e)) a.2 b.2 hab }
    rw [subtreeSum_eq_add_sum_children hd, mul_add, Finset.mul_sum]
    refine V.massConcentratesAt_of_neck (fun c => ?_) (hρ v) (hlam v) hw (D.no_mass_on_neck v)
    have h1 := ih c c.2
    have h2 : parentScale par lam c = lam v := by
      funext n; unfold parentScale; rw [c.2]; rfl
    rwa [h2, D.density_eq_of_parent c v c.2, (T.compatible_of_parent c v c.2).2.1] at h1
  have main : ∀ k v, Finset.univ.sup d - d v ≤ k → MassConcentratesAt (l : Filter ι) (u v) (z v)
      (parentScale par lam v) (|(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      refine key v (fun c hc => ?_) _ (by simp)
      have := hd c v hc
      have : d c ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ c)
      omega
    | succ k ih =>
      intro v hv
      refine key v (fun c hc => ih c ?_) _ (by simp)
      have := hd c v hc
      omega
  intro v
  refine ⟨main _ v le_rfl, fun hv => ?_⟩
  have h2 : parentScale par lam v = fun _ => 1 := by
    funext n; unfold parentScale; rw [hv]; rfl
  rw [← h2]
  refine key v (fun c _ => main _ c le_rfl) _ ?_
  rw [h2]
  simpa using tendsto_iff_dist_tendsto_zero.1 (T.shrinkingAffineChart v).tendsto_center

instance instFactSubtreeMassConcentration : Fact SubtreeMassConcentration := ⟨subtreeMassConcentration⟩

end MonopoleEquations
