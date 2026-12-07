import MonopoleEquations.NeckSplicingLimits.AffineChartForest
open scoped Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeDisjointness
variable {ι J : Type}

lemma isDescendant_or_isDescendant_or_exists_siblings (par : J → Option J) {v w x : J} (hv : IsDescendant par v x) (hw : IsDescendant par w x) :
    IsDescendant par v w ∨ IsDescendant par w v ∨
    ∃ u c c', par c = some u ∧ par c' = some u ∧ c ≠ c' ∧ IsDescendant par v c ∧ IsDescendant par w c' := by
  unfold IsDescendant at *
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr (Or.inl hw)
  | head hvb hb ih =>
    rename_i v b
    rcases ih with h | h | ⟨u, c, c', hc, hc', hne, h1, h2⟩
    · exact Or.inl (Relation.ReflTransGen.head hvb h)
    · rcases Relation.ReflTransGen.cases_tail h with h | ⟨c', h1, h2⟩
      · subst h; exact Or.inl (Relation.ReflTransGen.single hvb)
      · by_cases hcv : c' = v
        · subst hcv; exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨b, v, c', hvb, h2, fun e => hcv e.symm,
            Relation.ReflTransGen.refl, h1⟩)
    · exact Or.inr (Or.inr ⟨u, c, c', hc, hc', hne, Relation.ReflTransGen.head hvb h1, h2⟩)

lemma exists_child_isDescendant_of_isDescendant_of_ne (par : J → Option J) {w v : J} (h : IsDescendant par w v) (hne : w ≠ v) :
    ∃ c, par c = some v ∧ IsDescendant par w c := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, h1, h2⟩
  · exact absurd h.symm hne
  · exact ⟨c, h2, h1⟩

lemma exists_root_isDescendant (par : J → Option J) (hwf : ∃ d : J → ℕ, ∀ v u, par v = some u → d u < d v) (v : J) :
    ∃ v₀, par v₀ = none ∧ IsDescendant par v v₀ := by
  obtain ⟨d, hd⟩ := hwf
  suffices H : ∀ k, ∀ v, d v = k → ∃ v₀, par v₀ = none ∧ IsDescendant par v v₀ from H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk
    cases hp : par v with
    | none => exact ⟨v, hp, Relation.ReflTransGen.refl⟩
    | some u =>
      obtain ⟨v₀, h0, hb⟩ := ih (d u) (hk ▸ hd v u hp) u rfl
      exact ⟨v₀, h0, Relation.ReflTransGen.head hp hb⟩

lemma dist_affineRescale_eq_mul_norm (z0 : RealFourSpace) (a : ℝ) (ha : 0 < a) (M : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) :
    dist (affineRescale z0 a M x) (affineRescale z0 a M y) = a * ‖M (x - y)‖ := by
  rw [dist_eq_norm]; simp only [affineRescale]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg ha.le]

lemma dist_affineRescale_center (z0 : RealFourSpace) (a : ℝ) (ha : 0 < a) (M : RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) :
    dist (affineRescale z0 a M x) z0 = a * ‖M x‖ := by
  rw [dist_eq_norm]; simp only [affineRescale]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]

lemma eventually_norm_le_norm_add_one_of_tendsto {l : Filter ι} {Ln : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hL : Tendsto Ln l (𝓝 L₀)) :
    ∀ᶠ n in l, ‖Ln n‖ ≤ ‖L₀‖ + 1 := by
  have := (tendsto_iff_norm_sub_tendsto_zero.1 hL).eventually (gt_mem_nhds one_pos)
  filter_upwards [this] with n hn
  have := norm_le_insert' (Ln n) L₀
  linarith

lemma exists_eventually_norm_le_mul_norm_apply_of_isInvertible {l : Filter ι} {Ln : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hL : Tendsto Ln l (𝓝 L₀))
    (hinv : L₀.IsInvertible) : ∃ C > 0, ∀ᶠ n in l, ∀ y, ‖y‖ ≤ C * ‖Ln n y‖ := by
  obtain ⟨e, he⟩ := hinv
  set A := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  have h1 : ∀ y, ‖y‖ ≤ A * ‖L₀ y‖ := by
    intro y
    have hy : y = (e.symm : RealFourSpace →L[ℝ] RealFourSpace) (L₀ y) := by rw [← he]; simp
    calc ‖y‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (L₀ y)‖ := by rw [← hy]
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖L₀ y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ A * ‖L₀ y‖ := by gcongr; linarith
  have hev : ∀ᶠ n in l, ‖Ln n - L₀‖ < 1 / (2 * A) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hL).eventually (gt_mem_nhds (by positivity))
  refine ⟨2 * A, by positivity, hev.mono fun n hn y => ?_⟩
  have h2 : ‖L₀ y‖ ≤ ‖Ln n y‖ + 1 / (2 * A) * ‖y‖ := by
    have e1 : L₀ y = Ln n y - (Ln n - L₀) y := by simp
    have e2 : ‖(Ln n - L₀) y‖ ≤ ‖Ln n - L₀‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    have e3 : ‖Ln n - L₀‖ * ‖y‖ ≤ 1 / (2 * A) * ‖y‖ := by gcongr
    rw [e1]; linarith [norm_sub_le (Ln n y) ((Ln n - L₀) y)]
  have h4 : A * (1 / (2 * A) * ‖y‖) = ‖y‖ / 2 := by field_simp
  have h5 : ‖y‖ ≤ A * ‖Ln n y‖ + ‖y‖ / 2 := by
    calc ‖y‖ ≤ A * ‖L₀ y‖ := h1 y
      _ ≤ A * (‖Ln n y‖ + 1 / (2 * A) * ‖y‖) := by gcongr
      _ = A * ‖Ln n y‖ + ‖y‖ / 2 := by rw [mul_add, h4]
  linarith

end BubbleTreeDisjointness
end MonopoleEquations
