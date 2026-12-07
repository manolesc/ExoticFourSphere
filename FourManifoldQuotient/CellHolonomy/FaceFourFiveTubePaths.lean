import FourManifoldQuotient.CellHolonomy.FaceFourFiveTubeMap

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceFourFiveTube

theorem re_add_mul_sub (a1 a2 b1 b2 t : ℝ) :
    ((⟨a1, a2⟩ : ℂ) + (t : ℂ) * (⟨b1, b2⟩ - ⟨a1, a2⟩)).re = a1 + t * (b1 - a1) := by
  simp

theorem im_add_mul_sub (a1 a2 b1 b2 t : ℝ) :
    ((⟨a1, a2⟩ : ℂ) + (t : ℂ) * (⟨b1, b2⟩ - ⟨a1, a2⟩)).im = a2 + t * (b2 - a2) := by
  simp

theorem memTube_add_mul_sub (a1 a2 b1 b2 θ t : ℝ)
    (h1 : a1 + t * (b1 - a1) = 1 → a2 + t * (b2 - a2) = 0 → False)
    (h2 : a1 + t * (b1 - a1) = -1 → a2 + t * (b2 - a2) = 0 → False)
    (h3 : -2 ≤ a1 + t * (b1 - a1)) (h4 : a1 + t * (b1 - a1) ≤ 2)
    (h5 : -1 ≤ a2 + t * (b2 - a2)) (h6 : a2 + t * (b2 - a2) ≤ 1) :
    MemTube ((⟨a1, a2⟩ : ℂ) + (t : ℂ) * (⟨b1, b2⟩ - ⟨a1, a2⟩)) θ := by
  have r := re_add_mul_sub a1 a2 b1 b2 t
  have i := im_add_mul_sub a1 a2 b1 b2 t
  refine memTube_of_bounds θ (ne_of_not_re_eq_and_im_eq fun e1 e2 => h1 ?_ ?_) (ne_of_not_re_eq_and_im_eq fun e1 e2 => h2 ?_ ?_) ?_ ?_ ?_ ?_
  · rw [← r, e1]; simp
  · rw [← i, e2]; simp
  · rw [← r, e1]; simp
  · rw [← i, e2]; simp
  · rw [r]; exact h3
  · rw [r]; exact h4
  · rw [i]; exact h5
  · rw [i]; exact h6

theorem memTube_mk (a1 a2 θ : ℝ) (h1 : a1 = 1 → a2 = 0 → False) (h2 : a1 = -1 → a2 = 0 → False)
    (h3 : -2 ≤ a1) (h4 : a1 ≤ 2) (h5 : -1 ≤ a2) (h6 : a2 ≤ 1) : MemTube ⟨a1, a2⟩ θ :=
  memTube_of_bounds θ (ne_of_not_re_eq_and_im_eq fun e1 e2 => h1 (by simpa using e1) (by simpa using e2))
    (ne_of_not_re_eq_and_im_eq fun e1 e2 => h2 (by simpa using e1) (by simpa using e2)) h3 h4 h5 h6

theorem pos_or_ne_zero_of_eq_zero_imp_pos (x y : ℝ) (h : y = 0 → 0 < x) : 0 < x ∨ y ≠ 0 := by
  by_cases hy : y = 0
  · exact Or.inl (h hy)
  · exact Or.inr hy

theorem segmentPath_apply (a b : ℂ) (θ : ℝ) (ha : MemTube a θ) (hb : MemTube b θ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemTube (a + t * (b - a)) θ) (t : I) :
    segmentPath a b θ ha hb h t = mk (a + (t : ℝ) * (b - a)) θ (h t t.2.1 t.2.2) := rfl

theorem anglePath_apply (w : ℂ) (θ₀ θ₁ : ℝ) (hw : ∀ θ, MemTube w θ) (t : I) :
    anglePath w θ₀ θ₁ hw t = mk w (θ₀ + (t : ℝ) * (θ₁ - θ₀)) (hw _) := rfl

theorem tubeToComplement_add_mul_sub_mem_chamberSlitSet (C : Fin 12) (z0 z1 z2 z3 z4 : ℤ) (hs : chamberSignVector C = ![z0, z1, z2, z3, z4])
    (hz : z0 ≠ 0 ∧ z1 ≠ 0 ∧ z2 ≠ 0 ∧ z3 ≠ 0 ∧ z4 ≠ 0) (a1 a2 b1 b2 t : ℝ)
    (hQ : MemTube ((⟨a1, a2⟩ : ℂ) + (t : ℂ) * (⟨b1, b2⟩ - ⟨a1, a2⟩)) (Real.pi / 2))
    (hY : a2 + t * (b2 - a2) ≤ 1)
    (h1 : a2 + t * (b2 - a2) = 0 → 0 < (z1 : ℝ) * (a1 + t * (b1 - a1) + 1))
    (h3 : a2 + t * (b2 - a2) = 0 → 0 < (z3 : ℝ) * (a1 + t * (b1 - a1) - 1)) :
    tubeToComplement (mk _ _ hQ) ∈ chamberSlitSet C := by
  have r := re_add_mul_sub a1 a2 b1 b2 t
  have i := im_add_mul_sub a1 a2 b1 b2 t
  apply tubeToComplement_mk_mem_chamberSlitSet_of_signs C z0 z1 z2 z3 z4 hs hz hQ
  · right; rw [Real.sin_pi_div_two]; norm_num
  · rw [r, i]; exact pos_or_ne_zero_of_eq_zero_imp_pos _ _ h1
  · right; rw [i, Real.sin_pi_div_two]; intro h; linarith
  · rw [r, i]; exact pos_or_ne_zero_of_eq_zero_imp_pos _ _ h3
  · right; rw [i, Real.sin_pi_div_two]; intro h; linarith

theorem tubeToComplement_trans_mem {p q r : ↥(pantsTube verticalTubeRadius)} (γ : Path p q) (δ : Path q r) (S : Set ↥arrangementComplement)
    (h1 : ∀ t, tubeToComplement (γ t) ∈ S) (h2 : ∀ t, tubeToComplement (δ t) ∈ S) : ∀ t, tubeToComplement ((γ.trans δ) t) ∈ S := by
  intro t
  have : (γ.trans δ) t ∈ range (γ.trans δ) := mem_range_self t
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h1 s
  · rw [← hs]; exact h2 s

variable {G : Type} [Group G]

theorem comap_toFun_eq_evalWord {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hS : IsStandardGauge H v) (C : Fin 12) (D D' : Fin 6)
    {p q : ↥(pantsTube verticalTubeRadius)} (γ : Path p q) (hp : tubeToComplement p ∈ imaginaryDirectionTube D) (hq : tubeToComplement q ∈ imaginaryDirectionTube D')
    (hγ : ∀ t, tubeToComplement (γ t) ∈ chamberSlitSet C) :
    (H.comap tubeToComplement).toFun γ = (v.evalWord (chamberDirectionWord C D))⁻¹ * v.evalWord (chamberDirectionWord C D') :=
  hS.toFun_eq_of_mem_chamberSlitSet C D D' (γ.map tubeToComplement.continuous) hp hq hγ

theorem toFun_segmentPath_eq_one_of_im_nonneg {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) (a b : ℂ) (θ : ℝ)
    (ha : MemTube a θ) (hb : MemTube b θ) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemTube (a + t * (b - a)) θ)
    (hup : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ (a + t * (b - a)).im) :
    K.toFun (segmentPath a b θ ha hb h) = 1 := by
  rw [hK.holonomy_eq_of_upperHalfPlane (segmentPath a b θ ha hb h) (ContinuousMap.const I θ) (fun t => rfl)
    (fun t => hup t t.2.1 t.2.2)]
  simp [angleTurns]

theorem toFun_segmentPath_of_im_nonpos {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) (a b : ℂ) (θ : ℝ)
    (ha : MemTube a θ) (hb : MemTube b θ) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemTube (a + t * (b - a)) θ)
    (hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (a + t * (b - a)).im ≤ 0) :
    K.toFun (segmentPath a b θ ha hb h) = (lowerIntervalCorrection α β a)⁻¹ * lowerIntervalCorrection α β b := by
  rw [hK.holonomy_eq_of_lowerHalfPlane (segmentPath a b θ ha hb h) (ContinuousMap.const I θ) (fun t => rfl)
    (fun t => hlow t t.2.1 t.2.2)]
  simp [angleTurns, mk]

theorem toFun_anglePath_of_im_nonneg {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) (w : ℂ) (θ₀ θ₁ : ℝ)
    (hw : ∀ θ, MemTube w θ) (him : 0 ≤ w.im) :
    K.toFun (anglePath w θ₀ θ₁ hw) = μ ^ (⌊θ₁ / (2 * Real.pi)⌋ - ⌊θ₀ / (2 * Real.pi)⌋) := by
  rw [hK.holonomy_eq_of_upperHalfPlane (anglePath w θ₀ θ₁ hw) ⟨fun t => θ₀ + (t : ℝ) * (θ₁ - θ₀), by fun_prop⟩ (fun t => rfl)
    (fun t => him)]
  simp [angleTurns]

end FaceFourFiveTube

end FourManifoldQuotient
