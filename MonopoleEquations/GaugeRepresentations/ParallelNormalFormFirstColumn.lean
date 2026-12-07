import MonopoleEquations.GaugeRepresentations.ParallelNormalFormMomentMap

noncomputable section
namespace MonopoleEquations
namespace FirstRepNormalFormClassification

def IsNormalFormFirstColumn (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) : Prop :=
  ∃ e : ℝ, IsSign e ∧ d 0 2 = e * d 0 1 ∧ d 1 2 = e * d 1 1 ∧ d 0 0 ^ 2 + d 1 0 ^ 2 = c ^ 2 ∧
    d 0 1 ^ 2 + d 1 1 ^ 2 = c ^ 2 / 2 ∧ d 0 0 ^ 2 - d 1 0 ^ 2 = -2 * (d 0 1 ^ 2 - d 1 1 ^ 2) ∧
    d 0 0 * d 1 0 = -2 * (d 0 1 * d 1 1)

def shiftColumns (d : Fin 2 → Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ := fun a m => d a (m + 2)

theorem mul_self_eq_one_of_isSign {e : ℝ} (h : IsSign e) : e * e = 1 := by rcases h with rfl | rfl <;> norm_num

theorem exists_isSign_of_mul_swap {c x0 y0 x1 y1 x2 y2 L L' : ℝ} (hc : 0 < c) (hs : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = c ^ 2)
    (ht : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = c ^ 2) (hxy : x0 * y0 + x1 * y1 + x2 * y2 = 0) (hL : L ≠ 0)
    (E1 : L * x1 = L' * x2) (E2 : L * x2 = L' * x1) (E3 : L * y1 = L' * y2) (E4 : L * y2 = L' * y1) :
    ∃ e, IsSign e ∧ x2 = e * x1 ∧ y2 = e * y1 ∧ (x1 ≠ 0 ∨ y1 ≠ 0) := by
  have nz : x1 ≠ 0 ∨ y1 ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨hx, hy⟩ := hn
    have hx2 : x2 = 0 := by
      have := E2; rw [hx, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left hL
    have hy2 : y2 = 0 := by
      have := E4; rw [hy, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left hL
    subst hx hy hx2 hy2
    have h0 : x0 * y0 = 0 := by linarith
    have : (x0 * y0) ^ 2 = c ^ 2 * c ^ 2 := by nlinarith
    rw [h0] at this
    have : 0 < c ^ 2 * c ^ 2 := by positivity
    linarith
  have hLL : L ^ 2 = L' ^ 2 := by
    rcases nz with h | h
    · have : (L ^ 2 - L' ^ 2) * x1 = 0 := by linear_combination L * E1 + L' * E2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h)
    · have : (L ^ 2 - L' ^ 2) * y1 = 0 := by linear_combination L * E3 + L' * E4
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h)
  have hs' : L' = L ∨ L' = -L := by
    have : (L' - L) * (L' + L) = 0 := by linear_combination -hLL
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hs' with h | h
  · refine ⟨1, Or.inl rfl, ?_, ?_, nz⟩
    · subst h; have := mul_left_cancel₀ hL E2; linarith
    · subst h; have := mul_left_cancel₀ hL E4; linarith
  · refine ⟨-1, Or.inr rfl, ?_, ?_, nz⟩
    · subst h; have : L * x2 = L * (-x1) := by linarith
      have := mul_left_cancel₀ hL this; linarith
    · subst h; have : L * y2 = L * (-y1) := by linarith
      have := mul_left_cancel₀ hL this; linarith

theorem false_of_isSign_mul_first {u0 w₀ u1 w₁ u2 w₂ s t : ℝ} (hs : IsSign s) (ht : IsSign t)
    (h1 : u1 = s * u0) (h1' : w₁ = s * w₀) (h2 : u2 = t * u0) (h2' : w₂ = t * w₀)
    (hsum : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) (hxy : u0 * w₀ + u1 * w₁ + u2 * w₂ = 0)
    (nz : u0 ≠ 0 ∨ w₀ ≠ 0) : False := by
  have ss := mul_self_eq_one_of_isSign hs
  have tt := mul_self_eq_one_of_isSign ht
  subst h1 h1' h2 h2'
  have a1 : u0 * w₀ = 0 := by
    have : u0 * w₀ * (1 + s * s + t * t) = 0 := by linear_combination hxy
    rw [ss, tt] at this; linarith
  have a2 : u0 ^ 2 = w₀ ^ 2 := by
    have : (u0 ^ 2 - w₀ ^ 2) * (1 + s * s + t * t) = 0 := by linear_combination hsum
    rw [ss, tt] at this; linarith
  rcases mul_eq_zero.1 a1 with h | h
  · subst h; rcases nz with h' | h'
    · exact h' rfl
    · exact h' (by nlinarith)
  · subst h; rcases nz with h' | h'
    · exact h' (by nlinarith)
    · exact h' rfl

theorem false_of_isSign_mul_prev {u0 w₀ u1 w₁ u2 w₂ s t : ℝ} (hs : IsSign s) (ht : IsSign t)
    (h1 : u1 = s * u0) (h1' : w₁ = s * w₀) (h2 : u2 = t * u1) (h2' : w₂ = t * w₁)
    (hsum : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) (hxy : u0 * w₀ + u1 * w₁ + u2 * w₂ = 0)
    (nz : u0 ≠ 0 ∨ w₀ ≠ 0) : False := by
  have hts : IsSign (t * s) := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [IsSign]
  rw [h1] at h2; rw [h1'] at h2'
  exact false_of_isSign_mul_first hs hts h1 h1' (by rw [h2]; ring) (by rw [h2']; ring) hsum hxy nz

theorem sq_relations_of_isSign {c x0 y0 x1 y1 x2 y2 e : ℝ} (he : IsSign e) (hs : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = c ^ 2)
    (ht : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = c ^ 2) (hxy : x0 * y0 + x1 * y1 + x2 * y2 = 0)
    (hA : c ^ 2 + (x1 ^ 2 + y1 ^ 2) - (x2 ^ 2 + y2 ^ 2) - (x0 ^ 2 + y0 ^ 2) = 0)
    (h2 : x2 = e * x1) (h2' : y2 = e * y1) :
    x0 ^ 2 + y0 ^ 2 = c ^ 2 ∧ x1 ^ 2 + y1 ^ 2 = c ^ 2 / 2 ∧ x0 ^ 2 - y0 ^ 2 = -2 * (x1 ^ 2 - y1 ^ 2) ∧
      x0 * y0 = -2 * (x1 * y1) := by
  have ee := mul_self_eq_one_of_isSign he
  subst h2 h2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -hA - (x1 ^ 2 + y1 ^ 2) * ee
  · linear_combination (hs + ht + hA) / 2
  · linear_combination hs - ht - (x1 ^ 2 - y1 ^ 2) * ee
  · linear_combination hxy - x1 * y1 * ee

theorem isNormalFormFirstColumn_or_shift {c : ℝ} {d : Fin 2 → Fin 3 → ℝ} (hc : 0 < c) (h0 : ∑ k, d 0 k ^ 2 = c ^ 2)
    (h1 : ∑ k, d 1 k ^ 2 = c ^ 2) (h2 : ∑ k, d 0 k * d 1 k = 0)
    (E : ∀ k a, firstMomentDiagEntry c d k * d a (k + 1) = secondMomentHalfDiagEntry d k * d a (k + 2) ∧
      firstMomentDiagEntry c d k * d a (k + 2) = secondMomentHalfDiagEntry d k * d a (k + 1)) :
    IsNormalFormFirstColumn c d ∨ IsNormalFormFirstColumn c (shiftColumns d) ∨ IsNormalFormFirstColumn c (shiftColumns (shiftColumns d)) := by
  simp only [Fin.sum_univ_three] at h0 h1 h2
  have l0 : firstMomentDiagEntry c d 0 = c ^ 2 + (d 0 0 ^ 2 + d 1 0 ^ 2) - (d 0 1 ^ 2 + d 1 1 ^ 2) - (d 0 2 ^ 2 + d 1 2 ^ 2) := by
    simp [firstMomentDiagEntry, Fin.sum_univ_two]; ring
  have l1 : firstMomentDiagEntry c d 1 = c ^ 2 + (d 0 1 ^ 2 + d 1 1 ^ 2) - (d 0 2 ^ 2 + d 1 2 ^ 2) - (d 0 0 ^ 2 + d 1 0 ^ 2) := by
    simp [firstMomentDiagEntry, Fin.sum_univ_two]; ring
  have l2 : firstMomentDiagEntry c d 2 = c ^ 2 + (d 0 2 ^ 2 + d 1 2 ^ 2) - (d 0 0 ^ 2 + d 1 0 ^ 2) - (d 0 1 ^ 2 + d 1 1 ^ 2) := by
    simp [firstMomentDiagEntry, Fin.sum_univ_two]; ring
  have hsum : firstMomentDiagEntry c d 0 + firstMomentDiagEntry c d 1 + firstMomentDiagEntry c d 2 = c ^ 2 := by rw [l0, l1, l2]; linarith
  have O0 : firstMomentDiagEntry c d 0 ≠ 0 → ∃ e, IsSign e ∧ d 0 2 = e * d 0 1 ∧ d 1 2 = e * d 1 1 ∧ (d 0 1 ≠ 0 ∨ d 1 1 ≠ 0) :=
    fun h => exists_isSign_of_mul_swap hc h0 h1 h2 h (E 0 0).1 (E 0 0).2 (E 0 1).1 (E 0 1).2
  have O1 : firstMomentDiagEntry c d 1 ≠ 0 → ∃ e, IsSign e ∧ d 0 0 = e * d 0 2 ∧ d 1 0 = e * d 1 2 ∧ (d 0 2 ≠ 0 ∨ d 1 2 ≠ 0) :=
    fun h => exists_isSign_of_mul_swap (x0 := d 0 1) (y0 := d 1 1) hc (by linarith) (by linarith) (by linarith) h (E 1 0).1 (E 1 0).2 (E 1 1).1 (E 1 1).2
  have O2 : firstMomentDiagEntry c d 2 ≠ 0 → ∃ e, IsSign e ∧ d 0 1 = e * d 0 0 ∧ d 1 1 = e * d 1 0 ∧ (d 0 0 ≠ 0 ∨ d 1 0 ≠ 0) :=
    fun h => exists_isSign_of_mul_swap (x0 := d 0 2) (y0 := d 1 2) hc (by linarith) (by linarith) (by linarith) h (E 2 0).1 (E 2 0).2 (E 2 1).1 (E 2 1).2
  have hc2 : 0 < c ^ 2 := by positivity
  by_cases z0 : firstMomentDiagEntry c d 0 = 0 <;> by_cases z1 : firstMomentDiagEntry c d 1 = 0 <;> by_cases z2 : firstMomentDiagEntry c d 2 = 0
  · exfalso; linarith
  · right; left
    obtain ⟨e, he, a, b, -⟩ := O2 z2
    show ∃ e : ℝ, IsSign e ∧ d 0 1 = e * d 0 0 ∧ d 1 1 = e * d 1 0 ∧ d 0 2 ^ 2 + d 1 2 ^ 2 = c ^ 2 ∧
      d 0 0 ^ 2 + d 1 0 ^ 2 = c ^ 2 / 2 ∧ d 0 2 ^ 2 - d 1 2 ^ 2 = -2 * (d 0 0 ^ 2 - d 1 0 ^ 2) ∧
      d 0 2 * d 1 2 = -2 * (d 0 0 * d 1 0)
    exact ⟨e, he, a, b, sq_relations_of_isSign (x0 := d 0 2) (y0 := d 1 2) he (by linarith) (by linarith) (by linarith)
      (by rw [← l0]; exact z0) a b⟩
  · right; right
    obtain ⟨e, he, a, b, -⟩ := O1 z1
    show ∃ e : ℝ, IsSign e ∧ d 0 0 = e * d 0 2 ∧ d 1 0 = e * d 1 2 ∧ d 0 1 ^ 2 + d 1 1 ^ 2 = c ^ 2 ∧
      d 0 2 ^ 2 + d 1 2 ^ 2 = c ^ 2 / 2 ∧ d 0 1 ^ 2 - d 1 1 ^ 2 = -2 * (d 0 2 ^ 2 - d 1 2 ^ 2) ∧
      d 0 1 * d 1 1 = -2 * (d 0 2 * d 1 2)
    exact ⟨e, he, a, b, sq_relations_of_isSign (x0 := d 0 1) (y0 := d 1 1) he (by linarith) (by linarith) (by linarith)
      (by rw [← l2]; exact z2) a b⟩
  · exfalso
    obtain ⟨e, he, a, b, nz⟩ := O1 z1
    obtain ⟨e', he', a', b', -⟩ := O2 z2
    exact false_of_isSign_mul_prev he he' a b a' b' (by linarith) (by linarith) nz
  · left
    obtain ⟨e, he, a, b, -⟩ := O0 z0
    exact ⟨e, he, a, b, sq_relations_of_isSign he h0 h1 h2 (by rw [← l1]; exact z1) a b⟩
  · exfalso
    obtain ⟨e, he, a, b, -⟩ := O0 z0
    obtain ⟨e', he', a', b', nz⟩ := O2 z2
    exact false_of_isSign_mul_prev he' he a' b' a b (by linarith) (by linarith) nz
  · exfalso
    obtain ⟨e, he, a, b, nz⟩ := O0 z0
    obtain ⟨e', he', a', b', -⟩ := O1 z1
    exact false_of_isSign_mul_prev he he' a b a' b' (by linarith) (by linarith) nz
  · exfalso
    obtain ⟨e, he, a, b, nz⟩ := O0 z0
    obtain ⟨e', he', a', b', -⟩ := O1 z1
    exact false_of_isSign_mul_prev he he' a b a' b' (by linarith) (by linarith) nz

end FirstRepNormalFormClassification
end MonopoleEquations
