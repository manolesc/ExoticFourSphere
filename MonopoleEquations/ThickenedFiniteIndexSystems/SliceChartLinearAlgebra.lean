import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
noncomputable section
namespace MonopoleEquations
namespace SliceChartConstruction
open ContinuousLinearMap

variable {X Y L L' R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L']
  [NormedSpace ℝ L'] [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem injective_of_isInvertible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : T.IsInvertible) : Function.Injective T := by
  obtain ⟨e, rfl⟩ := hT; exact e.injective

theorem surjective_of_isInvertible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : T.IsInvertible) : Function.Surjective T := by
  obtain ⟨e, rfl⟩ := hT; exact e.surjective

theorem exists_eq_apply_of_apply_eq_zero {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    (hr : (v.coprod d).range = A.ker) (hv : D ∘L v = 0) (hlap : (D ∘L d).IsInvertible)
    (h : X) (hA : A h = 0) (hD : D h = 0) : ∃ a, h = v a := by
  have hm : h ∈ (v.coprod d).range := by rw [hr]; exact hA
  obtain ⟨⟨a, ξ⟩, hax⟩ := hm
  change (v.coprod d : R × L →L[ℝ] X) (a, ξ) = h at hax
  rw [coprod_apply] at hax
  have h1 : (D ∘L d) ξ = 0 := by
    have := congrArg D hax
    rw [map_add, hD] at this
    have h2 : D (v a) = 0 := by
      have := congrArg (fun f : R →L[ℝ] L' => f a) hv; simpa using this
    rw [h2, zero_add] at this; simpa using this
  have hξ : ξ = 0 := injective_of_isInvertible hlap (by rw [h1, map_zero])
  exact ⟨a, by rw [← hax, hξ, map_zero, add_zero]⟩

theorem apply_left_eq_zero_of_range_coprod_eq_ker {A : X →L[ℝ] Y} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    (hr : (v.coprod d).range = A.ker) (a : R) : A (v a) = 0 := by
  have : v a ∈ (v.coprod d).range := ⟨(a, 0), by simp⟩
  rw [hr] at this; exact this

theorem apply_right_eq_zero_of_range_coprod_eq_ker {A : X →L[ℝ] Y} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    (hr : (v.coprod d).range = A.ker) (ξ : L) : A (d ξ) = 0 := by
  have : d ξ ∈ (v.coprod d).range := ⟨(0, ξ), by simp⟩
  rw [hr] at this; exact this

theorem exists_eq_and_eq_of_range_coprod_eq_ker {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    (hA : Function.Surjective A) (hr : (v.coprod d).range = A.ker)
    (hlap : (D ∘L d).IsInvertible) (y : Y) (l : L') : ∃ h, A h = y ∧ D h = l := by
  obtain ⟨h₁, hh₁⟩ := hA y
  obtain ⟨ξ, hξ⟩ := surjective_of_isInvertible hlap (l - D h₁)
  refine ⟨h₁ + d ξ, ?_, ?_⟩
  · rw [map_add, apply_right_eq_zero_of_range_coprod_eq_ker hr, add_zero, hh₁]
  · rw [map_add]; simp only [comp_apply] at hξ; rw [hξ]; abel

theorem eq_zero_of_range_coprod_eq_ker {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    {P : X →L[ℝ] R} (hr : (v.coprod d).range = A.ker) (hv : D ∘L v = 0)
    (hlap : (D ∘L d).IsInvertible) (hP : P ∘L v = 1) (h : X) (hA : A h = 0) (hD : D h = 0)
    (hPh : P h = 0) : h = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_apply_of_apply_eq_zero hr hv hlap h hA hD
  have : P (v a) = a := by
    have := congrArg (fun f : R →L[ℝ] R => f a) hP; simpa using this
  rw [this] at hPh; rw [hPh, map_zero]

theorem exists_eq_and_eq_and_eq_of_range_coprod_eq_ker {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {d : L →L[ℝ] X} {v : R →L[ℝ] X}
    {P : X →L[ℝ] R} (hA : Function.Surjective A) (hr : (v.coprod d).range = A.ker)
    (hv : D ∘L v = 0) (hlap : (D ∘L d).IsInvertible) (hP : P ∘L v = 1) (y : Y) (l : L') (p : R) :
    ∃ h, A h = y ∧ D h = l ∧ P h = p := by
  obtain ⟨h₁, h1A, h1D⟩ := exists_eq_and_eq_of_range_coprod_eq_ker hA hr hlap y l
  have hPv : ∀ a, P (v a) = a := fun a => by
    have := congrArg (fun f : R →L[ℝ] R => f a) hP; simpa using this
  have hDv : ∀ a, D (v a) = 0 := fun a => by
    have := congrArg (fun f : R →L[ℝ] L' => f a) hv; simpa using this
  refine ⟨h₁ + v (p - P h₁), ?_, ?_, ?_⟩
  · rw [map_add, apply_left_eq_zero_of_range_coprod_eq_ker hr, add_zero, h1A]
  · rw [map_add, hDv, add_zero, h1D]
  · rw [map_add, hPv]; abel

theorem injective_coprod_and_range_eq_ker {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {d : L →L[ℝ] X} {w : R →L[ℝ] X}
    {P : X →L[ℝ] R} (hAw : A ∘L w = 0) (hDw : D ∘L w = 0) (hPw : P ∘L w = 1) (hAd : A ∘L d = 0)
    (hlap : (D ∘L d).IsInvertible)
    (hi : ∀ h, A h = 0 → D h = 0 → P h = 0 → h = 0) :
    Function.Injective (w.coprod d) ∧ (w.coprod d).range = A.ker := by
  have hPv : ∀ a, P (w a) = a := fun a => by
    have := congrArg (fun f : R →L[ℝ] R => f a) hPw; simpa using this
  have hDv : ∀ a, D (w a) = 0 := fun a => by
    have := congrArg (fun f : R →L[ℝ] L' => f a) hDw; simpa using this
  have hAv : ∀ a, A (w a) = 0 := fun a => by
    have := congrArg (fun f : R →L[ℝ] Y => f a) hAw; simpa using this
  have hAd' : ∀ ξ, A (d ξ) = 0 := fun ξ => by
    have := congrArg (fun f : L →L[ℝ] Y => f ξ) hAd; simpa using this
  obtain ⟨e, he⟩ := hlap
  have hDd : ∀ ξ, D (d ξ) = e ξ := fun ξ => by
    have := congrArg (fun f : L →L[ℝ] L' => f ξ) he; simpa using this.symm
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ξ⟩ hx
    rw [coprod_apply] at hx
    have h1 : e ξ = 0 := by
      have := congrArg D hx; rw [map_add, hDv, zero_add, hDd, map_zero] at this; exact this
    have hξ : ξ = 0 := by simpa using h1
    subst hξ
    rw [map_zero, add_zero] at hx
    have : a = 0 := by rw [← hPv a, hx, map_zero]
    simp [this]
  · ext h
    constructor
    · rintro ⟨⟨a, ξ⟩, rfl⟩
      change A ((w.coprod d : R × L →L[ℝ] X) (a, ξ)) = 0
      simp [hAv, hAd']
    · intro hA
      change A h = 0 at hA
      obtain ⟨ξ, hξ⟩ := e.surjective (D h)
      set h' := h - d ξ
      have h'D : D h' = 0 := by simp only [h', map_sub, hDd, hξ, sub_self]
      have h'A : A h' = 0 := by simp only [h', map_sub, hA, hAd', sub_self]
      have : h' - w (P h') = 0 := hi _ (by rw [map_sub, h'A, hAv, sub_self])
        (by rw [map_sub, h'D, hDv, sub_self]) (by rw [map_sub, hPv, sub_self])
      refine ⟨(P h', ξ), ?_⟩
      change (w.coprod d : R × L →L[ℝ] X) (P h', ξ) = h
      rw [coprod_apply]
      have e1 : h' = w (P h') := sub_eq_zero.mp this
      rw [← e1]; simp [h']

theorem eq_of_comp_eq_zero_of_comp_eq_one {A : X →L[ℝ] Y} {D : X →L[ℝ] L'} {w v : R →L[ℝ] X} {P : X →L[ℝ] R}
    (hAw : A ∘L w = 0) (hDw : D ∘L w = 0) (hPw : P ∘L w = 1) (hAv : A ∘L v = 0)
    (hDv : D ∘L v = 0) (hPv : P ∘L v = 1)
    (hi : ∀ h, A h = 0 → D h = 0 → P h = 0 → h = 0) : w = v := by
  ext1 a
  have e1 := congrArg (fun f : R →L[ℝ] Y => f a) (hAw.trans hAv.symm)
  have e2 := congrArg (fun f : R →L[ℝ] L' => f a) (hDw.trans hDv.symm)
  have e3 := congrArg (fun f : R →L[ℝ] R => f a) (hPw.trans hPv.symm)
  simp only [comp_apply] at e1 e2 e3
  exact sub_eq_zero.mp (hi _ (by rw [map_sub, e1, sub_self]) (by rw [map_sub, e2, sub_self])
    (by rw [map_sub, e3, sub_self]))

end SliceChartConstruction
end MonopoleEquations
