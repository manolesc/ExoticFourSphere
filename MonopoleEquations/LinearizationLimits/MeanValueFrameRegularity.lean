import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SubsolutionSupBound

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))

theorem contDiffOn_fderiv_right (hU : IsOpen U) {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => F (z.1, y)) z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have hF : ContDiffAt ℝ ∞ F (t, x) := h.contDiffAt hS
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.fderiv (f := fun (z : ℝ × RealFourSpace) y => F (z.1, y)) (g := Prod.snd) ?_ contDiffAt_snd
    top_add_one_le_top
  have hg : ContDiff ℝ ∞ (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := by fun_prop
  exact hF.comp (x := ((t, x), x)) hg.contDiffAt

theorem exists_bound_of_continuousOn_prod_compact {f : ℝ × RealFourSpace → A} (hf : ContinuousOn f (univ ×ˢ U)) {L : Set RealFourSpace} (hL : IsCompact L)
    (hLU : L ⊆ U) : ∃ K : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ L, ‖f (t, x)‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn
    (hf.mono (prod_mono (subset_univ _) hLU))
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

variable {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible)
include he

theorem contDiffOn_basisVector (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (univ ×ˢ U) :=
  he.clm_apply contDiffOn_const

include hU hinv in
theorem contDiffOn_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  obtain ⟨M, hM⟩ := hinv t x hx
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e t x) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp (t, x) (he.contDiffAt hS)).contDiffWithinAt

include hU hinv in
theorem contDiffOn_structureCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (univ ×ˢ U) := by
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      VectorField.lieBracket ℝ ((e z.1).basisVector i) ((e z.1).basisVector j) z.2) (univ ×ˢ U) :=
    ((contDiffOn_fderiv_right hU (contDiffOn_basisVector he j)).clm_apply (contDiffOn_basisVector he i)).sub
      ((contDiffOn_fderiv_right hU (contDiffOn_basisVector he i)).clm_apply (contDiffOn_basisVector he j))
  exact ((contDiffOn_piLp 2).mp ((contDiffOn_coframe hU he hinv).clm_apply hb)) k

include hU hinv in
theorem contDiffOn_connectionCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) (univ ×ˢ U) :=
  (((contDiffOn_structureCoeff hU he hinv i j k).sub (contDiffOn_structureCoeff hU he hinv i k j)).sub (contDiffOn_structureCoeff hU he hinv j k i)).div_const 2

include hU hinv in
theorem exists_bound_coframe_iteratedFDeriv_connectionCoeff {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ L, ‖(e t).coframe x‖ ≤ K ∧
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (e t) x‖ ≤ K) ∧ ∀ i k, |(e t).connectionCoeff i i k x| ≤ K := by
  have hco := exists_bound_of_continuousOn_prod_compact (contDiffOn_coframe hU he hinv).continuousOn hL hLU
  have h0 := exists_bound_of_continuousOn_prod_compact he.continuousOn hL hLU
  have h1 := exists_bound_of_continuousOn_prod_compact (contDiffOn_fderiv_right hU he).continuousOn hL hLU
  have h2 := exists_bound_of_continuousOn_prod_compact (contDiffOn_fderiv_right hU (contDiffOn_fderiv_right hU he)).continuousOn hL hLU
  have hl : ∀ i k : Fin 4, ∃ K : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ L,
      ‖(fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i i k z.2) (t, x)‖ ≤ K :=
    fun i k => exists_bound_of_continuousOn_prod_compact (contDiffOn_connectionCoeff hU he hinv i i k).continuousOn hL hLU
  obtain ⟨Kc, hKc⟩ := hco
  obtain ⟨K0, hK0⟩ := h0
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  choose Kl hKl using hl
  set Ks := ∑ i, ∑ k, |Kl i k| with hKs
  have hKsl : ∀ i k, Kl i k ≤ Ks := fun i k => by
    have a1 : Kl i k ≤ |Kl i k| := le_abs_self _
    have a2 : |Kl i k| ≤ ∑ k', |Kl i k'| :=
      Finset.single_le_sum (f := fun k' => |Kl i k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have a3 : ∑ k', |Kl i k'| ≤ Ks :=
      Finset.single_le_sum (f := fun i' => ∑ k', |Kl i' k'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hKs0 : 0 ≤ Ks := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|Kc| + |K0| + |K1| + |K2| + Ks + 1, by positivity, fun t ht x hx => ⟨?_, ?_, ?_⟩⟩
  · have := hKc t ht x hx
    have := le_abs_self Kc
    linarith [abs_nonneg K0, abs_nonneg K1, abs_nonneg K2]
  · intro j hj
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      have := hK0 t ht x hx
      have := le_abs_self K0
      linarith [abs_nonneg Kc, abs_nonneg K1, abs_nonneg K2]
    · rw [norm_iteratedFDeriv_one]
      have := hK1 t ht x hx
      have := le_abs_self K1
      linarith [abs_nonneg Kc, abs_nonneg K0, abs_nonneg K2]
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have := hK2 t ht x hx
      have := le_abs_self K2
      linarith [abs_nonneg Kc, abs_nonneg K0, abs_nonneg K1]
  · intro i k
    have := hKl i k t ht x hx
    rw [Real.norm_eq_abs] at this
    have := hKsl i k
    linarith [abs_nonneg Kc, abs_nonneg K0, abs_nonneg K1, abs_nonneg K2]

end SubsolutionSupBound
end MonopoleEquations
