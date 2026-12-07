import MonopoleEquations.ExponentialDecay.ExpWeightedTrigonometricBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma sum_range_nonneg (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) (j : ℕ) : 0 ≤ ∑ i ∈ Finset.range (j + 1), M i :=
  Finset.sum_nonneg fun i _ => hM i

lemma le_sum_range (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) {i j : ℕ} (h : i ≤ j) : M i ≤ ∑ k ∈ Finset.range (j + 1), M k :=
  Finset.single_le_sum (f := M) (fun k _ => hM k) (Finset.mem_range.2 (by omega))

lemma exists_expWeightedDerivBounds_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (hg : ContDiff ℝ ∞ g) (r : ℝ) (C : ℕ → ℝ) :
    ∃ C' : ℕ → ℝ, ∀ (S : Set ℂ) (F : ℂ → X), IsOpen S → ExpWeightedDerivBounds S 0 C F → (∀ w ∈ S, ‖F w‖ ≤ r) →
      ExpWeightedDerivBounds S 0 C' (fun w => g (F w)) := by
  have hb : ∀ i, ∃ M, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : X) r, ‖iteratedFDeriv ℝ i g x‖ ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn
      ((hg.continuous_iteratedFDeriv (natCast_le_top i)).continuousOn)
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  refine ⟨fun j => j ! * (∑ i ∈ Finset.range (j + 1), M i) * powBoundConst C j ^ j, ?_⟩
  intro S F hS hF hr
  refine ⟨hg.comp_contDiffOn hF.contDiffOn, fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sum_range_nonneg M hM0 j)) (pow_nonneg (by linarith [one_le_powBoundConst C j]) j), fun j w hw => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  have key := norm_iteratedFDerivWithin_comp_le (g := g) (f := F) (n := j) (s := S) (t := univ)
    hg.contDiffOn hF.contDiffOn (natCast_le_top j) uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hw
    (C := ∑ i ∈ Finset.range (j + 1), M i) (D := powBoundConst C j) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen j hS hw] at key
    exact key
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    exact (hM i (F w) (mem_closedBall_zero_iff.2 (hr w hw))).trans (le_sum_range M hM0 hi)
  · intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i hS hw]
    have := hF.iteratedFDerivNorm_le i w hw
    rw [zero_mul, Real.exp_zero, mul_one] at this
    exact this.trans (le_powBoundConst_pow C j i h1 h2)

lemma expWeightedDerivBounds_comp_exp (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (S : Set ℂ)
    (hSU : ∀ w ∈ S, Complex.exp w ∈ U) (M : ℕ → ℝ) (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j, ∀ w ∈ S, ‖Complex.exp w‖ ^ j * iteratedFDerivNorm j f (Complex.exp w) ≤ M j) :
    ExpWeightedDerivBounds S 0 (fun j => j ! * (∑ i ∈ Finset.range (j + 1), M i) * expIteratedFDerivBound j ^ j) (fun w => f (Complex.exp w)) := by
  refine ⟨hf.comp contDiff_complex_exp.contDiffOn hSU, fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sum_range_nonneg M hM0 j)) (pow_nonneg (by unfold expIteratedFDerivBound; linarith [one_le_powBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.exp 0‖) j]) j),
    fun j w hw => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  exact norm_iteratedFDeriv_comp_exp_le f U hU hf j _ w (hSU w hw) fun i hi => (hM i w hw).trans (le_sum_range M hM0 hi)

lemma exists_iteratedFDerivNorm_le_of_eq_zero_outside_ball {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℂ → X) (hg : ContDiff ℝ ∞ g)
    (r : ℝ) (h0 : ∀ z : ℂ, r ≤ ‖z‖ → g z = 0) : ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ j z, iteratedFDerivNorm j g z ≤ M j := by
  have hb : ∀ i, ∃ M, 0 ≤ M ∧ ∀ z, iteratedFDerivNorm i g z ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      ((hg.continuous_iteratedFDeriv (natCast_le_top i)).continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ r
    · exact (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · have hO : IsOpen {x : ℂ | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have he : g =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (hO.mem_nhds (lt_of_not_ge hz)) fun x hx => h0 x (le_of_lt hx)
      simp only [iteratedFDerivNorm]
      rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
      rcases i with _ | i
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]; simp
  choose M hM0 hM using hb
  exact ⟨M, hM0, hM⟩

end LogStripDerivativeBounds
end MonopoleEquations
