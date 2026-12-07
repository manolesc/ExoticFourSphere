import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace LinearCombinationDerivBounds
open PlanarFieldEquations

theorem exists_norm_iteratedFDeriv_le_of_eq_zero_of_le_norm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiff ℝ ∞ f) {R : ℝ} (hs : ∀ z, R ≤ ‖z‖ → f z = 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
    intro z hz
    by_contra h
    apply hz
    apply hs
    simp only [mem_closedBall, dist_zero_right, not_le] at h
    exact h.le
  have one : ∀ i : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B := fun i =>
    (hf.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  induction k with
  | zero =>
    obtain ⟨B, hB⟩ := one 0
    refine ⟨|B|, abs_nonneg _, fun i hi x => ?_⟩
    obtain rfl : i = 0 := by omega
    exact (hB x).trans (le_abs_self _)
  | succ k ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    obtain ⟨B', hB'⟩ := one (k + 1)
    refine ⟨B + |B'|, add_nonneg hB0 (abs_nonneg _), fun i hi x => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact (hB i (by omega) x).trans (le_add_of_nonneg_right (abs_nonneg _))
    · obtain rfl : i = k + 1 := by omega
      exact (hB' x).trans ((le_abs_self _).trans (le_add_of_nonneg_left hB0))

theorem exists_norm_iteratedFDeriv_linearCombination_le {R₁ R₂ α : ℝ} {N : ℕ} {e : Fin N → ℂ → BoundedPolynomialMap} (h : ∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (l : RealCoordinateSpace N), ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (linearCombination l e) x‖ ≤ ‖l‖ * S := by
  choose B hB0 hB using fun j => exists_norm_iteratedFDeriv_le_of_eq_zero_of_le_norm (h j).contDiff (R := R₂) (fun z hz => (h j).eq_zero_of_norm_le_or_ge z (Or.inr hz)) k
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB0 j, fun l i hi x => ?_⟩
  have hsm : ∀ j, ContDiff ℝ ∞ (fun z => l j • e j z) := fun j => (h j).contDiff.const_smul (l j)
  have hcomb : linearCombination l e = fun z => ∑ j, l j • e j z := rfl
  rw [hcomb, iteratedFDeriv_fun_sum_apply (fun j _ => ((hsm j).of_le (by exact_mod_cast le_top)).contDiffAt)]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have : iteratedFDeriv ℝ i (fun z => l j • e j z) x = l j • iteratedFDeriv ℝ i (e j) x :=
    iteratedFDeriv_const_smul_apply' (((h j).contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
  rw [this, norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le l j) (hB j i hi x) (norm_nonneg _) (norm_nonneg _)

theorem exists_norm_eval_le_mul_norm (U₀ : ℝ) : ∃ C : ℝ, ∀ (q : BoundedPolynomialMap) (v : MatterSpace), ‖v‖ ≤ U₀ → ‖q.eval v‖ ≤ C * ‖q‖ := by
  refine ⟨∑ d : Fin 6, |U₀| ^ (d : ℕ), fun q v hv => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hv' : ‖v‖ ≤ |U₀| := hv.trans (le_abs_self _)
  calc ‖q d fun _ => v‖ ≤ ‖q d‖ * ∏ _i : Fin d, ‖v‖ := (q d).le_opNorm _
    _ = ‖q d‖ * ‖v‖ ^ (d : ℕ) := by simp
    _ ≤ ‖q‖ * |U₀| ^ (d : ℕ) :=
        mul_le_mul (norm_le_pi_norm q d) (pow_le_pow_left₀ (norm_nonneg _) hv' _) (by positivity)
          (norm_nonneg _)
    _ = |U₀| ^ (d : ℕ) * ‖q‖ := mul_comm _ _

end LinearCombinationDerivBounds

open PlanarFieldEquations LinearCombinationDerivBounds in
theorem perturbationCombinationSmallness : PerturbationCombinationSmallness := by
  intro R₁ R₂ α N e h
  refine ⟨fun b hb k => ?_, fun k => ?_, exists_norm_eval_le_mul_norm⟩
  · obtain ⟨S, hS0, hS⟩ := exists_norm_iteratedFDeriv_linearCombination_le h k
    refine ⟨b / (S + 1), by positivity, fun l hl i hi x _ => (hS l i hi x).trans ?_⟩
    have h1 : ‖l‖ * (S + 1) ≤ b := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < S + 1)).1 hl
      exact this.le
    nlinarith [norm_nonneg l]
  · obtain ⟨S, hS0, hS⟩ := exists_norm_iteratedFDeriv_linearCombination_le h k
    refine ⟨S, fun l hl i hi x _ => (hS l i hi x).trans ?_⟩
    nlinarith [norm_nonneg l]

instance instFactPerturbationCombinationSmallness : Fact PerturbationCombinationSmallness := ⟨perturbationCombinationSmallness⟩

end MonopoleEquations
