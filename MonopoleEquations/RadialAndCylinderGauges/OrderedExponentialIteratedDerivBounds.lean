import MonopoleEquations.RadialAndCylinderGauges.LeftRayIntegral
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormOneClass R]

noncomputable def orderedExponentialTerm (A : ℂ → R) : ℕ → ℂ → R
  | 0 => fun _ => 1
  | n + 1 => leftRayIntegral (fun w => orderedExponentialTerm A n w * A w)

def oneAddAbsSum (K : ℕ → ℝ) (i : ℕ) : ℝ := 1 + ∑ l ∈ Finset.range (i + 1), |K l|
def scaledBound (ε : ℝ) (K : ℕ → ℝ) (i : ℕ) : ℝ := 2 ^ i * oneAddAbsSum K i / ε

lemma oneAddAbsSum_nonneg (K : ℕ → ℝ) (i : ℕ) : 0 ≤ oneAddAbsSum K i := by
  unfold oneAddAbsSum; positivity

lemma abs_le_oneAddAbsSum (K : ℕ → ℝ) {l i : ℕ} (h : l ≤ i) : |K l| ≤ oneAddAbsSum K i := by
  unfold oneAddAbsSum
  have : |K l| ≤ ∑ m ∈ Finset.range (i + 1), |K m| :=
    Finset.single_le_sum (f := fun m => |K m|) (fun m _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith

lemma oneAddAbsSum_mono (K : ℕ → ℝ) {l i : ℕ} (h : l ≤ i) : oneAddAbsSum K l ≤ oneAddAbsSum K i := by
  unfold oneAddAbsSum
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => |K m|)
    (Finset.range_subset_range.2 (by omega : l + 1 ≤ i + 1)) (fun m _ _ => abs_nonneg _)
  linarith

lemma scaledBound_nonneg {ε : ℝ} (hε : 0 < ε) (K : ℕ → ℝ) (i : ℕ) : 0 ≤ scaledBound ε K i := by
  unfold scaledBound; have := oneAddAbsSum_nonneg K i; positivity

lemma scaledBound_mono {ε : ℝ} (hε : 0 < ε) (K : ℕ → ℝ) {l i : ℕ} (h : l ≤ i) : scaledBound ε K l ≤ scaledBound ε K i := by
  unfold scaledBound
  apply div_le_div_of_nonneg_right _ hε.le
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h) (oneAddAbsSum_mono K h) (oneAddAbsSum_nonneg K l) (by positivity)

lemma norm_iteratedFDeriv_const_one_le (i : ℕ) (x : ℂ) : ‖iteratedFDeriv ℝ i (fun _ : ℂ => (1 : R)) x‖ ≤ 1 := by
  cases i with
  | zero => simp
  | succ i => rw [iteratedFDeriv_const_of_ne (by omega)]; simp

variable {U : Set ℂ} {ε : ℝ} {A : ℂ → R} {K : ℕ → ℝ}

lemma norm_iteratedFDeriv_orderedExponentialTerm_mul_le (hU : IsOpen U) (hε : 0 < ε) (hA : ContDiffOn ℝ ∞ A U)
    (hK : ∀ j, ∀ x ∈ U, ‖iteratedFDeriv ℝ j A x‖ ≤ K j * Real.exp (ε * x.re)) {n : ℕ} {P : ℂ → R}
    (hP : ContDiffOn ℝ ∞ P U)
    (hPb : ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i P x‖ ≤
      scaledBound ε K i ^ n / (n.factorial : ℝ) * Real.exp ((n : ℝ) * ε * x.re)) :
    ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (fun w => P w * A w) x‖ ≤
      (2 ^ i * oneAddAbsSum K i * (scaledBound ε K i ^ n / (n.factorial : ℝ))) * Real.exp (((n + 1 : ℕ) : ℝ) * ε * x.re) := by
  intro i x hx
  have hprod := norm_iteratedFDerivWithin_mul_le hP hA hU.uniqueDiffOn hx (n := i)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hprod
  have hPn : 0 ≤ scaledBound ε K i ^ n / (n.factorial : ℝ) * Real.exp ((n : ℝ) * ε * x.re) := by
    have := scaledBound_nonneg hε K i; positivity
  refine hprod.trans ?_
  calc ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l P x‖ *
        ‖iteratedFDeriv ℝ (i - l) A x‖
      ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
          (scaledBound ε K i ^ n / (n.factorial : ℝ) * Real.exp ((n : ℝ) * ε * x.re)) *
          (oneAddAbsSum K i * Real.exp (ε * x.re)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        have h1 : ‖iteratedFDeriv ℝ l P x‖ ≤
            scaledBound ε K i ^ n / (n.factorial : ℝ) * Real.exp ((n : ℝ) * ε * x.re) := by
          refine (hPb l x hx).trans ?_
          gcongr
          · exact scaledBound_nonneg hε K l
          · exact scaledBound_mono hε K hl'
        have h2 : ‖iteratedFDeriv ℝ (i - l) A x‖ ≤ oneAddAbsSum K i * Real.exp (ε * x.re) := by
          refine (hK (i - l) x hx).trans ?_
          gcongr
          exact (le_abs_self _).trans (abs_le_oneAddAbsSum K (by omega))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hPn)
    _ = (2 ^ i * oneAddAbsSum K i * (scaledBound ε K i ^ n / (n.factorial : ℝ))) *
          Real.exp (((n + 1 : ℕ) : ℝ) * ε * x.re) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        rw [show ((n + 1 : ℕ) : ℝ) * ε * x.re = (n : ℝ) * ε * x.re + ε * x.re by push_cast; ring,
          Real.exp_add]
        push_cast; ring

theorem contDiffOn_orderedExponentialTerm_and_norm_le (hU : IsOpen U) (hL : IsClosedUnderLeftTranslation U) (hε : 0 < ε) (hA : ContDiffOn ℝ ∞ A U)
    (hK : ∀ j, ∀ x ∈ U, ‖iteratedFDeriv ℝ j A x‖ ≤ K j * Real.exp (ε * x.re)) (n : ℕ) :
    ContDiffOn ℝ ∞ (orderedExponentialTerm A n) U ∧ ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (orderedExponentialTerm A n) x‖ ≤
      scaledBound ε K i ^ n / (n.factorial : ℝ) * Real.exp ((n : ℝ) * ε * x.re) := by
  induction n with
  | zero =>
    refine ⟨contDiffOn_const, fun i x _ => ?_⟩
    show ‖iteratedFDeriv ℝ i (fun _ : ℂ => (1:R)) x‖ ≤
      scaledBound ε K i ^ 0 / ((0:ℕ).factorial : ℝ) * Real.exp (((0:ℕ):ℝ) * ε * x.re)
    simpa using norm_iteratedFDeriv_const_one_le (R := R) i x
  | succ n ih =>
    have hf : ContDiffOn ℝ ∞ (fun w => orderedExponentialTerm A n w * A w) U := ih.1.mul hA
    have hκ : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * ε := by positivity
    have hb := norm_iteratedFDeriv_orderedExponentialTerm_mul_le hU hε hA hK ih.1 ih.2
    have hm := fun j => contDiffOn_leftRayIntegral_and_norm_le j (fun w => orderedExponentialTerm A n w * A w)
      (fun i => 2 ^ i * oneAddAbsSum K i * (scaledBound ε K i ^ n / (n.factorial : ℝ))) hU hL hκ hf hb
    refine ⟨contDiffOn_infty.2 fun j => (hm j).1, fun i x hx => ?_⟩
    refine ((hm i).2 x hx).trans (le_of_eq ?_)
    unfold scaledBound
    rw [Nat.factorial_succ, pow_succ]
    generalize (2 ^ i * oneAddAbsSum K i / ε) ^ n = y
    have hε0 : ε ≠ 0 := hε.ne'
    push_cast
    field_simp

end LeftRayOrderedExponential
end MonopoleEquations
