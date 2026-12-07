import Mathlib
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffModelSolution

theorem exists_bound_iteratedFDeriv_le_of_forall {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {P : E → Prop} (h : ∀ i : ℕ, ∃ C, ∀ x, P x → ‖iteratedFDeriv ℝ i f x‖ ≤ C) (n : ℕ) :
    ∃ C, ∀ x, P x → ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := h 0
    exact ⟨C, fun x hx i hi => by rw [Nat.le_zero.mp hi]; exact hC x hx⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := h (n + 1)
    refine ⟨max C C', fun x hx i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h1 | h1
    · exact (hC x hx i (Nat.lt_succ_iff.mp h1)).trans (le_max_left _ _)
    · rw [h1]; exact (hC' x hx).trans (le_max_right _ _)

theorem exists_bound_iteratedFDeriv_of_eventuallyConst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K)
    (hc : ∀ x ∉ K, ∃ c : F, f =ᶠ[𝓝 x] fun _ => c) (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) (n : ℕ) :
    ∃ C, ∀ x, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have h1 : ∀ i : ℕ, ∃ C, ∀ x, True → ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    intro i
    have hcont : Continuous (iteratedFDeriv ℝ i f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max (max C M) 0, fun x _ => ?_⟩
    by_cases hx : x ∈ K
    · exact (hC x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · obtain ⟨c, hc⟩ := hc x hx
      have := (hc.iteratedFDeriv ℝ i).eq_of_nhds
      rw [this]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        rw [norm_iteratedFDeriv_zero]
        have : f x = c := hc.eq_of_nhds
        rw [← this]; exact (hM x).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [iteratedFDeriv_const_of_ne (by omega)]
        simp only [Pi.zero_apply, norm_zero]
        exact le_max_right _ _
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_le_of_forall h1 n
  exact ⟨C, fun x i hi => hC x trivial i hi⟩

theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)

theorem exists_bound_iteratedFDeriv_smoothTransition (n : ℕ) : ∃ C, ∀ x, ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.smoothTransition x‖ ≤ C := by
  refine exists_bound_iteratedFDeriv_of_eventuallyConst contDiff_smoothTransition (K := Icc (-1) 2) isCompact_Icc ?_ 1 ?_ n
  · intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · refine ⟨0, ?_⟩
      filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with t ht
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    · refine ⟨1, ?_⟩
      filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with t ht
      exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x

theorem sum_choose_mul_le_two_pow_mul (n : ℕ) (a b : ℕ → ℝ) (A B : ℝ) (ha : ∀ i ≤ n, 0 ≤ a i ∧ a i ≤ A)
    (hb : ∀ i ≤ n, 0 ≤ b i ∧ b i ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 2 ^ n * A * B := by
  have hA : 0 ≤ A := (ha 0 (Nat.zero_le _)).1.trans (ha 0 (Nat.zero_le _)).2
  have hB : 0 ≤ B := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := ha i hi'
        have h2 := hb (n - i) (Nat.sub_le _ _)
        have hc : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        calc (n.choose i : ℝ) * a i * b (n - i) ≤ (n.choose i : ℝ) * A * b (n - i) := by
              apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1.2 hc) h2.1
          _ ≤ (n.choose i : ℝ) * A * B := mul_le_mul_of_nonneg_left h2.2 (mul_nonneg hc hA)
    _ = 2 ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n

theorem contDiff_complex_norm_sq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ

theorem norm_iteratedFDeriv_id_le (z : ℂ) (i : ℕ) : ‖iteratedFDeriv ℝ i (fun x : ℂ => x) z‖ ≤ if i = 0 then ‖z‖ else if i = 1 then 1 else 0 := by
  match i with
  | 0 => simp
  | 1 =>
    simp only [norm_iteratedFDeriv_one, one_ne_zero, if_false, if_true]
    rw [fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le
  | i + 2 =>
    simp only [show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega, if_false]
    have hf : (fderiv ℝ fun x : ℂ => x) = fun _ => ContinuousLinearMap.id ℝ ℂ := by funext x; simp
    rw [show i + 2 = (i + 1) + 1 by rfl, ← norm_iteratedFDeriv_fderiv, hf,
      iteratedFDeriv_const_of_ne (by omega)]
    simp

theorem norm_sq_eq_innerSL : (fun z : ℂ => ‖z‖ ^ 2) = fun z => innerSL ℝ z z := by
  funext z; rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

theorem norm_iteratedFDeriv_norm_sq_le (z : ℂ) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun z : ℂ => ‖z‖ ^ 2) z‖ ≤ if i = 1 then 2 * ‖z‖ else if i = 2 then 2 else 0 := by
  rw [norm_sq_eq_innerSL]
  have h := (innerSL ℝ (E := ℂ)).norm_iteratedFDeriv_le_of_bilinear (f := fun x : ℂ => x) (g := fun x : ℂ => x)
    (N := ∞) contDiff_id contDiff_id z (n := i) (by exact_mod_cast le_top)
  refine h.trans ?_
  have hB := norm_innerSL_le (𝕜 := ℝ) (E := ℂ)
  have hs : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun x : ℂ => x) z‖ *
      ‖iteratedFDeriv ℝ (i - j) (fun x : ℂ => x) z‖ ≤ if i = 1 then 2 * ‖z‖ else if i = 2 then 2 else 0 := by
    have hj := norm_iteratedFDeriv_id_le z
    rcases i with _ | _ | _ | i
    · omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_true]
      have a0 := hj 0; have a1 := hj 1
      simp only [if_true, one_ne_zero, if_false] at a0 a1
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, zero_add,
        Nat.sub_zero, Nat.sub_self]
      nlinarith [norm_nonneg (iteratedFDeriv ℝ 0 (fun x : ℂ => x) z),
        norm_nonneg (iteratedFDeriv ℝ 1 (fun x : ℂ => x) z), norm_nonneg z]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, show (1 + 1 = 1) = False by decide,
        if_false, if_true]
      have a0 := hj 0; have a1 := hj 1; have a2 := hj 2
      simp only [if_true, one_ne_zero, if_false, show (2 = 0) = False by decide,
        show (2 = 1) = False by decide] at a0 a1 a2
      have e2 : ‖iteratedFDeriv ℝ 2 (fun x : ℂ => x) z‖ = 0 := le_antisymm a2 (norm_nonneg _)
      simp only [show 0 + 1 + 1 = 2 by rfl, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, e2,
        Nat.choose_self, Nat.choose_zero_right]
      norm_num
      nlinarith [norm_nonneg (iteratedFDeriv ℝ 1 (fun x : ℂ => x) z)]
    · simp only [show (i + 1 + 1 + 1 = 1) = False by simp, show (i + 1 + 1 + 1 = 2) = False by simp,
        if_false]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j hj'
      have hjle : j ≤ i + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      by_cases h2 : 2 ≤ j
      · have := hj j
        simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, if_false] at this
        rw [le_antisymm this (norm_nonneg _)]; ring
      · have := hj (i + 1 + 1 + 1 - j)
        simp only [show i + 1 + 1 + 1 - j ≠ 0 by omega, show i + 1 + 1 + 1 - j ≠ 1 by omega, if_false] at this
        rw [le_antisymm this (norm_nonneg _)]; ring
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun x : ℂ => x) z‖ *
      ‖iteratedFDeriv ℝ (i - j) (fun x : ℂ => x) z‖ := by positivity
  calc ‖innerSL ℝ (E := ℂ)‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hB hs0
    _ ≤ _ := by rw [one_mul]; exact hs

def radialCutoff (ρ : ℝ) (z : ℂ) : ℝ := 1 - Real.smoothTransition ((‖z‖ ^ 2 - (ρ + 1 / 4) ^ 2) / (ρ + 1 / 2))

def radialCutoffArg (ρ : ℝ) (z : ℂ) : ℝ := (‖z‖ ^ 2 - (ρ + 1 / 4) ^ 2) / (ρ + 1 / 2)

theorem contDiff_radialCutoffArg (ρ : ℝ) : ContDiff ℝ ∞ (radialCutoffArg ρ) := (contDiff_complex_norm_sq.sub contDiff_const).div_const _

theorem contDiff_radialCutoff (ρ : ℝ) : ContDiff ℝ ∞ (radialCutoff ρ) := contDiff_const.sub (contDiff_smoothTransition.comp (contDiff_radialCutoffArg ρ))

theorem radialCutoff_eq_one {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ‖z‖ ≤ ρ + 1 / 4) : radialCutoff ρ z = 1 := by
  unfold radialCutoff
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  nlinarith [norm_nonneg z]

theorem radialCutoff_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ρ + 3 / 4 ≤ ‖z‖) : radialCutoff ρ z = 0 := by
  unfold radialCutoff
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

theorem radialCutoff_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ radialCutoff ρ z := by
  unfold radialCutoff; linarith [Real.smoothTransition.le_one ((‖z‖ ^ 2 - (ρ + 1 / 4) ^ 2) / (ρ + 1 / 2))]

theorem radialCutoff_le_one (ρ : ℝ) (z : ℂ) : radialCutoff ρ z ≤ 1 := by
  unfold radialCutoff; linarith [Real.smoothTransition.nonneg ((‖z‖ ^ 2 - (ρ + 1 / 4) ^ 2) / (ρ + 1 / 2))]

theorem radialCutoff_neg (ρ : ℝ) (z : ℂ) : radialCutoff ρ (-z) = radialCutoff ρ z := by simp [radialCutoff]

theorem radialCutoff_eventuallyEq_one {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ‖z‖ < ρ + 1 / 4) : radialCutoff ρ =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx
  exact radialCutoff_eq_one hρ (le_of_lt hx)

theorem radialCutoff_eventuallyEq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ρ + 3 / 4 < ‖z‖) : radialCutoff ρ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with x hx
  exact radialCutoff_eq_zero hρ (le_of_lt hx)

theorem norm_iteratedFDeriv_radialCutoffArg_le {ρ : ℝ} (hρ : 1 ≤ ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ + 1) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (radialCutoffArg ρ) z‖ ≤ 4 ^ j := by
  have hs : 0 < ρ + 1 / 2 := by linarith
  have e : radialCutoffArg ρ = fun z : ℂ => (ρ + 1 / 2)⁻¹ • ‖z‖ ^ 2 + (-((ρ + 1 / 4) ^ 2 / (ρ + 1 / 2))) := by
    funext x; simp only [radialCutoffArg, smul_eq_mul]; field_simp; ring
  have h1 : ContDiffAt ℝ j (fun z : ℂ => (ρ + 1 / 2)⁻¹ • ‖z‖ ^ 2) z :=
    ((contDiff_complex_norm_sq.const_smul _).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e, fun_iteratedFDeriv_add_apply h1 contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
    Pi.zero_apply, add_zero, iteratedFDeriv_const_smul_apply' ((contDiff_complex_norm_sq.of_le (by exact_mod_cast le_top)).contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  have hn := norm_iteratedFDeriv_norm_sq_le z j hj
  rw [inv_mul_le_iff₀ hs]
  refine hn.trans ?_
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  split_ifs with h1 h2
  · subst h1; nlinarith [norm_nonneg z]
  · subst h2; nlinarith
  · positivity

theorem exists_bound_iteratedFDeriv_radialCutoff (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ z, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (radialCutoff ρ) z‖ ≤ C := by
  obtain ⟨Cs, hCs⟩ := exists_bound_iteratedFDeriv_smoothTransition n
  refine ⟨n.factorial * max Cs 0 * 4 ^ n + 1, by positivity, fun ρ hρ z i hi => ?_⟩
  have hC0 : 0 ≤ (n.factorial : ℝ) * max Cs 0 * 4 ^ n := by positivity
  by_cases hz : ρ + 1 < ‖z‖
  · have := ((radialCutoff_eventuallyEq_zero (by linarith) (show ρ + 3 / 4 < ‖z‖ by linarith)).iteratedFDeriv ℝ i).eq_of_nhds
    rw [this]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp; linarith
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; linarith
  push_neg at hz
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ _)]
    linarith [radialCutoff_le_one ρ z]
  have e : radialCutoff ρ = fun z => (1 : ℝ) - (Real.smoothTransition ∘ radialCutoffArg ρ) z := rfl
  have hsc : ContDiff ℝ ∞ (Real.smoothTransition ∘ radialCutoffArg ρ) := contDiff_smoothTransition.comp (contDiff_radialCutoffArg ρ)
  rw [e, fun_iteratedFDeriv_sub_apply contDiffAt_const ((hsc.of_le (by exact_mod_cast le_top)).contDiffAt),
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_sub, norm_neg]
  have hF := norm_iteratedFDeriv_comp_le (N := ∞) contDiff_smoothTransition (contDiff_radialCutoffArg ρ) (n := i) (by exact_mod_cast le_top) z
    (C := max Cs 0) (D := 4) (fun k hk => (hCs _ k (hk.trans hi)).trans (le_max_left _ _))
    (fun j hj hji => norm_iteratedFDeriv_radialCutoffArg_le hρ hz j hj)
  refine hF.trans ?_
  have hf : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have hp : (4 : ℝ) ^ i ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hm : 0 ≤ max Cs 0 := le_max_right _ _
  calc (i.factorial : ℝ) * max Cs 0 * 4 ^ i ≤ n.factorial * max Cs 0 * 4 ^ n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hf hm) hp (by positivity) (by positivity)
    _ ≤ _ := by linarith

end CutoffModelSolution
end MonopoleEquations
