import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeDeviationBounds

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem natCast_le_top (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem contDiffAt_of_contDiffOn_isOpen {V : Set RealFourSpace} (hV : IsOpen V) {f : RealFourSpace → X} (hf : ContDiffOn ℝ ∞ f V) {x : RealFourSpace}
    (hx : x ∈ V) (n : ℕ) : ContDiffAt ℝ n f x :=
  (hf.contDiffAt (hV.mem_nhds hx)).of_le (natCast_le_top n)

theorem iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {V : Set RealFourSpace} (hV : IsOpen V) {f : RealFourSpace → X} {x : RealFourSpace} (hx : x ∈ V) (n : ℕ) :
    iteratedFDerivWithin ℝ n f V x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hV hx

theorem iteratedFDeriv_eq_of_eqOn_isOpen {V : Set RealFourSpace} (hV : IsOpen V) {f g : RealFourSpace → X} (h : EqOn f g V) {x : RealFourSpace}
    (hx : x ∈ V) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx, ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx]; exact iteratedFDerivWithin_congr h hx n

theorem sum_choose_mul_le_two_pow_mul {n : ℕ} {a b : ℝ} (F G : ℕ → ℝ) (hF : ∀ i ≤ n, F i ≤ a)
    (hG : ∀ i ≤ n, G i ≤ b) (hF0 : ∀ i, 0 ≤ F i) (hG0 : ∀ i, 0 ≤ G i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) ≤ 2 ^ n * a * b := by
  have ha : 0 ≤ a := (hF0 0).trans (hF 0 (Nat.zero_le _))
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a * b := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hF i hi') (hG _ (Nat.sub_le _ _)) (hG0 _) ha)
          (Nat.cast_nonneg _)
    _ = 2 ^ n * a * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n

theorem norm_iteratedFDeriv_clm_apply_le {V : Set RealFourSpace} (hV : IsOpen V) {f : RealFourSpace → X →L[ℝ] Y} {u : RealFourSpace → X}
    (hf : ContDiffOn ℝ ∞ f V) (hu : ContDiffOn ℝ ∞ u V) {x : RealFourSpace} (hx : x ∈ V) {n : ℕ} {a b : ℝ}
    (hfa : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hub : ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y => f y (u y)) x‖ ≤ 2 ^ n * a * b := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx]
  refine (norm_iteratedFDerivWithin_clm_apply hf hu hV.uniqueDiffOn hx (natCast_le_top n)).trans ?_
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx]
  exact sum_choose_mul_le_two_pow_mul (fun i => ‖iteratedFDeriv ℝ i f x‖) (fun i => ‖iteratedFDeriv ℝ i u x‖)
    hfa hub (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem norm_iteratedFDeriv_mul_le_two_pow_mul {B : Type} [NormedRing B] [NormedAlgebra ℝ B] {V : Set RealFourSpace} (hV : IsOpen V)
    {f u : RealFourSpace → B} (hf : ContDiffOn ℝ ∞ f V) (hu : ContDiffOn ℝ ∞ u V) {x : RealFourSpace} (hx : x ∈ V)
    {n : ℕ} {a b : ℝ}
    (hfa : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hub : ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y => f y * u y) x‖ ≤ 2 ^ n * a * b := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx]
  refine (norm_iteratedFDerivWithin_mul_le hf hu hV.uniqueDiffOn hx (natCast_le_top n)).trans ?_
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hV hx]
  exact sum_choose_mul_le_two_pow_mul (fun i => ‖iteratedFDeriv ℝ i f x‖) (fun i => ‖iteratedFDeriv ℝ i u x‖)
    hfa hub (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem norm_iteratedFDeriv_continuousLinearMap_comp_le (L : X →L[ℝ] Y) {V : Set RealFourSpace} (hV : IsOpen V) {f : RealFourSpace → X}
    (hf : ContDiffOn ℝ ∞ f V) {x : RealFourSpace} (hx : x ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ :=
  L.norm_iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_isOpen hV hf hx n) le_rfl

theorem norm_iteratedFDeriv_sub_le {V : Set RealFourSpace} (hV : IsOpen V) {f u : RealFourSpace → X}
    (hf : ContDiffOn ℝ ∞ f V) (hu : ContDiffOn ℝ ∞ u V) {x : RealFourSpace} (hx : x ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y - u y) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n u x‖ := by
  rw [show (fun y => f y - u y) = f - u from rfl,
    iteratedFDeriv_sub_apply (contDiffAt_of_contDiffOn_isOpen hV hf hx n) (contDiffAt_of_contDiffOn_isOpen hV hu hx n)]
  exact norm_sub_le _ _

theorem norm_iteratedFDeriv_sum_le {V : Set RealFourSpace} (hV : IsOpen V) {ι : Type} (S : Finset ι) {f : ι → RealFourSpace → X}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) V) {x : RealFourSpace} (hx : x ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ i ∈ S, f i y) x‖ ≤ ∑ i ∈ S, ‖iteratedFDeriv ℝ n (f i) x‖ := by
  rw [iteratedFDeriv_fun_sum_apply fun i _ => contDiffAt_of_contDiffOn_isOpen hV (hf i) hx n]
  exact norm_sum_le _ _

theorem exists_norm_iteratedFDeriv_le_of_isCompact {U K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : RealFourSpace → X}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ m ≤ n, ‖iteratedFDeriv ℝ m f x‖ ≤ M := by
  have one : ∀ m : ℕ, ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ m f x‖ ≤ M := by
    intro m
    have hc : ContinuousOn (iteratedFDeriv ℝ m f) U :=
      (hf.continuousOn_iteratedFDerivWithin (natCast_le_top m) hU.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx m).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKU)
  induction n with
  | zero =>
    obtain ⟨M, hM⟩ := one 0
    refine ⟨max M 0, le_max_right _ _, fun x hx m hm => ?_⟩
    rw [Nat.le_zero.mp hm]; exact (hM x hx).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨M', hM'⟩ := one (n + 1)
    refine ⟨max M M', hM0.trans (le_max_left _ _), fun x hx m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with h | h
    · exact (hM x hx m (Nat.lt_succ_iff.mp h)).trans (le_max_left _ _)
    · rw [h]; exact (hM' x hx).trans (le_max_right _ _)

end GaugeDeviationBounds
end MonopoleEquations
