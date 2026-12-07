import MonopoleEquations.ThinTubeGluing.ModelSolutionData
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace JetNormSqEstimates

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem jetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq l f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem le_sqrt_of_sq_le {a y : ℝ} (h : a ^ 2 ≤ y) : a ≤ √y :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {x : RealFourSpace} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ c * √J) : jetNormSq k F x ≤ ((k + 1) * c ^ 2) * J := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j F x‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (n : ℕ) (f : RealFourSpace → A) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hU hx

theorem continuousOn_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx j f).symm

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U := by
  show ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2) U
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_isOpen hU hf j).norm).pow 2

theorem norm_iteratedFDeriv_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    {f : RealFourSpace → B →L[ℝ] A} {g : RealFourSpace → B} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have := norm_iteratedFDerivWithin_clm_apply hf hg hU.uniqueDiffOn hx (n := n) (mod_cast le_top)
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx] at this
  exact this

theorem integralJetNormSq_mono_set {K K' : Set RealFourSpace} (k : ℕ) (f : RealFourSpace → A) (hK' : IsCompact K') (hKK : K ⊆ K')
    (hc : ContinuousOn (jetNormSq k f) K') : integralJetNormSq K k f ≤ integralJetNormSq K' k f :=
  setIntegral_mono_set (hc.integrableOn_compact hK')
    (Eventually.of_forall fun x => jetNormSq_nonneg k f x) hKK.eventuallyLE

theorem integralJetNormSq_mono_order {K : Set RealFourSpace} {k l : ℕ} (hkl : k ≤ l) (f : RealFourSpace → A) (hK : IsCompact K)
    (hc : ContinuousOn (jetNormSq l f) K) : integralJetNormSq K k f ≤ integralJetNormSq K l f :=
  integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg k f x)
    (hc.integrableOn_compact hK) (Eventually.of_forall fun x => jetNormSq_mono hkl f x)

theorem sq_mul_mul_le_of_sq_le {μ d p : ℕ → ℝ} {a P Ct : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hCt : 0 ≤ Ct)
    (hd : ∀ j, d j ^ 2 ≤ p j) (hp5 : ∀ j ≤ 5, p j ≤ a) (hp8 : ∀ j ≤ 8, p j ≤ P)
    (hμ : ∀ i ≤ 8, μ i ^ 2 ≤ Ct * (1 + p i)) {i j l : ℕ} (h : i + j + l ≤ 8) :
    (μ i * d j * d l) ^ 2 ≤ Ct * ((2 * a + a ^ 2) * P + a ^ 2) := by
  rw [mul_pow, mul_pow]
  have hP0 : 0 ≤ P := (sq_nonneg _).trans ((hd 0).trans (hp8 0 (by norm_num)))
  have h1 : 0 ≤ Ct * (a ^ 2 * P) := mul_nonneg hCt (mul_nonneg (sq_nonneg a) hP0)
  have h2 : 0 ≤ Ct * a ^ 2 := mul_nonneg hCt (sq_nonneg a)
  have h3 : 0 ≤ Ct * (a * P) := mul_nonneg hCt (mul_nonneg ha0 hP0)
  by_cases hi : i ≤ 5
  · have hm : μ i ^ 2 ≤ 2 * Ct := by
      have e1 := hμ i (by omega); have e2 := hp5 i hi; nlinarith
    rcases (show j ≤ 4 ∨ l ≤ 3 by omega) with hj | hl
    · have e1 : d j ^ 2 ≤ a := (hd j).trans (hp5 j (by omega))
      have e2 : d l ^ 2 ≤ P := (hd l).trans (hp8 l (by omega))
      calc μ i ^ 2 * d j ^ 2 * d l ^ 2 ≤ (2 * Ct) * a * P :=
            mul_le_mul (mul_le_mul hm e1 (sq_nonneg _) (by positivity)) e2 (sq_nonneg _)
              (by positivity)
        _ ≤ _ := by nlinarith
    · have e1 : d j ^ 2 ≤ P := (hd j).trans (hp8 j (by omega))
      have e2 : d l ^ 2 ≤ a := (hd l).trans (hp5 l (by omega))
      calc μ i ^ 2 * d j ^ 2 * d l ^ 2 ≤ (2 * Ct) * P * a :=
            mul_le_mul (mul_le_mul hm e1 (sq_nonneg _) (by positivity)) e2 (sq_nonneg _)
              (by positivity)
        _ ≤ _ := by nlinarith
  · have hm : μ i ^ 2 ≤ Ct * (1 + P) :=
      (hμ i (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith [hp8 i (by omega)]) hCt)
    have e1 : d j ^ 2 ≤ a := (hd j).trans (hp5 j (by omega))
    have e2 : d l ^ 2 ≤ a := (hd l).trans (hp5 l (by omega))
    calc μ i ^ 2 * d j ^ 2 * d l ^ 2 ≤ Ct * (1 + P) * a * a :=
          mul_le_mul (mul_le_mul hm e1 (sq_nonneg _) (by positivity)) e2 (sq_nonneg _)
            (by positivity)
      _ ≤ _ := by nlinarith

theorem sum_choose_mul_le_pow_mul {μ d : ℕ → ℝ} {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ i j l, i + j + l ≤ 8 → μ i * d j * d l ≤ G) {n : ℕ} (hn : n ≤ 8) :
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
      (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * μ i * d (a - i)) * d (n - a) ≤ 2 ^ 16 * G := by
  have hin : ∀ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
      (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * μ i * d (a - i)) * d (n - a) ≤
      (n.choose a : ℝ) * (2 ^ 8 * G) := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * μ i * d (a - i) * d (n - a)
          ≤ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * G := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have e : (a.choose i : ℝ) * μ i * d (a - i) * d (n - a) =
              (a.choose i : ℝ) * (μ i * d (a - i) * d (n - a)) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (hG i (a - i) (n - a) (by omega)) (Nat.cast_nonneg _)
      _ = 2 ^ a * G := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ 2 ^ 8 * G := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hG0
  calc _ ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ 8 * G) := Finset.sum_le_sum hin
    _ = 2 ^ n * (2 ^ 8 * G) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 2 ^ 8 * (2 ^ 8 * G) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = 2 ^ 16 * G := by ring

end JetNormSqEstimates
end MonopoleEquations
