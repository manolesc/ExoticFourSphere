import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace JetNormCalculus

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem le_sqrt_of_sq_le {a y : ℝ} (h : a ^ 2 ≤ y) : a ≤ √y :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem norm_iteratedFDeriv_le_sqrt_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ √(jetNormSq k f x) :=
  le_sqrt_of_sq_le (sq_norm_iteratedFDeriv_le_jetNormSq hj f x)

theorem jetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq l f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {x : RealFourSpace} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ c * √J) : jetNormSq k F x ≤ ((k + 1) * c ^ 2) * J := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j F x‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem iteratedFDerivWithin_eq_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (n : ℕ) (f : RealFourSpace → A) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hU hx

theorem continuousOn_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_eq_of_isOpen hU hx j f).symm

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U := by
  show ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2) U
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_isOpen hU hf j).norm).pow 2

theorem exists_norm_iteratedFDeriv_le_of_isCompact {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_jetNormSq hU hf k).mono hKU)
  refine ⟨√C, Real.sqrt_nonneg _, fun x hx j hj => (norm_iteratedFDeriv_le_sqrt_jetNormSq hj f x).trans
    (Real.sqrt_le_sqrt ?_)⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem norm_iteratedFDeriv_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    {f : RealFourSpace → B →L[ℝ] A} {g : RealFourSpace → B} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have := norm_iteratedFDerivWithin_clm_apply hf hg hU.uniqueDiffOn hx (n := n) (mod_cast le_top)
  simp only [iteratedFDerivWithin_eq_of_isOpen hU hx] at this
  exact this

theorem norm_iteratedFDeriv_add_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {f g : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  rw [← iteratedFDerivWithin_eq_of_isOpen hU hx n (f + g), ← iteratedFDerivWithin_eq_of_isOpen hU hx n f, ← iteratedFDerivWithin_eq_of_isOpen hU hx n g,
    iteratedFDerivWithin_add_apply ((hf x hx).of_le (mod_cast le_top))
      ((hg x hx).of_le (mod_cast le_top)) hU.uniqueDiffOn hx]
  exact norm_add_le _ _

theorem sum_choose_mul_le_two_pow_mul {n : ℕ} {t : ℕ → ℝ} {X : ℝ} (ht : ∀ i ≤ n, t i ≤ X) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t i ≤ 2 ^ n * X := by
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * X := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (ht i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            (Nat.cast_nonneg _)
    _ = 2 ^ n * X := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

theorem contDiffOn_fderiv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

end JetNormCalculus
end MonopoleEquations
