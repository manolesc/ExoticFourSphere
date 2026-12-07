import MonopoleEquations.WeightedAnalysis.WeightAlgebra
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

theorem norm_iteratedFDeriv_comp_clm_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (j : ℕ) (z : ℂ) : ‖iteratedFDeriv ℝ j (fun z => φ (L z)) z‖ ≤ |iteratedDeriv j φ (L z)| := by
  have : (fun z => φ (L z)) = φ ∘ L := rfl
  rw [this, L.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  calc _ ≤ |iteratedDeriv j φ (L z)| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hL) (abs_nonneg _)
    _ = _ := mul_one _

variable [Fact ScaleFunctionsProperties]

theorem scaledJetNormSq_comp_clm_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (k : ℕ) (g : ℝ → ℝ) (hb : ∀ j ≤ k, ∀ y, |iteratedDeriv j φ y| ≤ g y) (z : ℂ) :
    scaledJetNormSq k (fun z => φ (L z)) z ≤ (k + 1) * g (L z) ^ 2 := by
  unfold scaledJetNormSq
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), g (L z) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have e1 : lengthScale z ^ j ≤ 1 := pow_le_one₀ (lengthScale_pos z).le (lengthScale_le_one z)
        have a0 : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun z => φ (L z)) z‖ :=
          mul_nonneg (pow_nonneg (lengthScale_pos z).le j) (norm_nonneg _)
        have a1 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun z => φ (L z)) z‖ ≤ g (L z) := by
          calc _ ≤ 1 * ‖iteratedFDeriv ℝ j (fun z => φ (L z)) z‖ :=
                mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
            _ ≤ g (L z) := by
              rw [one_mul]; exact (norm_iteratedFDeriv_comp_clm_le hφ L hL j z).trans (hb j hjk _)
        exact pow_le_pow_left₀ a0 a1 2
    _ = _ := by simp

theorem iteratedDeriv_cosh_sinh_eq_cosh_or_sinh (j : ℕ) :
    (iteratedDeriv j Real.cosh = Real.cosh ∨ iteratedDeriv j Real.cosh = Real.sinh) ∧
    (iteratedDeriv j Real.sinh = Real.cosh ∨ iteratedDeriv j Real.sinh = Real.sinh) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', Real.deriv_cosh, Real.deriv_sinh]
    exact ⟨ih.2, ih.1⟩

theorem abs_iteratedDeriv_cosh_le (j : ℕ) (y : ℝ) : |iteratedDeriv j Real.cosh y| ≤ Real.cosh y := by
  rcases (iteratedDeriv_cosh_sinh_eq_cosh_or_sinh j).1 with h | h <;> rw [h]
  · exact (abs_of_pos (Real.cosh_pos y)).le
  · have h1 := Real.sinh_lt_cosh y
    have h2 := Real.sinh_lt_cosh (-y)
    rw [Real.sinh_neg, Real.cosh_neg] at h2
    exact abs_le.2 ⟨by linarith, h1.le⟩

theorem isWeight_cosh_comp_clm (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : IsWeight fun z => Real.cosh (L z) := by
  refine ⟨(Real.contDiff_cosh.comp L.contDiff).contDiffOn, fun z _ => Real.cosh_pos _, fun k => ?_⟩
  exact ⟨k + 1, fun z _ => scaledJetNormSq_comp_clm_le Real.contDiff_cosh L hL k Real.cosh
    (fun j _ y => abs_iteratedDeriv_cosh_le j y) z⟩

theorem isWeight_cosh_re : IsWeight fun z : ℂ => Real.cosh z.re :=
  isWeight_cosh_comp_clm Complex.reCLM Complex.reCLM_norm.le

theorem isWeight_cosh_im : IsWeight fun z : ℂ => Real.cosh z.im :=
  isWeight_cosh_comp_clm Complex.imCLM Complex.imCLM_norm.le

theorem tanh_eq_sinh_div_cosh : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
  funext y; exact Real.tanh_eq_sinh_div_cosh y

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e1 : (fun y => Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y; exact (Real.tanh_eq_sinh_div_cosh y).symm
  have e2 : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; have := (Real.cosh_pos x).ne'; field_simp
  rw [e2] at h
  exact e1 ▸ h

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem exists_polynomial_iteratedDeriv_tanh (j : ℕ) : ∃ P : Polynomial ℝ,
    iteratedDeriv j Real.tanh = fun x => P.eval (Real.tanh x) := by
  induction j with
  | zero => exact ⟨Polynomial.X, by funext x; simp⟩
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P * (1 - Polynomial.X ^ 2), ?_⟩
    rw [iteratedDeriv_succ, hP]
    funext x
    have h := (P.hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh x)
    refine h.deriv.trans ?_
    simp

theorem exists_abs_iteratedDeriv_tanh_le (j : ℕ) : ∃ C, ∀ y, |iteratedDeriv j Real.tanh y| ≤ C := by
  obtain ⟨P, hP⟩ := exists_polynomial_iteratedDeriv_tanh j
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc (-1) 1))
  refine ⟨C, fun y => ?_⟩
  have := hC (Real.tanh y) ⟨(Real.neg_one_lt_tanh y).le, (Real.tanh_lt_one y).le⟩
  rw [hP]
  simpa [Real.norm_eq_abs] using this

theorem isScaledDerivBounded_tanh_comp_clm (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : IsScaledDerivBounded 0 fun z => Real.tanh (L z) := by
  refine ⟨(contDiff_tanh.comp L.contDiff).contDiffOn, fun k => ?_⟩
  choose C hC using exists_abs_iteratedDeriv_tanh_le
  set G := ∑ j ∈ Finset.range (k + 1), |C j|
  refine ⟨(k + 1) * G ^ 2, fun z _ => ?_⟩
  rw [mul_zero, Real.rpow_zero, mul_one]
  refine scaledJetNormSq_comp_clm_le contDiff_tanh L hL k (fun _ => G) (fun j hj y => ?_) z
  exact (hC j y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

theorem isScaledDerivBounded_tanh_re : IsScaledDerivBounded 0 fun z : ℂ => Real.tanh z.re :=
  isScaledDerivBounded_tanh_comp_clm Complex.reCLM Complex.reCLM_norm.le

theorem isScaledDerivBounded_tanh_im : IsScaledDerivBounded 0 fun z : ℂ => Real.tanh z.im :=
  isScaledDerivBounded_tanh_comp_clm Complex.imCLM Complex.imCLM_norm.le

end WeightCalculus
end MonopoleEquations
