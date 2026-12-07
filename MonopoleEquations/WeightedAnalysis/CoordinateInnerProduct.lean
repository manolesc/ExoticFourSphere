import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff RealInnerProductSpace
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedJetInnerProduct
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def coordDirectionTuple {j : ℕ} (I : Fin j → Fin 2) : Fin j → ℂ := fun m => coordDirection (I m)

def sumCoordInner {j : ℕ} (M N : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) : ℝ :=
  ∑ I : Fin j → Fin 2, ⟪M (coordDirectionTuple I), N (coordDirectionTuple I)⟫

theorem norm_coordDirection (b : Fin 2) : ‖coordDirection b‖ = 1 := by
  fin_cases b <;> simp [coordDirection]

theorem card_univ_fun_fin_two (j : ℕ) : (Finset.univ : Finset (Fin j → Fin 2)).card = 2 ^ j := by
  simp [Finset.card_univ]

theorem norm_apply_coordDirectionTuple_le_opNorm {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W)
    (I : Fin j → Fin 2) : ‖M (coordDirectionTuple I)‖ ≤ ‖M‖ := by
  have h := M.le_opNorm (coordDirectionTuple I)
  simpa [coordDirectionTuple, norm_coordDirection] using h

theorem sumCoordInner_self {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    sumCoordInner M M = ∑ I : Fin j → Fin 2, ‖M (coordDirectionTuple I)‖ ^ 2 := by
  simp [sumCoordInner]

theorem sumCoordInner_comm {j : ℕ} (M N : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    sumCoordInner M N = sumCoordInner N M :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem sumCoordInner_self_nonneg {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) : 0 ≤ sumCoordInner M M := by
  rw [sumCoordInner_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sumCoordInner_self_le {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    sumCoordInner M M ≤ 2 ^ j * ‖M‖ ^ 2 := by
  rw [sumCoordInner_self]
  calc ∑ I : Fin j → Fin 2, ‖M (coordDirectionTuple I)‖ ^ 2 ≤ ∑ _I : Fin j → Fin 2, ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun I _ => pow_le_pow_left₀ (norm_nonneg _) (norm_apply_coordDirectionTuple_le_opNorm M I) 2
    _ = 2 ^ j * ‖M‖ ^ 2 := by rw [Finset.sum_const, card_univ_fun_fin_two, nsmul_eq_mul]; push_cast; ring

theorem abs_sumCoordInner_le {j : ℕ} (M N : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    |sumCoordInner M N| ≤ 2 ^ j * (‖M‖ ^ 2 + ‖N‖ ^ 2) := by
  have h1 : ∀ I : Fin j → Fin 2, |⟪M (coordDirectionTuple I), N (coordDirectionTuple I)⟫| ≤ ‖M‖ ^ 2 + ‖N‖ ^ 2 := by
    intro I
    have a := abs_real_inner_le_norm (M (coordDirectionTuple I)) (N (coordDirectionTuple I))
    have b := mul_le_mul (norm_apply_coordDirectionTuple_le_opNorm M I) (norm_apply_coordDirectionTuple_le_opNorm N I) (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖M‖ - ‖N‖), norm_nonneg M, norm_nonneg N]
  calc |sumCoordInner M N| ≤ ∑ I : Fin j → Fin 2, |⟪M (coordDirectionTuple I), N (coordDirectionTuple I)⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I : Fin j → Fin 2, (‖M‖ ^ 2 + ‖N‖ ^ 2) := Finset.sum_le_sum fun I _ => h1 I
    _ = 2 ^ j * (‖M‖ ^ 2 + ‖N‖ ^ 2) := by
      rw [Finset.sum_const, card_univ_fun_fin_two, nsmul_eq_mul]; push_cast; ring

theorem eq_sum_re_im_smul_coordDirection (x : ℂ) : x = ∑ b : Fin 2, (![x.re, x.im] b) • coordDirection b := by
  apply Complex.ext <;> simp [Fin.sum_univ_two, coordDirection]

theorem norm_re_im_coeff_le (x : ℂ) (b : Fin 2) : ‖(![x.re, x.im] b)‖ ≤ ‖x‖ := by
  fin_cases b
  · simpa using Complex.abs_re_le_norm x
  · simpa using Complex.abs_im_le_norm x

theorem norm_le_sum_norm_apply_coordDirectionTuple {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    ‖M‖ ≤ ∑ I : Fin j → Fin 2, ‖M (coordDirectionTuple I)‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun m => ∑ b : Fin 2, (![(v m).re, (v m).im] b) • coordDirection b := by
    funext m; exact eq_sum_re_im_smul_coordDirection (v m)
  have hexp : M v = ∑ r : Fin j → Fin 2, (∏ m, ![(v m).re, (v m).im] (r m)) • M (coordDirectionTuple r) := by
    conv_lhs => rw [hv]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact M.map_smul_univ (fun m => ![(v m).re, (v m).im] (r m)) (coordDirectionTuple r)
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod (fun m _ => norm_nonneg _) fun m _ => norm_re_im_coeff_le (v m) (r m)

theorem sq_norm_le_sumCoordInner_self {j : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) W) :
    ‖M‖ ^ 2 ≤ 2 ^ j * sumCoordInner M M := by
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun I : Fin j → Fin 2 => ‖M (coordDirectionTuple I)‖)
  rw [card_univ_fun_fin_two] at h2
  calc ‖M‖ ^ 2 ≤ (∑ I, ‖M (coordDirectionTuple I)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_sum_norm_apply_coordDirectionTuple M) 2
    _ ≤ _ := h2
    _ = 2 ^ j * sumCoordInner M M := by rw [sumCoordInner_self]; push_cast; ring

end WeightedJetInnerProduct
end MonopoleEquations
