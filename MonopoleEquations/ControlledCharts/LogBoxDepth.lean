import MonopoleEquations.ControlledCharts.DiagonalExpChart
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma norm_iteratedFDeriv_add_const_le (f : RealFourSpace → ℝ) (K : ℝ) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (fun y => f y + K) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + |K| := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
  | succ n =>
    have e : (fun y => fderiv ℝ (fun y => f y + K) y) = fun y => fderiv ℝ f y :=
      funext fun y => fderiv_add_const K
    have h : iteratedFDeriv ℝ (n + 1) (fun y => f y + K) x = iteratedFDeriv ℝ (n + 1) f x := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, e]
    rw [h]; exact le_add_of_nonneg_right (abs_nonneg K)

lemma complexSecondDeriv_add_const (f : RealFourSpace → ℝ) (K : ℝ) : complexSecondDeriv (fun y => f y + K) = complexSecondDeriv f := by
  have hg : gradient (fun y => f y + K) = gradient f := funext fun x => by
    simp only [gradient, fderiv_add_const]
  unfold complexSecondDeriv; rw [hg]

lemma exists_norm_iteratedFDeriv_le_on_unitBall (f : RealFourSpace → ℝ) (U : Set RealFourSpace) (hU : IsOpen U) (hsub : closedBall (0 : RealFourSpace) 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have hj : ∀ j : ℕ, ∃ C, ∀ x ∈ closedBall (0 : RealFourSpace) 1, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    intro j
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) U := by
      have := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
      exact this.congr fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm
    exact (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn (hc.mono hsub)
  choose Cf hCf using hj
  refine ⟨∑ j ∈ Finset.range (N + 1), |Cf j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro x hx j hjN
  calc ‖iteratedFDeriv ℝ j f x‖ ≤ Cf j := hCf j x (ball_subset_closedBall hx)
    _ ≤ |Cf j| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun j => |Cf j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjN))

def logBoxDepth (m r : ℝ) (i : Fin 4) (y : RealFourSpace) : ℝ := Real.log (1 - m * r * y i)

lemma abs_apply_le_norm (y : RealFourSpace) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y i
  simpa [Real.norm_eq_abs] using this

lemma half_le_one_sub_mul_mul_apply (m r : ℝ) (i : Fin 4) (y : RealFourSpace) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10 ^ 6)
    (hy : ‖y‖ < 2) : 1 / 2 ≤ 1 - m * r * y i := by
  have h1 := abs_apply_le_norm y i
  have h3 : |m * r * y i| ≤ 4 / 10 ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hr0]
    have : |y i| < 2 := h1.trans_lt hy
    have := abs_nonneg (y i)
    have := mul_nonneg hm0 hr0
    have : m * r ≤ 2 * (1 / 10 ^ 6) := by nlinarith
    nlinarith
  have := le_abs_self (m * r * y i)
  linarith

lemma hasFDerivAt_logBoxDepth (m r : ℝ) (i : Fin 4) (y : RealFourSpace) (h : 1 - m * r * y i ≠ 0) :
    HasFDerivAt (logBoxDepth m r i) ((1 - m * r * y i)⁻¹ • ((-(m * r)) • (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ))) y := by
  have hp : HasFDerivAt (fun y : RealFourSpace => 1 - m * r * y i) ((-(m * r)) • (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)) y := by
    have := ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul (m * r)
    have h2 := this.const_sub 1
    rw [← neg_smul] at h2
    exact h2
  exact hp.log h

lemma contDiffAt_logBoxDepth (m r : ℝ) (i : Fin 4) (y : RealFourSpace) (h : 1 - m * r * y i ≠ 0) :
    ContDiffAt ℝ ∞ (logBoxDepth m r i) y := by
  have hc : ContDiff ℝ ∞ (fun y : RealFourSpace => 1 - m * r * y i) := by
    have := (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).contDiff (n := ∞)
    exact contDiff_const.sub (contDiff_const.mul this)
  exact hc.contDiffAt.log h

lemma norm_fderiv_logBoxDepth_le (m r : ℝ) (i : Fin 4) (y : RealFourSpace) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10 ^ 6)
    (hy : ‖y‖ < 2) : ‖fderiv ℝ (logBoxDepth m r i) y‖ ≤ 1 / 10 ^ 5 := by
  have ha := half_le_one_sub_mul_mul_apply m r i y hm0 hm hr0 hr hy
  rw [(hasFDerivAt_logBoxDepth m r i y (by linarith)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  have hv := abs_apply_le_norm v i
  have e : (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) v = v i := rfl
  rw [e, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hr0,
    abs_inv, abs_of_pos (by linarith : (0 : ℝ) < 1 - m * r * y i)]
  have h1 : (1 - m * r * y i)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : m * r ≤ 2 * (1 / 10 ^ 6) := by nlinarith
  calc (1 - m * r * y i)⁻¹ * (m * r * |v i|) ≤ 2 * (2 * (1 / 10 ^ 6) * ‖v‖) := by
        gcongr
    _ ≤ 1 / 10 ^ 5 * ‖v‖ := by nlinarith [norm_nonneg v]

lemma exists_norm_iteratedFDeriv_logBoxDepth_le (m r : ℝ) (i : Fin 4) (hm0 : 0 ≤ m) (hm : m ≤ 2) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10 ^ 6) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ N, ‖iteratedFDeriv ℝ j (logBoxDepth m r i) x‖ ≤ C := by
  refine exists_norm_iteratedFDeriv_le_on_unitBall _ (ball 0 2) isOpen_ball (closedBall_subset_ball (by norm_num)) ?_ N
  intro y hy
  refine (contDiffAt_logBoxDepth m r i y ?_).contDiffWithinAt
  have := half_le_one_sub_mul_mul_apply m r i y hm0 hm hr0 hr (by simpa using hy)
  linarith

end MonopoleEquations.CornerChartEstimates
