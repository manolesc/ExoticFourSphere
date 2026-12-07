import MonopoleEquations.ThinTubeGluing.TwoThirdsPowerBranch
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹
def tanh (x : ℝ) : ℝ := Real.sinh x / Real.cosh x

lemma cosh_ne_zero (x : ℝ) : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
lemma sech_pos (x : ℝ) : 0 < sech x := inv_pos.2 (Real.cosh_pos x)

lemma hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-(tanh x * sech x)) x := by
  have := (Real.hasDerivAt_cosh x).inv (cosh_ne_zero x)
  refine this.congr_deriv ?_
  simp only [sech, tanh]; field_simp

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_ne_zero x)
  refine this.congr_deriv ?_
  simp only [tanh]; field_simp <;> (rw [Real.cosh_sq]; ring)

lemma abs_tanh_le_one (x : ℝ) : |tanh x| ≤ 1 := by
  rw [tanh, abs_div, abs_of_pos (Real.cosh_pos x), div_le_one (Real.cosh_pos x), abs_le]
  constructor
  · have := Real.sinh_lt_cosh (-x); rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
  · exact (Real.sinh_lt_cosh x).le

noncomputable def sechDerivPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.derivative (sechDerivPoly n) * (1 - Polynomial.X ^ 2) - Polynomial.X * sechDerivPoly n

lemma iteratedDeriv_sech (n : ℕ) : iteratedDeriv n sech = fun x => (sechDerivPoly n).eval (tanh x) * sech x := by
  induction n with
  | zero => funext x; simp [sechDerivPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; funext x
    have h1 := ((sechDerivPoly n).hasDerivAt (tanh x)).comp x (hasDerivAt_tanh x)
    have h2 : HasDerivAt (fun y => (sechDerivPoly n).eval (tanh y) * sech y) _ x := h1.mul (hasDerivAt_sech x)
    rw [h2.deriv]; simp [sechDerivPoly]; ring

lemma exists_abs_iteratedDeriv_sech_le (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x, |iteratedDeriv n sech x| ≤ C * sech x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((sechDerivPoly n).continuous.continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  rw [iteratedDeriv_sech, abs_mul, abs_of_pos (sech_pos x)]
  have hx : tanh x ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_tanh_le_one x)
  have := hC _ hx
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sech_pos x).le

def iteratedDerivSechConst (n : ℕ) : ℝ := (exists_abs_iteratedDeriv_sech_le n).choose
lemma iteratedDerivSechConst_nonneg (n : ℕ) : 0 ≤ iteratedDerivSechConst n := (exists_abs_iteratedDeriv_sech_le n).choose_spec.1
lemma abs_iteratedDeriv_sech_le (n : ℕ) (x : ℝ) : |iteratedDeriv n sech x| ≤ iteratedDerivSechConst n * sech x := (exists_abs_iteratedDeriv_sech_le n).choose_spec.2 x

lemma contDiff_sech : ContDiff ℝ ∞ sech := Real.contDiff_cosh.inv cosh_ne_zero

lemma cosh_le_exp_abs_mul_cosh_add (a s : ℝ) : Real.cosh a ≤ Real.exp |s| * Real.cosh (a + s) := by
  have e1 : Real.cosh a = Real.cosh (a + s) * Real.cosh s - Real.sinh (a + s) * Real.sinh s := by
    rw [show a = (a + s) + (-s) by ring, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]; ring_nf
  have e2 : Real.exp |s| = Real.cosh s + |Real.sinh s| := by
    rw [← Real.cosh_abs, Real.abs_sinh, Real.cosh_add_sinh]
  have h3 : |Real.sinh (a + s)| ≤ Real.cosh (a + s) := by
    rw [Real.abs_sinh, ← Real.cosh_abs (a + s)]; exact (Real.sinh_lt_cosh _).le
  rw [e1, e2]
  have := abs_mul_abs_self (Real.sinh s)
  nlinarith [abs_le.1 h3, abs_nonneg (Real.sinh s), le_abs_self (Real.sinh s), neg_abs_le (Real.sinh s),
    Real.cosh_pos (a + s), mul_le_mul_of_nonneg_right h3 (abs_nonneg (Real.sinh s)),
    abs_mul (Real.sinh (a + s)) (Real.sinh s), le_abs_self (Real.sinh (a + s) * Real.sinh s)]

def coshMulSechAdd (a s : ℝ) : ℝ := Real.cosh a * sech (a + s)
lemma coshMulSechAdd_pos (a s : ℝ) : 0 < coshMulSechAdd a s := mul_pos (Real.cosh_pos a) (sech_pos _)
lemma coshMulSechAdd_le_exp_abs (a s : ℝ) : coshMulSechAdd a s ≤ Real.exp |s| := by
  rw [coshMulSechAdd, sech, ← div_eq_mul_inv, div_le_iff₀ (Real.cosh_pos _)]; exact cosh_le_exp_abs_mul_cosh_add a s
lemma inv_coshMulSechAdd_le_exp_abs (a s : ℝ) : (coshMulSechAdd a s)⁻¹ ≤ Real.exp |s| := by
  rw [coshMulSechAdd, sech, mul_inv, inv_inv, ← div_eq_inv_mul, div_le_iff₀ (Real.cosh_pos _)]
  have := cosh_le_exp_abs_mul_cosh_add (a + s) (-s); rw [abs_neg, show a + s + -s = a by ring] at this; exact this
lemma contDiff_coshMulSechAdd (a : ℝ) : ContDiff ℝ ∞ (coshMulSechAdd a) :=
  contDiff_const.mul (contDiff_sech.comp (contDiff_const.add contDiff_id))

lemma norm_iteratedFDeriv_coshMulSechAdd_le (a : ℝ) (n : ℕ) (s : ℝ) : ‖iteratedFDeriv ℝ n (coshMulSechAdd a) s‖ ≤ iteratedDerivSechConst n * coshMulSechAdd a s := by
  have e : coshMulSechAdd a = Real.cosh a • fun s => sech (a + s) := by funext s; simp [coshMulSechAdd]
  have hc : ContDiff ℝ ∞ (fun s => sech (a + s)) := contDiff_sech.comp (contDiff_const.add contDiff_id)
  rw [e, iteratedFDeriv_const_smul_apply (hc.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.cosh_pos a)]
  calc Real.cosh a * |iteratedDeriv n sech (a + s)| ≤ Real.cosh a * (iteratedDerivSechConst n * sech (a + s)) :=
        mul_le_mul_of_nonneg_left (abs_iteratedDeriv_sech_le n _) (Real.cosh_pos a).le
    _ = iteratedDerivSechConst n * coshMulSechAdd a s := by rw [coshMulSechAdd]; ring

def diagonalMap (c : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => c i • piLpProj ℝ i
@[simp] lemma diagonalMap_apply (c : Fin 4 → ℝ) (v : RealFourSpace) (i : Fin 4) : diagonalMap c v i = c i * v i := by
  simp [diagonalMap]

lemma norm_diagonalMap_le (c : Fin 4 → ℝ) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |c i| ≤ K) : ‖diagonalMap c‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  rw [diagonalMap_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

def stdBasisVector (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then 1 else 0

def warpedFrame (a b : ℝ) : Frame := fun y =>
  diagonalMap (stdBasisVector 0 + stdBasisVector 2) + coshMulSechAdd a (y 0) • diagonalMap (stdBasisVector 1) + coshMulSechAdd b (y 2) • diagonalMap (stdBasisVector 3)
def warpedFrameDiag (a b : ℝ) (y : RealFourSpace) : Fin 4 → ℝ := ![1, coshMulSechAdd a (y 0), 1, coshMulSechAdd b (y 2)]

lemma warpedFrame_eq_diagonalMap (a b : ℝ) (y : RealFourSpace) : warpedFrame a b y = diagonalMap (warpedFrameDiag a b y) := by
  ext v i; fin_cases i <;> simp [warpedFrame, warpedFrameDiag, stdBasisVector]

lemma warpedFrameDiag_pos (a b : ℝ) (y : RealFourSpace) (i : Fin 4) : 0 < warpedFrameDiag a b y i := by
  fin_cases i <;> simp [warpedFrameDiag, coshMulSechAdd_pos]

lemma warpedFrame_isInvertible_and_inverse_eq (a b : ℝ) (y : RealFourSpace) : (warpedFrame a b y).IsInvertible ∧
    (warpedFrame a b y).inverse = diagonalMap fun i => (warpedFrameDiag a b y i)⁻¹ := by
  let E : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse (diagonalMap (warpedFrameDiag a b y)) (diagonalMap fun i => (warpedFrameDiag a b y i)⁻¹)
    (fun v => by ext i; simp [(warpedFrameDiag_pos a b y i).ne']) (fun v => by ext i; simp [(warpedFrameDiag_pos a b y i).ne'])
  have hE : (E : RealFourSpace →L[ℝ] RealFourSpace) = warpedFrame a b y := by rw [warpedFrame_eq_diagonalMap]; rfl
  refine ⟨⟨E, hE⟩, ?_⟩
  rw [← hE, ContinuousLinearMap.inverse_equiv]; rfl

lemma contDiff_warpedFrame (a b : ℝ) : ContDiff ℝ ∞ (warpedFrame a b) := by
  unfold warpedFrame
  refine (contDiff_const.add ?_).add ?_
  · exact ((contDiff_coshMulSechAdd a).comp (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff).smul contDiff_const
  · exact ((contDiff_coshMulSechAdd b).comp (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff).smul contDiff_const

lemma warpedFrame_isSmoothOn (a b : ℝ) {U : Set RealFourSpace} (hU : IsOpen U) : (warpedFrame a b).IsSmoothOn U :=
  ⟨hU, (contDiff_warpedFrame a b).contDiffOn, fun y _ => (warpedFrame_isInvertible_and_inverse_eq a b y).1⟩

lemma norm_coordProj_le_one (i : Fin 4) : ‖(EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact PiLp.norm_apply_le v i

lemma abs_apply_lt_one_of_mem_ball {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) (i : Fin 4) : |y i| < 1 := by
  have := PiLp.norm_apply_le y i
  rw [mem_ball_zero_iff] at hy; rw [← Real.norm_eq_abs]; linarith

lemma norm_iteratedFDeriv_coshMulSechAdd_smul_le (a : ℝ) (i : Fin 4) (M : RealFourSpace →L[ℝ] RealFourSpace) (hM : ‖M‖ ≤ 1) (n : ℕ) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ n (fun y : RealFourSpace => coshMulSechAdd a (y i) • M) y‖ ≤ iteratedDerivSechConst n * coshMulSechAdd a (y i) := by
  set L : ℝ →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := (ContinuousLinearMap.id ℝ ℝ).smulRight M with hLdef
  have hL : ‖L‖ ≤ 1 := by
    rw [hLdef, ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul (ContinuousLinearMap.norm_id_le) hM (norm_nonneg _) zero_le_one).trans (by norm_num)
  have e : (fun y : RealFourSpace => coshMulSechAdd a (y i) • M) = L ∘ (coshMulSechAdd a ∘ (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)) := by
    funext y; simp [L]
  have hg : ContDiff ℝ ∞ (coshMulSechAdd a ∘ (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)) :=
    (contDiff_coshMulSechAdd a).comp (ContinuousLinearMap.contDiff _)
  rw [e]
  refine (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_coshMulSechAdd a) _ (by exact_mod_cast le_top)]
  have hp : ∏ _j : Fin n, ‖(EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_coordProj_le_one i)
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n (coshMulSechAdd a) ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) y))
    (fun _ : Fin n => (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ))
  have h2 := norm_iteratedFDeriv_coshMulSechAdd_le a n (y i)
  have h3 : ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) y) = y i := rfl
  rw [h3] at h1
  have h4 : ‖iteratedFDeriv ℝ n (coshMulSechAdd a) (y i)‖ * ∏ _j : Fin n, ‖(EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)‖ ≤
      ‖iteratedFDeriv ℝ n (coshMulSechAdd a) (y i)‖ := by
    simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg (iteratedFDeriv ℝ n (coshMulSechAdd a) (y i)))
  calc ‖L‖ * ‖(iteratedFDeriv ℝ n (coshMulSechAdd a) ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) y)).compContinuousLinearMap
        fun _ => (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 * ‖iteratedFDeriv ℝ n (coshMulSechAdd a) (y i)‖ :=
        mul_le_mul hL (h1.trans h4) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact h2

lemma norm_diagonalMap_stdBasisVector_le_one (i : Fin 4) : ‖diagonalMap (stdBasisVector i)‖ ≤ 1 :=
  norm_diagonalMap_le _ zero_le_one fun j => by by_cases h : j = i <;> simp [stdBasisVector, h]

def frameBoundConst : ℝ := 2 + 2 * Real.exp 1 * ∑ n ∈ Finset.range 13, iteratedDerivSechConst n + Real.exp 1

lemma warpedFrame_frameBoundedOn (a b : ℝ) : FrameBoundedOn (warpedFrame a b) (ball 0 1) 12 frameBoundConst := by
  intro y hy
  have h0 := abs_apply_lt_one_of_mem_ball hy 0
  have h2 := abs_apply_lt_one_of_mem_ball hy 2
  have hS : ∀ n ≤ 12, iteratedDerivSechConst n ≤ ∑ m ∈ Finset.range 13, iteratedDerivSechConst m := fun n hn =>
    Finset.single_le_sum (fun m _ => iteratedDerivSechConst_nonneg m) (Finset.mem_range.2 (by omega))
  have hSn : 0 ≤ ∑ m ∈ Finset.range 13, iteratedDerivSechConst m := Finset.sum_nonneg fun m _ => iteratedDerivSechConst_nonneg m
  have he0 : Real.exp |y 0| ≤ Real.exp 1 := Real.exp_le_exp.2 h0.le
  have he2 : Real.exp |y 2| ≤ Real.exp 1 := Real.exp_le_exp.2 h2.le
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hep : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [Frame.coframe, (warpedFrame_isInvertible_and_inverse_eq a b y).2]
    refine (norm_diagonalMap_le _ hep.le fun i => ?_).trans
      (by unfold frameBoundConst; nlinarith [mul_nonneg (mul_nonneg zero_le_two hep.le) hSn])
    fin_cases i
    · simpa [warpedFrameDiag] using he1
    · show |(coshMulSechAdd a (y 0))⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.2 (coshMulSechAdd_pos _ _))]; exact (inv_coshMulSechAdd_le_exp_abs a _).trans he0
    · simpa [warpedFrameDiag] using he1
    · show |(coshMulSechAdd b (y 2))⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.2 (coshMulSechAdd_pos _ _))]; exact (inv_coshMulSechAdd_le_exp_abs b _).trans he2
  · intro j hj
    have e : warpedFrame a b = (fun _ => diagonalMap (stdBasisVector 0 + stdBasisVector 2)) + (fun y : RealFourSpace => coshMulSechAdd a (y 0) • diagonalMap (stdBasisVector 1)) +
        (fun y : RealFourSpace => coshMulSechAdd b (y 2) • diagonalMap (stdBasisVector 3)) := rfl
    have c1 : ContDiff ℝ ∞ (fun y : RealFourSpace => coshMulSechAdd a (y 0) • diagonalMap (stdBasisVector 1)) :=
      ((contDiff_coshMulSechAdd a).comp (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff).smul contDiff_const
    have c3 : ContDiff ℝ ∞ (fun y : RealFourSpace => coshMulSechAdd b (y 2) • diagonalMap (stdBasisVector 3)) :=
      ((contDiff_coshMulSechAdd b).comp (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff).smul contDiff_const
    have cc : ContDiff ℝ ∞ (fun _ : RealFourSpace => diagonalMap (stdBasisVector 0 + stdBasisVector 2)) := contDiff_const
    have c01 : ContDiff ℝ ∞ ((fun _ : RealFourSpace => diagonalMap (stdBasisVector 0 + stdBasisVector 2)) + (fun y : RealFourSpace => coshMulSechAdd a (y 0) • diagonalMap (stdBasisVector 1))) :=
      cc.add c1
    rw [e, iteratedFDeriv_add_apply (c01.contDiffAt.of_le (by exact_mod_cast le_top))
      (c3.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_add_apply (cc.contDiffAt.of_le (by exact_mod_cast le_top))
      (c1.contDiffAt.of_le (by exact_mod_cast le_top))]
    have hc : ‖iteratedFDeriv ℝ j (fun _ : RealFourSpace => diagonalMap (stdBasisVector 0 + stdBasisVector 2)) y‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero]
        exact norm_diagonalMap_le _ zero_le_one fun i => by fin_cases i <;> simp [stdBasisVector]
      · rw [iteratedFDeriv_const_of_ne hj0.ne']; simp
    have t1 := norm_iteratedFDeriv_coshMulSechAdd_smul_le a 0 _ (norm_diagonalMap_stdBasisVector_le_one 1) j y
    have t3 := norm_iteratedFDeriv_coshMulSechAdd_smul_le b 2 _ (norm_diagonalMap_stdBasisVector_le_one 3) j y
    have f1 := (coshMulSechAdd_le_exp_abs a (y 0)).trans he0
    have f3 := (coshMulSechAdd_le_exp_abs b (y 2)).trans he2
    have hj' := hS j hj
    have k1 : iteratedDerivSechConst j * coshMulSechAdd a (y 0) ≤ (∑ m ∈ Finset.range 13, iteratedDerivSechConst m) * Real.exp 1 :=
      mul_le_mul hj' f1 (coshMulSechAdd_pos _ _).le hSn
    have k3 : iteratedDerivSechConst j * coshMulSechAdd b (y 2) ≤ (∑ m ∈ Finset.range 13, iteratedDerivSechConst m) * Real.exp 1 :=
      mul_le_mul hj' f3 (coshMulSechAdd_pos _ _).le hSn
    calc _ ≤ ‖iteratedFDeriv ℝ j (fun _ : RealFourSpace => diagonalMap (stdBasisVector 0 + stdBasisVector 2)) y‖ +
          ‖iteratedFDeriv ℝ j (fun y : RealFourSpace => coshMulSechAdd a (y 0) • diagonalMap (stdBasisVector 1)) y‖ +
          ‖iteratedFDeriv ℝ j (fun y : RealFourSpace => coshMulSechAdd b (y 2) • diagonalMap (stdBasisVector 3)) y‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ frameBoundConst := by unfold frameBoundConst; nlinarith
end BranchedChartPullback
end MonopoleEquations
