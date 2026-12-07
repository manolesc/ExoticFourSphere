import MonopoleEquations.CuspNeckDensities.SymmetricTransitionIntegral
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.RegularizedMaxConstruction
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma isSmoothPositivePart_transitionIntegral : IsSmoothPositivePart transitionIntegral where
  contDiff := contDiff_transitionIntegral
  eq_zero_of_le_neg_one := fun _ hs => transitionIntegral_of_le_neg_one hs
  eq_self_of_one_le := fun _ hs => transitionIntegral_of_one_le hs
  deriv_nonneg_and_le_one := fun s => by rw [deriv_transitionIntegral]; exact ⟨symmetricTransition_nonneg s, symmetricTransition_le_one s⟩
  deriv_deriv_nonneg := fun s => by rw [deriv_transitionIntegral]; exact monotone_symmetricTransition.deriv_nonneg

lemma isSmoothNear_regularizedMax_and_min_le_traceSecondDeriv (hL : TraceSecondDerivRules) {ρ : ℝ → ℝ} (hρ : IsSmoothPositivePart ρ) {u v : ℂ → ℝ} {z : ℂ}
    (hu : IsSmoothNear u z) (hv : IsSmoothNear v z) : IsSmoothNear (fun y => regularizedMax ρ (u y) (v y)) z ∧
    min (traceSecondDeriv u z) (traceSecondDeriv v z) ≤ traceSecondDeriv (fun y => regularizedMax ρ (u y) (v y)) z := by
  have hw : IsSmoothNear (fun y => v y - u y) z := (hv.and hu).mono fun y h => h.1.sub h.2
  have hρw : IsSmoothNear (fun y => ρ (v y - u y)) z :=
    hw.mono fun y h => (hρ.contDiff.contDiffAt).comp y h
  have hF : IsSmoothNear ρ (v z - u z) := Eventually.of_forall fun y => hρ.contDiff.contDiffAt
  refine ⟨(hu.and hρw).mono fun y h => h.1.add h.2, ?_⟩
  have e1 : traceSecondDeriv (fun y => u y + ρ (v y - u y)) z = traceSecondDeriv u z + traceSecondDeriv (fun y => ρ (v y - u y)) z :=
    (hL.traceSecondDeriv_add_sub hu hρw).1
  have e2 : traceSecondDeriv (fun y => ρ (v y - u y)) z = deriv ρ (v z - u z) * traceSecondDeriv (fun y => v y - u y) z +
      deriv (deriv ρ) (v z - u z) * gradNormSq (fun y => v y - u y) z := (hL.traceSecondDeriv_comp hw hF).1
  have e3 : traceSecondDeriv (fun y => v y - u y) z = traceSecondDeriv v z - traceSecondDeriv u z := (hL.traceSecondDeriv_add_sub hv hu).2
  have hg := (hL.abs_traceSecondDeriv_le (fun y => v y - u y) z).2.1
  have ha := hρ.deriv_nonneg_and_le_one (v z - u z)
  have hb := hρ.deriv_deriv_nonneg (v z - u z)
  show min (traceSecondDeriv u z) (traceSecondDeriv v z) ≤ traceSecondDeriv (fun y => u y + ρ (v y - u y)) z
  rw [e1, e2, e3]
  have m1 := min_le_left (traceSecondDeriv u z) (traceSecondDeriv v z)
  have m2 := min_le_right (traceSecondDeriv u z) (traceSecondDeriv v z)
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 m1), mul_nonneg ha.1 (sub_nonneg.2 m2),
    mul_nonneg hb hg]

lemma continuous_expNegInv : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous

lemma expNegInv_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · norm_num
  · have : 0 < x := lt_of_not_ge h
    exact Real.exp_le_one_iff.2 (by have := inv_pos.2 this; linarith)

lemma deriv_expNegInv_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  have heq : expNegInvGlue =ᶠ[𝓝 t] fun x => Real.exp (-x⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx => by simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hx)]
  have hd : HasDerivAt (fun x => Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) t :=
    ((hasDerivAt_inv ht.ne').neg).exp
  rw [(hd.congr_of_eventuallyEq heq).deriv, neg_neg]
  exact mul_pos (Real.exp_pos _) (by positivity)

def integralExpNegInv (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, expNegInvGlue x

lemma hasDerivAt_integralExpNegInv (t : ℝ) : HasDerivAt integralExpNegInv (expNegInvGlue t) t :=
  (continuous_expNegInv.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma deriv_integralExpNegInv : deriv integralExpNegInv = expNegInvGlue := funext fun t => (hasDerivAt_integralExpNegInv t).deriv

lemma differentiable_integralExpNegInv : Differentiable ℝ integralExpNegInv := fun t => (hasDerivAt_integralExpNegInv t).differentiableAt

lemma isSmoothConvexRamp_integralExpNegInv : IsSmoothConvexRamp integralExpNegInv where
  contDiff := contDiff_infty_iff_deriv.2 ⟨differentiable_integralExpNegInv, by rw [deriv_integralExpNegInv]; exact expNegInvGlue.contDiff⟩
  eq_zero_of_nonpos := fun t ht => by
    have : ∫ x in (0 : ℝ)..t, expNegInvGlue x = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_ge ht] at hx; exact expNegInvGlue.zero_of_nonpos hx.2
    unfold integralExpNegInv; rw [this]; simp
  deriv_nonneg_and_le_one := fun t => by rw [deriv_integralExpNegInv]; exact ⟨expNegInvGlue.nonneg t, expNegInv_le_one t⟩
  deriv_deriv_nonneg_and_pos_of_pos := fun t => by rw [deriv_integralExpNegInv]; exact ⟨expNegInvGlue.monotone.deriv_nonneg, deriv_expNegInv_pos⟩
  nonneg_and_le_self := fun t ht => by
    have h0 : integralExpNegInv 0 = 0 := by simp [integralExpNegInv]
    have hm : Monotone integralExpNegInv := monotone_of_deriv_nonneg differentiable_integralExpNegInv fun x => by
      rw [deriv_integralExpNegInv]; exact expNegInvGlue.nonneg x
    have ha : Antitone fun x => integralExpNegInv x - x := by
      have h : ∀ x, HasDerivAt (fun x => integralExpNegInv x - x) (expNegInvGlue x - 1) x :=
        fun x => (hasDerivAt_integralExpNegInv x).sub (hasDerivAt_id x)
      exact antitone_of_deriv_nonpos (fun x => (h x).differentiableAt)
        fun x => by rw [(h x).deriv]; linarith [expNegInv_le_one x]
    have h1 := hm ht
    have h2 := ha ht
    simp only [h0, sub_zero] at h1 h2
    constructor <;> linarith

def twoTransitionIntegralSub (x : ℝ) : ℝ := 2 * transitionIntegral x - x

lemma hasDerivAt_twoTransitionIntegralSub (x : ℝ) : HasDerivAt twoTransitionIntegralSub (2 * symmetricTransition x - 1) x :=
  ((hasDerivAt_transitionIntegral x).const_mul 2).sub (hasDerivAt_id x)

lemma deriv_twoTransitionIntegralSub : deriv twoTransitionIntegralSub = fun x => 2 * symmetricTransition x - 1 := funext fun x => (hasDerivAt_twoTransitionIntegralSub x).deriv

lemma deriv_deriv_twoTransitionIntegralSub (x : ℝ) : deriv (deriv twoTransitionIntegralSub) x = 2 * deriv symmetricTransition x := by
  rw [deriv_twoTransitionIntegralSub]; exact (((differentiable_symmetricTransition x).hasDerivAt.const_mul 2).sub_const 1).deriv

lemma exists_forall_deriv_symmetricTransition_le : ∃ C, ∀ x, deriv symmetricTransition x ≤ C := by
  have hc : Continuous (deriv symmetricTransition) := contDiff_symmetricTransition.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-1 : ℝ) 1))
  refine ⟨max C 0, fun x => ?_⟩
  rcases lt_or_ge x (-1) with h | h
  · have : symmetricTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => symmetricTransition_of_le_neg_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]; exact le_max_right _ _
  rcases lt_or_ge 1 x with h' | h'
  · have : symmetricTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds h') fun y hy => symmetricTransition_of_one_le (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]; exact le_max_right _ _
  · have := hC x ⟨h, h'⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))

lemma isSmoothAbs_twoTransitionIntegralSub : IsSmoothAbs twoTransitionIntegralSub where
  contDiff := (contDiff_const.mul contDiff_transitionIntegral).sub contDiff_id
  apply_neg := fun x => by have := transitionIntegral_sub_transitionIntegral_neg x; simp only [twoTransitionIntegralSub]; linarith
  eq_abs_of_one_le_abs := fun x hx => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx ⊢; simp only [twoTransitionIntegralSub, transitionIntegral_of_one_le hx]; ring
    · rw [abs_of_nonpos h] at hx ⊢; simp only [twoTransitionIntegralSub, transitionIntegral_of_le_neg_one (by linarith : x ≤ -1)]; ring
  abs_bounds_and_deriv_bounds := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := transitionIntegral_nonneg_and_self_le x
      simp only [twoTransitionIntegralSub]
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    · have := two_mul_transitionIntegral_le x; simp only [twoTransitionIntegralSub]; linarith
    · rw [deriv_twoTransitionIntegralSub]; exact abs_le.2 ⟨by linarith [symmetricTransition_nonneg x], by linarith [symmetricTransition_le_one x]⟩
    · rw [deriv_deriv_twoTransitionIntegralSub]; exact mul_nonneg (by norm_num) monotone_symmetricTransition.deriv_nonneg
  deriv_deriv_bddAbove := by
    obtain ⟨C, hC⟩ := exists_forall_deriv_symmetricTransition_le
    exact ⟨2 * C, fun x => by rw [deriv_deriv_twoTransitionIntegralSub]; linarith [hC x]⟩

end MonopoleEquations.RegularizedMaxConstruction
