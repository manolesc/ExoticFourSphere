import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
open scoped Topology RealInnerProductSpace ContDiff ENNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exp_neg_mul_norm_sq_le_add_integral (U : Set RealFourSpace) (hU : IsOpen U) (ξ : RealFourSpace → W) (hξ : ContDiffOn ℝ 1 ξ U) (g : RealFourSpace → ℝ)
    (hg : ContinuousOn g U) (L : ℝ) (hL : 0 ≤ L) (x y : RealFourSpace)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, y + t • (x - y) ∈ U)
    (hg0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g (y + t • (x - y)))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, 2 * ⟪ξ (y + t • (x - y)), fderiv ℝ ξ (y + t • (x - y)) (x - y)⟫ ≤
      L * (g (y + t • (x - y)) + ‖ξ (y + t • (x - y))‖ ^ 2)) :
    Real.exp (-L) * ‖ξ x‖ ^ 2 ≤ ‖ξ y‖ ^ 2 + L * ∫ t in (0:ℝ)..1, g (y + t • (x - y)) := by
  set γ : ℝ → RealFourSpace := fun t => y + t • (x - y) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγd : ∀ t, HasDerivAt γ (x - y) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const (x - y)).const_add y
    simp only [one_smul] at h
    exact h
  have hD : ContinuousOn (fderiv ℝ ξ) U := hξ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ z ∈ U, HasFDerivAt ξ (fderiv ℝ ξ z) z := fun z hz =>
    ((hξ.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  set ψ' : ℝ → ℝ := fun t => Real.exp (-L * t) * (2 * ⟪ξ (γ t), fderiv ℝ ξ (γ t) (x - y)⟫) +
      Real.exp (-L * t) * (-L) * ‖ξ (γ t)‖ ^ 2 with hψ'
  have hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => Real.exp (-L * t) * ‖ξ (γ t)‖ ^ 2) (ψ' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun t => Real.exp (-L * t)) (Real.exp (-L * t) * (-L)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-L)).exp
    have h2 : HasDerivAt (fun t => ξ (γ t)) (fderiv ℝ ξ (γ t) (x - y)) t :=
      (hdiff _ (hseg t ht)).comp_hasDerivAt t (hγd t)
    have h3 := h2.norm_sq
    refine (h1.mul h3).congr_deriv ?_
    rw [hψ']; ring
  have hcont : ContinuousOn ψ' (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hξγ : ContinuousOn (fun t => ξ (γ t)) (Icc 0 1) :=
      hξ.continuousOn.comp hγc.continuousOn (fun t ht => hseg t ht)
    have hDγ : ContinuousOn (fun t => fderiv ℝ ξ (γ t)) (Icc 0 1) :=
      hD.comp hγc.continuousOn (fun t ht => hseg t ht)
    have : ContinuousOn (fun t => fderiv ℝ ξ (γ t) (x - y)) (Icc 0 1) :=
      hDγ.clm_apply continuousOn_const
    have hexp : ContinuousOn (fun t : ℝ => Real.exp (-L * t)) (Icc 0 1) := by fun_prop
    exact (hexp.mul (continuousOn_const.mul (hξγ.inner this))).add
      ((hexp.mul continuousOn_const).mul (hξγ.norm.pow 2))
  have hgc : ContinuousOn (fun t => g (γ t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hg.comp hγc.continuousOn (fun t ht => hseg t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)
  have hmono : ∫ t in (0:ℝ)..1, ψ' t ≤ ∫ t in (0:ℝ)..1, L * g (γ t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable
      (hgc.intervalIntegrable.const_mul L) fun t ht => ?_
    have hb' := hb t ht
    have he : 0 < Real.exp (-L * t) := Real.exp_pos _
    have he1 : Real.exp (-L * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hgt := hg0 t ht
    simp only [hψ']
    have : Real.exp (-L * t) * (L * g (γ t)) ≤ L * g (γ t) := by
      have : 0 ≤ L * g (γ t) := mul_nonneg hL hgt
      nlinarith
    nlinarith
  rw [hFTC, intervalIntegral.integral_const_mul] at hmono
  simp only [γ, mul_one, mul_zero, Real.exp_zero, one_mul, zero_smul, add_zero, one_smul,
    add_sub_cancel] at hmono
  linarith

end MonopoleEquations.CovariantJetNormEstimates
