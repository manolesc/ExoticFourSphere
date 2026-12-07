import MonopoleEquations.ThinTubeGluing.GaugeDeviationCoefficientBounds
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeDeviationBounds

variable {r s : ℕ}

theorem exists_gaugeDeviationBound_zero (hGC : CurvatureGaugeCovariant) (hN : FactorwiseNormalizeIsSmoothRetraction) {e : Frame} {U K : Set RealFourSpace} {A : GaugePotential r s} {k : ℕ}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hKc : Convex ℝ K) {M : ℝ}
    (hM : CoefficientBounds e A K k M) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) :
    ∃ C, 0 ≤ C ∧ GaugeDeviationBound e A K U k 0 C := by
  set K1 : ℝ := 8 * M ^ 2 * D + 1 with hK1
  have hMD : 0 ≤ M ^ 2 * D := mul_nonneg (sq_nonneg M) hD0
  have hK1p : 0 < K1 := by rw [hK1]; linarith
  have hexp : 1 ≤ Real.exp K1 := by linarith [Real.add_one_le_exp K1]
  refine ⟨Real.exp K1 + 4 * M ^ 2 * D / K1 * (Real.exp K1 - 1), ?_, ?_⟩
  · have : 0 ≤ 4 * M ^ 2 * D / K1 := div_nonneg (by linarith) hK1p.le
    nlinarith [Real.exp_pos K1]
  intro V g γ x₀ η hV hKV hVU hg hγ hx₀ h0 hη ha x hx m hm
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  rw [norm_iteratedFDeriv_zero]
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h0
  have ha0 : ∀ y ∈ K, ‖gaugeTransformSub e g A y‖ ≤ η := by
    intro y hy
    have := ha y hy 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at this
  set w : RealFourSpace → GaugeAmbientAlgebra r s := fun z => g z - γ with hw
  set L : ℝ → RealFourSpace := fun t => x₀ + t • (x - x₀) with hLdef
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ K := fun t ht => hKc.add_smul_sub_mem hx₀ hx ht
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => w (L t)) (fderiv ℝ w (L t) (x - x₀)) t := by
    intro t ht
    have hwd : DifferentiableAt ℝ w (L t) :=
      (contDiffAt_of_contDiffOn_isOpen hV (contDiffOn_sub_const hg γ) (hKV (hL t ht)) 1).differentiableAt (by simp)
    have hl0 : HasDerivAt (fun t : ℝ => t • (x - x₀)) (x - x₀) t := by
      simpa using (hasDerivAt_id t).smul_const (x - x₀)
    have hl : HasDerivAt L (x - x₀) t := hl0.const_add x₀
    exact hwd.hasFDerivAt.comp_hasDerivAt t hl
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ w (L t) (x - x₀)‖ ≤ K1 * ‖w (L t)‖ + 4 * M ^ 2 * D * η := by
    intro t ht
    have hLt := hL t (Ico_subset_Icc_self ht)
    have h1 := norm_fderiv_sub_const_le hGC hN hM he hA hV hVU hg hγ hLt (hKV hLt) (ha0 _ hLt)
    have h2 := hD x hx x₀ hx₀
    have h3 : ‖fderiv ℝ w (L t) (x - x₀)‖ ≤ 4 * (M * (2 * M * ‖w (L t)‖ + M * η)) * D :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hM.bound_nonneg
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.bound_nonneg) (norm_nonneg _))
            (mul_nonneg hM.bound_nonneg hη0)))))
    have h4 := norm_nonneg (w (L t))
    have h5 : 0 ≤ M ^ 2 * D * ‖w (L t)‖ := mul_nonneg hMD h4
    nlinarith
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => w (L t))
    (f' := fun t => fderiv ℝ w (L t) (x - x₀)) (δ := η) (K := K1) (ε := 4 * M ^ 2 * D * η)
    (a := 0) (b := 1) (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdiff t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa [hLdef, hw] using h0) hbound 1 ⟨zero_le_one, le_rfl⟩
  have hL1 : L 1 = x := by simp [hLdef]
  simp only [hL1] at key
  refine key.trans (le_of_eq ?_)
  rw [gronwallBound, if_neg hK1p.ne']
  ring_nf

end GaugeDeviationBounds
end MonopoleEquations
