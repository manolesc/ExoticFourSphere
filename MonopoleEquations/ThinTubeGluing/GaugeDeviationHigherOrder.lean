import MonopoleEquations.ThinTubeGluing.GaugeDeviationZerothOrder
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeDeviationBounds

variable {r s : ℕ}

theorem norm_iteratedFDeriv_le_one_add_of_sub_const (hN : FactorwiseNormalizeIsSmoothRetraction) {V : Set RealFourSpace} (hV : IsOpen V) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g V)
    (γ : GaugeAmbientAlgebra r s) {x : RealFourSpace} (hx : x ∈ V) {j : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun y => g y - γ) x‖ ≤ B) :
    ∀ m ≤ j, ‖iteratedFDeriv ℝ m g x‖ ≤ 1 + B := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [norm_iteratedFDeriv_zero]; linarith [norm_le_one_of_isSmoothUnitaryOn hN hg hx]
  · have h := hw m hm
    rw [show (fun y => g y - γ) = g - fun _ => γ from rfl,
      iteratedFDeriv_sub_apply (contDiffAt_of_contDiffOn_isOpen hV hg.contDiffOn hx m) contDiffAt_const,
      iteratedFDeriv_const_of_ne hm0.ne', Pi.zero_apply, sub_zero] at h
    linarith

theorem gaugeDeviationBound_succ (hGC : CurvatureGaugeCovariant) (hN : FactorwiseNormalizeIsSmoothRetraction) {e : Frame} {U K : Set RealFourSpace} {A : GaugePotential r s} {k : ℕ}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) {M : ℝ} (hM : CoefficientBounds e A K k M) {j : ℕ}
    (hj : j ≤ k) {C : ℝ} (hC0 : 0 ≤ C) (hC : GaugeDeviationBound e A K U k j C) :
    GaugeDeviationBound e A K U k (j + 1)
      (C + 4 * (2 ^ j * M * (2 ^ j * (2 * C * M + M * (1 + C))))) := by
  intro V g γ x₀ η hV hKV hVU hg hγ hx₀ h0 hη ha x hx m hm
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h0
  have hM0 := hM.bound_nonneg
  have hIH := hC V g γ x₀ η hV hKV hVU hg hγ hx₀ h0 hη ha
  have hxV := hKV hx
  have hextra : 0 ≤ 4 * (2 ^ j * M * (2 ^ j * (2 * C * M + M * (1 + C)))) := by positivity
  rcases Nat.lt_or_eq_of_le hm with hlt | rfl
  · have := hIH x hx m (Nat.lt_succ_iff.mp hlt)
    nlinarith
  rw [← norm_iteratedFDeriv_fderiv,
    iteratedFDeriv_eq_of_eqOn_isOpen hV (fun y hy => fderiv_sub_const_eq_sum_shiftedFrameDeriv hGC he hA hV hVU hg hγ hy) hxV j]
  have hw := contDiffOn_sub_const hg γ
  have hwj : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => g y - γ) x‖ ≤ C * η := hIH x hx
  have hgj : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ 1 + C := by
    have := norm_iteratedFDeriv_le_one_add_of_sub_const hN hV hg γ hxV (mul_nonneg hC0 hη0) hwj
    intro i hi; have := this i hi; nlinarith
  have hZ : ∀ i : Fin 4, ∀ m ≤ j, ‖iteratedFDeriv ℝ m (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i) x‖ ≤
      2 ^ j * ((2 * C * M + M * (1 + C)) * η) := by
    intro i m hmj
    have hq := (contDiffOn_potentialComponent hA i).mono hVU
    have hqj : ∀ l ≤ m, ‖iteratedFDeriv ℝ l (potentialComponent A i) x‖ ≤ M :=
      fun l hl => hM.norm_iteratedFDeriv_potentialComponent_le i x hx l (hl.trans (hmj.trans hj))
    have hwm : ∀ l ≤ m, ‖iteratedFDeriv ℝ l (fun y => g y - γ) x‖ ≤ C * η :=
      fun l hl => hwj l (hl.trans hmj)
    have hgm : ∀ l ≤ m, ‖iteratedFDeriv ℝ l g x‖ ≤ 1 + C := fun l hl => hgj l (hl.trans hmj)
    have hRa := contDiffOn_componentToGaugeAlgebra_gaugeTransformSub hGC he hA hV hVU hg i
    have hRm : ∀ l ≤ m, ‖iteratedFDeriv ℝ l (fun y => componentToGaugeAlgebra i (gaugeTransformSub e g A y)) x‖ ≤ M * η := by
      intro l hl
      refine (norm_iteratedFDeriv_continuousLinearMap_comp_le (componentToGaugeAlgebra i) hV (contDiffOn_gaugeTransformSub hGC he hA hV hVU hg) hxV l).trans ?_
      exact mul_le_mul (hM.norm_componentToGaugeAlgebra_le i) (ha x hx l (hl.trans (hmj.trans hj))) (norm_nonneg _) hM0
    have e1 := norm_iteratedFDeriv_mul_le_two_pow_mul hV hw hq hxV hwm hqj
    have e2 := norm_iteratedFDeriv_mul_le_two_pow_mul hV hq hw hxV hqj hwm
    have e3 := norm_iteratedFDeriv_mul_le_two_pow_mul hV hRa hg.contDiffOn hxV hRm hgm
    have s1 := norm_iteratedFDeriv_sub_le hV (hw.mul hq) (hq.mul hw) hxV m
    have s2 := norm_iteratedFDeriv_sub_le hV ((hw.mul hq).sub (hq.mul hw)) (hRa.mul hg.contDiffOn) hxV m
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hmj
    have hbr : 0 ≤ (2 * C * M + M * (1 + C)) * η := by positivity
    have : ‖iteratedFDeriv ℝ m (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i) x‖ ≤
        2 ^ m * ((2 * C * M + M * (1 + C)) * η) := by
      unfold shiftedFrameDeriv
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hpow hbr)
  refine (norm_iteratedFDeriv_sum_le hV Finset.univ (fun i => ?_) hxV j).trans ?_
  · exact ((contDiffOn_coframeComponentSmulRight he i).mono hVU).clm_apply (contDiffOn_shiftedFrameDeriv hGC he hA hV hVU hg γ i)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ‖iteratedFDeriv ℝ j (fun y => coframeComponentSmulRight e i y (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i y)) x‖ ≤
        2 ^ j * M * (2 ^ j * ((2 * C * M + M * (1 + C)) * η)) := fun i _ =>
    norm_iteratedFDeriv_clm_apply_le hV ((contDiffOn_coframeComponentSmulRight he i).mono hVU) (contDiffOn_shiftedFrameDeriv hGC he hA hV hVU hg γ i) hxV
      (fun l hl => hM.norm_iteratedFDeriv_frameCoeff_le i x hx l (hl.trans hj)) (hZ i)
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCη : 0 ≤ C * η := mul_nonneg hC0 hη0
  push_cast
  nlinarith

end GaugeDeviationBounds
end MonopoleEquations
