import MonopoleEquations.APrioriEstimates.CutoffFunctionsAndDivergenceBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

structure PointwiseEnergyInequalities (k c δ t h p nu du na da nc dc nτ : ℝ) : Prop where
  t_nonneg : 0 ≤ t
  h_nonneg : 0 ≤ h
  p_nonneg : 0 ≤ p
  t_sq_le : t ^ 2 ≤ k * du + c
  nu_le : nu ≤ k * δ * t
  ntau_le : nτ ≤ 2 * t * h
  le_da : h ^ 2 / 2 - k * p ^ 2 - k * t ^ 4 - c * (1 + t ^ 2) ≤ da
  na_le : na ≤ t * (h + k * p + c * (1 + t))
  p_sq_div_four_le : p ^ 2 / 4 ≤ dc + c + k * t ^ 4
  nc_le : nc ≤ k * (p + c) * t

section
variable {k c δ t h p nu du na da nc dc nτ χ lam g : ℝ}

theorem cutoff_sq_mul_gradient_sq_le (H : PointwiseEnergyInequalities k c δ t h p nu du na da nc dc nτ) (hk : 1 ≤ k) (hc : 1 ≤ c) (χ0 : 0 ≤ χ) (χ1 : χ ≤ 1)
    (l0 : 0 ≤ lam) (n0 : 0 ≤ nu) (hg : g ≤ 2 * χ * lam) :
    χ ^ 2 * t ^ 2 ≤ 2 * k * (χ ^ 2 * du - g * nu) + 4 * k ^ 4 * δ ^ 2 * lam ^ 2 + 2 * c := by
  have a := mul_le_mul_of_nonneg_left (mul_le_mul hg H.nu_le n0 (by positivity)) (by positivity : 0 ≤ k)
  have b := mul_le_mul_of_nonneg_left H.t_sq_le (sq_nonneg χ)
  have d : χ ^ 2 * c ≤ 1 * c := by gcongr; nlinarith
  nlinarith [sq_nonneg (χ * t - 2 * k ^ 2 * δ * lam)]

theorem cutoff_pow_four_mul_gradient_pow_four_le (H : PointwiseEnergyInequalities k c δ t h p nu du na da nc dc nτ) (hk : 1 ≤ k) (hc : 1 ≤ c) (χ0 : 0 ≤ χ) (χ1 : χ ≤ 1)
    (l0 : 0 ≤ lam) (n0 : 0 ≤ nu) (hg : g ≤ 4 * χ ^ 3 * lam * t ^ 2 + χ ^ 4 * (2 * t * h)) :
    χ ^ 4 * t ^ 4 ≤ 2 * k * (χ ^ 4 * t ^ 2 * du - g * nu) + 2 * c * (χ ^ 2 * t ^ 2) +
      32 * k ^ 4 * δ ^ 2 * (lam ^ 2 * (χ ^ 2 * t ^ 2) + χ ^ 4 * h ^ 2) := by
  have t0 := H.t_nonneg
  have h0 := H.h_nonneg
  have a := mul_le_mul_of_nonneg_left (mul_le_mul hg H.nu_le n0 (by positivity)) (by positivity : 0 ≤ k)
  have b := mul_le_mul_of_nonneg_left H.t_sq_le (by positivity : 0 ≤ χ ^ 4 * t ^ 2)
  have d : χ ^ 2 * (c * (χ ^ 2 * t ^ 2)) ≤ 1 * (c * (χ ^ 2 * t ^ 2)) := by gcongr; nlinarith
  have s1 := sq_nonneg (χ ^ 2 * t ^ 2 - k ^ 2 * δ * (4 * (χ * lam * t) + 2 * (χ ^ 2 * h)))
  have s2 := sq_nonneg (k ^ 2 * δ * (4 * (χ * lam * t) - 2 * (χ ^ 2 * h)))
  have s3 := sq_nonneg (k ^ 2 * δ * (χ ^ 2 * h))
  nlinarith

theorem cutoff_pow_four_mul_secondCovariantDeriv_sq_le (H : PointwiseEnergyInequalities k c δ t h p nu du na da nc dc nτ) (hk : 1 ≤ k) (hc : 1 ≤ c) (χ0 : 0 ≤ χ) (χ1 : χ ≤ 1)
    (l0 : 0 ≤ lam) (n0 : 0 ≤ na) (hg : g ≤ 4 * χ ^ 3 * lam) :
    χ ^ 4 * h ^ 2 ≤ 4 * (χ ^ 4 * da - g * na) +
      76 * k * (χ ^ 4 * p ^ 2 + χ ^ 4 * t ^ 4 + lam ^ 2 * (χ ^ 2 * t ^ 2)) +
      36 * c ^ 2 * (1 + χ ^ 2 * t ^ 2) := by
  have t0 := H.t_nonneg
  have a := mul_le_mul hg H.na_le n0 (by positivity)
  have b := mul_le_mul_of_nonneg_left H.le_da (by positivity : 0 ≤ χ ^ 4)
  have c2 : χ ^ 2 ≤ 1 := by nlinarith
  have c4 : χ ^ 4 ≤ χ ^ 2 := by nlinarith [sq_nonneg χ]
  have d : χ ^ 4 * (1 + t ^ 2) ≤ 1 + χ ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  have d1 : c * (χ ^ 4 * (1 + t ^ 2)) ≤ c ^ 2 * (1 + χ ^ 2 * t ^ 2) := by
    gcongr; nlinarith
  have d2 : c ^ 2 * (χ ^ 4 * (1 + t) ^ 2) ≤ c ^ 2 * (2 * (1 + χ ^ 2 * t ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    nlinarith [mul_nonneg (pow_nonneg χ0 4) (sq_nonneg (1 - t))]
  have s1 := sq_nonneg (χ ^ 2 * h - 8 * (χ * lam * t))
  have s2 := mul_nonneg (by positivity : 0 ≤ k) (sq_nonneg (χ ^ 2 * p - χ * lam * t))
  have s3 := sq_nonneg (χ * lam * t - 2 * c * χ ^ 2 * (1 + t))
  have s4 := mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (χ * lam * t))
  have s5 := mul_nonneg (by positivity : 0 ≤ k) (sq_nonneg (χ ^ 2 * p))
  have hkχt := mul_nonneg (by positivity : 0 ≤ k) (sq_nonneg (χ ^ 2 * t ^ 2))
  nlinarith

theorem cutoff_pow_four_mul_curvature_sq_le (H : PointwiseEnergyInequalities k c δ t h p nu du na da nc dc nτ) (hk : 1 ≤ k) (hc : 1 ≤ c) (χ0 : 0 ≤ χ) (χ1 : χ ≤ 1)
    (l0 : 0 ≤ lam) (n0 : 0 ≤ nc) (hg : g ≤ 4 * χ ^ 3 * lam) :
    χ ^ 4 * p ^ 2 ≤ 8 * (χ ^ 4 * dc - g * nc) + 8 * k * (χ ^ 4 * t ^ 4) +
      288 * k ^ 2 * (lam ^ 2 * (χ ^ 2 * t ^ 2)) + 16 * c ^ 2 := by
  have a := mul_le_mul hg H.nc_le n0 (by positivity)
  have b := mul_le_mul_of_nonneg_left H.p_sq_div_four_le (by positivity : 0 ≤ χ ^ 4)
  have c4 : χ ^ 4 ≤ 1 := pow_le_one₀ χ0 χ1
  have d1 : χ ^ 4 * c ≤ 1 * c ^ 2 := by gcongr; nlinarith
  have d2 : χ ^ 4 * c ^ 2 ≤ 1 * c ^ 2 := by gcongr
  have s1 := sq_nonneg (χ ^ 2 * p - 16 * k * (χ * lam * t))
  have s2 := sq_nonneg (2 * k * (χ * lam * t) - c * χ ^ 2)
  nlinarith

theorem curvature_le_of_coupled_estimates {ε S X Y P D2 D3 D4 Z : ℝ} (hk : 1 ≤ k) (hc : 1 ≤ c) (ε0 : 0 ≤ ε) (hε : 2432 * k ^ 2 * ε ≤ 1)
    (S0 : 0 ≤ S) (X0 : 0 ≤ X) (P0 : 0 ≤ P) (Z0 : 0 ≤ Z)
    (h2 : X ≤ 2 * k * D2 + 2 * c * S + ε * (Z + Y))
    (h3 : Y ≤ 4 * D3 + 76 * k * (P + X + Z) + 36 * c ^ 2 * (1 + S))
    (h4 : P ≤ 8 * D4 + 8 * k * X + 288 * k ^ 2 * Z + 16 * c ^ 2) :
    P ≤ 16 * D4 + 64 * k ^ 2 * D2 + 128 * k * ε * D3 + 580 * k ^ 2 * Z + 33 * c ^ 2 +
      65 * k * c ^ 2 * S := by
  have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * k)
  have a3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * k * ε)
  have b1 := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ P + X + Z)
  have e1 : 2432 * k * ε ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hk) (by positivity : 0 ≤ k * ε)]
  have b2 := mul_le_mul_of_nonneg_right e1 Z0
  have b3 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ c ^ 2 * (1 + S))
  have b4 := mul_le_mul_of_nonneg_right hk X0
  have b5 := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 2)) Z0
  have b6 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ k * c * S)
  have b7 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ c ^ 2 * S)
  nlinarith [sq_nonneg c]

theorem cutoff_constants_le_of_one_le (hk : 1 ≤ k) (hc : 1 ≤ c) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    (580 * k ^ 2 * lam ^ 2 + 65 * k * c ^ 2) * (4 * k ^ 4 * δ ^ 2 * lam ^ 2 + 2 * c) + 33 * c ^ 2 ≤
      2320 * k ^ 6 * δ ^ 2 * lam ^ 4 + 1420 * (k ^ 5 * c ^ 3) * (1 + lam ^ 2) := by
  have c23 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)
  have a1 : k ^ 5 * c ^ 2 * δ ^ 2 * lam ^ 2 ≤ k ^ 5 * c ^ 3 * 1 * lam ^ 2 := by
    gcongr; exact pow_le_one₀ δ0 δ1
  have a2 : k ^ 2 * c ^ 1 * lam ^ 2 ≤ k ^ 5 * c ^ 3 * lam ^ 2 := by
    gcongr <;> first | assumption | norm_num
  have a3 : k ^ 1 * c ^ 3 ≤ k ^ 5 * c ^ 3 := by gcongr <;> first | assumption | norm_num
  have a4 : 1 * c ^ 2 ≤ k ^ 5 * c ^ 3 := by gcongr; exact one_le_pow₀ hk
  nlinarith [sq_nonneg c]
end

theorem leDivergence_cutoff_pow_four_mul_curvature_sq_sub [Fact ScalarIdentities] {e : Frame} {U S B : Set RealFourSpace} {χ τ t h p : RealFourSpace → ℝ} {Ju Ja Jc : RealFourSpace → RealFourSpace}
    {k c δ lam v : ℝ} (he : e.IsSmoothOn U) (hC : IsCutoffFunction e U S B χ lam v) (l0 : 0 ≤ lam) (hk : 1 ≤ k)
    (hc : 1 ≤ c) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : 2432 * k ^ 2 * (32 * k ^ 4 * δ ^ 2) ≤ 1)
    (sτ : ContDiffOn ℝ ∞ τ U) (su : ContDiffOn ℝ ∞ Ju U) (sa : ContDiffOn ℝ ∞ Ja U)
    (sc : ContDiffOn ℝ ∞ Jc U) (hτ : ∀ y, τ y = t y ^ 2)
    (H : ∀ y ∈ U, PointwiseEnergyInequalities k c δ (t y) (h y) (p y) ‖Ju y‖ (divergence e (0 : Connection ℝ) Ju y) ‖Ja y‖
      (divergence e (0 : Connection ℝ) Ja y) ‖Jc y‖ (divergence e (0 : Connection ℝ) Jc y) ‖covariantDeriv e (0 : Connection ℝ) τ y‖) :
    LeDivergenceOfSupportedField e U S fun y => χ y ^ 4 * p y ^ 2 -
      (2320 * k ^ 6 * δ ^ 2 * lam ^ 4 + 1420 * (k ^ 5 * c ^ 3) * (1 + lam ^ 2)) := by
  have hS := hC.support_subset
  have s1 : ContDiffOn ℝ ∞ χ U := hC.contDiff.contDiffOn
  have s2 : ContDiffOn ℝ ∞ (fun y => χ y * χ y) U := s1.mul s1
  have s4 : ContDiffOn ℝ ∞ (fun y => χ y * χ y * (χ y * χ y)) U := s2.mul s2
  have s5 : ContDiffOn ℝ ∞ (fun y => χ y * χ y * (χ y * χ y) * τ y) U := s4.mul sτ
  have D1 := leDivergence_mul_divergence_sub_norm_mul_norm he hS s2 su fun y _ hy => by simp [hC.eq_zero_of_notMem y hy]
  have D2 := leDivergence_mul_divergence_sub_norm_mul_norm he hS s5 su fun y _ hy => by simp [hC.eq_zero_of_notMem y hy]
  have D3 := leDivergence_mul_divergence_sub_norm_mul_norm he hS s4 sa fun y _ hy => by simp [hC.eq_zero_of_notMem y hy]
  have D4 := leDivergence_mul_divergence_sub_norm_mul_norm he hS s4 sc fun y _ hy => by simp [hC.eq_zero_of_notMem y hy]
  refine ((((D4.const_mul (s := 16) (by norm_num)).add he hS (D2.const_mul (s := 64 * k ^ 2) (by positivity))).add
    he hS (D3.const_mul (s := 128 * k * (32 * k ^ 4 * δ ^ 2)) (by positivity))).add he hS
    (D1.const_mul (s := (580 * k ^ 2 * lam ^ 2 + 65 * k * c ^ 2) * (2 * k)) (by positivity))).mono
    fun y hy => ?_
  have hy' := hS hy
  obtain ⟨χ0, χ1⟩ := hC.nonneg_and_le_one y
  have g1 := hC.norm_covariantDeriv_le y hy
  have Hy := H y hy'
  have g2 : ‖covariantDeriv e (0 : Connection ℝ) (fun y => χ y * χ y) y‖ ≤ 2 * χ y * lam := by
    have := norm_covariantDeriv_mul_le (e := e) (he.differentiableAt s1 hy') (he.differentiableAt s1 hy')
    rw [abs_of_nonneg χ0] at this
    nlinarith
  have hderivχ : ‖covariantDeriv e (0 : Connection ℝ) (fun y => χ y * χ y * (χ y * χ y)) y‖ ≤ 4 * χ y ^ 3 * lam := by
    have := norm_covariantDeriv_mul_le (e := e) (he.differentiableAt s2 hy') (he.differentiableAt s2 hy')
    rw [abs_of_nonneg (mul_self_nonneg _)] at this
    nlinarith [mul_le_mul_of_nonneg_left g2 (mul_self_nonneg (χ y))]
  have g5 : ‖covariantDeriv e (0 : Connection ℝ) (fun y => χ y * χ y * (χ y * χ y) * τ y) y‖ ≤
      4 * χ y ^ 3 * lam * t y ^ 2 + χ y ^ 4 * (2 * t y * h y) := by
    have := norm_covariantDeriv_mul_le (e := e) (he.differentiableAt s4 hy') (he.differentiableAt sτ hy')
    rw [abs_of_nonneg (mul_self_nonneg _), hτ y, abs_of_nonneg (sq_nonneg _)] at this
    nlinarith [mul_le_mul_of_nonneg_left hderivχ (sq_nonneg (t y)),
      mul_le_mul_of_nonneg_left Hy.ntau_le (pow_nonneg χ0 4)]
  have q1 := cutoff_sq_mul_gradient_sq_le Hy hk hc χ0 χ1 l0 (norm_nonneg _) g2
  have q5 := curvature_le_of_coupled_estimates hk hc (by positivity) hδ (by positivity) (by positivity) (by positivity) (by positivity)
    (cutoff_pow_four_mul_gradient_pow_four_le Hy hk hc χ0 χ1 l0 (norm_nonneg _) g5) (cutoff_pow_four_mul_secondCovariantDeriv_sq_le Hy hk hc χ0 χ1 l0 (norm_nonneg _) hderivχ)
    (cutoff_pow_four_mul_curvature_sq_le Hy hk hc χ0 χ1 l0 (norm_nonneg _) hderivχ)
  have q6 := cutoff_constants_le_of_one_le (lam := lam) hk hc δ0 δ1
  have q7 := mul_le_mul_of_nonneg_left q1
    (by positivity : 0 ≤ 580 * k ^ 2 * lam ^ 2 + 65 * k * c ^ 2)
  simp only [hτ y]
  linarith

end CutoffDivergenceEnergyBound
end MonopoleEquations
