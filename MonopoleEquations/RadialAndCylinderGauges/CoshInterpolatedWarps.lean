import MonopoleEquations.RadialAndCylinderGauges.ExpCompositionDerivBounds
open scoped ContDiff Topology Nat
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace ExpCompositionDerivBounds
open PlanarFieldEquations

def positiveSmoothId (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * x + (1 - Real.smoothTransition (2 * x - 1)) / 2

lemma positiveSmoothId_pos (x : ℝ) : 0 < positiveSmoothId x := by
  unfold positiveSmoothId
  have h0 := Real.smoothTransition.nonneg (2 * x - 1)
  have h1 := Real.smoothTransition.le_one (2 * x - 1)
  by_cases hx : 2 * x - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hx]; norm_num
  · have hx' := lt_of_not_ge hx
    nlinarith

lemma positiveSmoothId_eq_of_one_le (x : ℝ) (hx : 1 ≤ x) : positiveSmoothId x = x := by
  unfold positiveSmoothId
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma contDiff_positiveSmoothId : ContDiff ℝ ∞ positiveSmoothId := by
  unfold positiveSmoothId
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2 * x - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).div_const _)

def coshReInterp (p : ℝ × ℂ) : ℝ := 1 + (1 - (1 - p.1) * radialCutoff p.2) * (Real.cosh p.2.re - 1)
def coshImInterp (p : ℝ × ℂ) : ℝ := 1 + (1 - (1 - p.1) * radialCutoff p.2) * (Real.cosh p.2.im - 1)
def logCoshReInterp (p : ℝ × ℂ) : ℝ := Real.log (positiveSmoothId (coshReInterp p))
def logCoshImInterp (p : ℝ × ℂ) : ℝ := Real.log (positiveSmoothId (coshImInterp p))

lemma contDiff_coshReInterp (hchi : ContDiff ℝ ∞ radialCutoff) : ContDiff ℝ ∞ coshReInterp := by
  unfold coshReInterp
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul
    (hchi.comp contDiff_snd))).mul ((Real.contDiff_cosh.comp
      (Complex.reCLM.contDiff.comp contDiff_snd)).sub contDiff_const))

lemma contDiff_coshImInterp (hchi : ContDiff ℝ ∞ radialCutoff) : ContDiff ℝ ∞ coshImInterp := by
  unfold coshImInterp
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul
    (hchi.comp contDiff_snd))).mul ((Real.contDiff_cosh.comp
      (Complex.imCLM.contDiff.comp contDiff_snd)).sub contDiff_const))

lemma contDiff_logCoshReInterp (hchi : ContDiff ℝ ∞ radialCutoff) : ContDiff ℝ ∞ logCoshReInterp :=
  (contDiff_positiveSmoothId.comp (contDiff_coshReInterp hchi)).log (fun _ => (positiveSmoothId_pos _).ne')

lemma contDiff_logCoshImInterp (hchi : ContDiff ℝ ∞ radialCutoff) : ContDiff ℝ ∞ logCoshImInterp :=
  (contDiff_positiveSmoothId.comp (contDiff_coshImInterp hchi)).log (fun _ => (positiveSmoothId_pos _).ne')

lemma radialCutoff_nonneg_and_le_one (z : ℂ) : 0 ≤ radialCutoff z ∧ radialCutoff z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma one_le_coshReInterp (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ coshReInterp (τ, z) := by
  unfold coshReInterp
  obtain ⟨h0, h1⟩ := radialCutoff_nonneg_and_le_one z
  have hc := Real.one_le_cosh z.re
  have : 0 ≤ 1 - (1 - τ) * radialCutoff z := by nlinarith [hτ.1, hτ.2]
  dsimp only
  nlinarith

lemma one_le_coshImInterp (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ coshImInterp (τ, z) := by
  unfold coshImInterp
  obtain ⟨h0, h1⟩ := radialCutoff_nonneg_and_le_one z
  have hc := Real.one_le_cosh z.im
  have : 0 ≤ 1 - (1 - τ) * radialCutoff z := by nlinarith [hτ.1, hτ.2]
  dsimp only
  nlinarith

lemma logFirstFiberWarp_warpedMetric_eq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : logFirstFiberWarp (warpedMetric τ) = fun z => logCoshReInterp (τ, z) := by
  funext z
  unfold logFirstFiberWarp logCoshReInterp
  rw [positiveSmoothId_eq_of_one_le _ (one_le_coshReInterp τ hτ z)]; rfl

lemma logSecondFiberWarp_warpedMetric_eq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : logSecondFiberWarp (warpedMetric τ) = fun z => logCoshImInterp (τ, z) := by
  funext z
  unfold logSecondFiberWarp logCoshImInterp
  rw [positiveSmoothId_eq_of_one_le _ (one_le_coshImInterp τ hτ z)]; rfl

lemma radialCutoff_neg (z : ℂ) : radialCutoff (-z) = radialCutoff z := by simp [radialCutoff]

lemma logCoshReInterp_neg (τ : ℝ) (z : ℂ) : logCoshReInterp (τ, -z) = logCoshReInterp (τ, z) := by
  simp [logCoshReInterp, coshReInterp, radialCutoff_neg, Real.cosh_neg]

lemma logCoshImInterp_neg (τ : ℝ) (z : ℂ) : logCoshImInterp (τ, -z) = logCoshImInterp (τ, z) := by
  simp [logCoshImInterp, coshImInterp, radialCutoff_neg, Real.cosh_neg]

lemma logCoshReInterp_zero (τ : ℝ) : logCoshReInterp (τ, 0) = 0 := by
  simp [logCoshReInterp, coshReInterp, positiveSmoothId_eq_of_one_le 1 le_rfl]

lemma logCoshImInterp_zero (τ : ℝ) : logCoshImInterp (τ, 0) = 0 := by
  simp [logCoshImInterp, coshImInterp, positiveSmoothId_eq_of_one_le 1 le_rfl]

end ExpCompositionDerivBounds
end MonopoleEquations

namespace MonopoleEquations
namespace ExpCompositionDerivBounds
open PlanarFieldEquations

lemma norm_iteratedFDeriv_slice_le (Φ : ℝ × ℂ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (τ : ℝ) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (fun z => Φ (τ, z)) z‖ ≤ ‖iteratedFDeriv ℝ j Φ (τ, z)‖ := by
  set L : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  set Ψ : ℝ × ℂ → ℝ := fun p => Φ (p + (τ, 0)) with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := hΦ.comp (contDiff_id.add contDiff_const)
  have e1 : (fun z => Φ (τ, z)) = Ψ ∘ L := by
    funext z; simp [hΨ, L]
  rw [e1, L.iteratedFDeriv_comp_right hΨs z (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp [L])
  have hp : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  have e2 : iteratedFDeriv ℝ j Ψ (L z) = iteratedFDeriv ℝ j Φ (τ, z) := by
    rw [hΨ, iteratedFDeriv_comp_add_right]; simp [L]
  rw [e2]
  calc ‖iteratedFDeriv ℝ j Φ (τ, z)‖ * ∏ _i : Fin j, ‖L‖ ≤ ‖iteratedFDeriv ℝ j Φ (τ, z)‖ * 1 := by
        gcongr
    _ = _ := mul_one _

lemma exists_bound_norm_iteratedFDeriv_slice (Φ : ℝ × ℂ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (j : ℕ) : ∃ M, 0 ≤ M ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ j (fun z => Φ (τ, z)) z‖ ≤ M := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) := isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedFDeriv (natCast_le_top j)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun τ hτ z hz => ?_⟩
  refine (norm_iteratedFDeriv_slice_le Φ hΦ τ j z).trans ((hC (τ, z) ⟨hτ, by simpa using hz⟩).trans (le_max_left _ _))

lemma fderiv_zero_of_even (F : ℂ → ℝ) (hF : DifferentiableAt ℝ F 0) (he : ∀ z, F (-z) = F z) :
    fderiv ℝ F 0 = 0 := by
  have h1 := hF.hasFDerivAt
  have h1' : HasFDerivAt F (fderiv ℝ F 0) (-(0 : ℂ)) := by rw [neg_zero]; exact h1
  have h2 := h1'.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).neg)
  have e : (F ∘ fun x : ℂ => -x) = F := by funext x; exact he x
  rw [e] at h2
  have h3 := h1.unique h2
  ext v
  have := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) h3
  simp at this
  simp; linarith

lemma norm_fderiv_le_and_norm_le_sq_of_iteratedFDeriv_two_le (F : ℂ → ℝ) (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ 2 F z‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖fderiv ℝ F z‖ ≤ M * ‖z‖ ∧ ‖F z‖ ≤ M * ‖z‖ ^ 2 := by
  have hd2 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by exact_mod_cast natCast_le_top 2)
  have hd1 : ∀ x, DifferentiableAt ℝ (fderiv ℝ F) x := fun x => (hd2.differentiable one_ne_zero) x
  have hb : ∀ x ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M := by
    intro x hx
    have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := F) (x := x)
    rw [norm_iteratedFDeriv_one] at e
    rw [e]
    exact hM x (by simpa using hx)
  have A1 : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖fderiv ℝ F y‖ ≤ M * ‖y‖ := by
    intro y hy
    have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd1 x) hb (mem_closedBall_self zero_le_one) (by simpa using hy)
    simpa [h1] using this
  refine ⟨A1 z hz, ?_⟩
  have hdF : ∀ x, DifferentiableAt ℝ F x := fun x => (hF.differentiable (by simp)) x
  have hb2 : ∀ x ∈ closedBall (0 : ℂ) ‖z‖, ‖fderiv ℝ F x‖ ≤ M * ‖z‖ := by
    intro x hx
    have hx' : ‖x‖ ≤ ‖z‖ := by simpa using hx
    exact (A1 x (hx'.trans hz)).trans (by gcongr)
  have := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hdF x) hb2 (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.2 le_rfl)
  simp [h0] at this
  rw [Real.norm_eq_abs, sq, ← mul_assoc]; exact this

end ExpCompositionDerivBounds
end MonopoleEquations

namespace MonopoleEquations
namespace ExpCompositionDerivBounds
open PlanarFieldEquations

theorem exists_monotone_scaledDerivBound_of_even (Φ : ℝ × ℂ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ τ, Φ (τ, 0) = 0)
    (he : ∀ τ z, Φ (τ, -z) = Φ (τ, z)) : ∃ C : ℕ → ℝ, Monotone C ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ScaledDerivBoundNearOrigin 2 j (C j) (fun z => Φ (τ, z)) := by
  choose M hM0 hM using exists_bound_norm_iteratedFDeriv_slice Φ hΦ
  refine ⟨fun j => ∑ i ∈ Finset.range (j + 3), M i, ?_, ?_⟩
  · refine monotone_nat_of_le_succ (fun n => ?_)
    simp only [show n + 1 + 3 = (n + 3) + 1 by ring, Finset.sum_range_succ _ (n + 3)]
    linarith [hM0 (n + 3)]
  · intro τ hτ j z _ hz1
    have hF : ContDiff ℝ ∞ (fun z => Φ (τ, z)) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hF1 : fderiv ℝ (fun z => Φ (τ, z)) 0 = 0 :=
      fderiv_zero_of_even _ (hF.differentiable (by simp) 0) (he τ)
    have T := norm_fderiv_le_and_norm_le_sq_of_iteratedFDeriv_two_le _ hF (h0 τ) hF1 (M 2) (hM0 2) (hM 2 τ hτ) z hz1
    have hsub : ∀ i ≤ j + 2, M i ≤ ∑ i ∈ Finset.range (j + 3), M i := fun i hi =>
      Finset.single_le_sum (f := M) (fun k _ => hM0 k) (Finset.mem_range.2 (by omega))
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    rw [Real.rpow_two]
    match j, hsub with
    | 0, hsub =>
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact T.2.trans (by gcongr; exact hsub 2 (by omega))
    | 1, hsub =>
      simp only [pow_one, norm_iteratedFDeriv_one]
      calc ‖z‖ * ‖fderiv ℝ (fun z => Φ (τ, z)) z‖ ≤ ‖z‖ * (M 2 * ‖z‖) := by gcongr; exact T.1
        _ = M 2 * ‖z‖ ^ 2 := by ring
        _ ≤ _ := by gcongr; exact hsub 2 (by omega)
    | k + 2, hsub =>
      have h1 := hM (k + 2) τ hτ z hz1
      have h2 : ‖z‖ ^ (k + 2) ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one hr0 hz1 (by omega)
      calc ‖z‖ ^ (k + 2) * ‖iteratedFDeriv ℝ (k + 2) (fun z => Φ (τ, z)) z‖
          ≤ ‖z‖ ^ 2 * M (k + 2) := mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hr0 2)
        _ = M (k + 2) * ‖z‖ ^ 2 := mul_comm _ _
        _ ≤ _ := by gcongr; exact hsub (k + 2) (by omega)

lemma norm_iteratedFDeriv_fderiv_apply_le (G : ℂ → ℝ) (hG : ContDiff ℝ ∞ G) (v : ℂ) (hv : ‖v‖ = 1) (j : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ G z v) w‖ ≤ ‖iteratedFDeriv ℝ (j + 1) G w‖ := by
  set L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have e : (fun z => fderiv ℝ G z v) = L ∘ fderiv ℝ G := rfl
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
    simp only [L, ContinuousLinearMap.apply_apply]
    exact (u.le_opNorm v).trans (by rw [hv, mul_one, one_mul]))
  have hd : ContDiff ℝ j (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast natCast_le_top (j + 1))
  rw [e, ← norm_iteratedFDeriv_fderiv]
  refine (L.norm_iteratedFDeriv_comp_left hd.contDiffAt le_rfl).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ G) w‖ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ G) w‖ := by
        gcongr
    _ = _ := one_mul _

end ExpCompositionDerivBounds
end MonopoleEquations
