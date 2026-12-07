import Mathlib
import MonopoleEquations.BubbleTreeModels.DeterminantInterpolation

namespace MonopoleEquations.DeterminantDerivativeIntegral
open MeasureTheory Metric Set

theorem det_one_add_pos_of_norm_lt_one {n : ℕ} (T : StandardInnerSpace n →L[ℝ] StandardInnerSpace n) (hT : ‖T‖ < 1) : 0 < (1 + T).det := by
  have hunit : ∀ t ∈ Icc (0:ℝ) 1, (1 + t • T).det ≠ 0 := by
    intro t ht
    have hn : ‖-(t • T)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖T‖ ≤ 1 * ‖T‖ := by gcongr; exact ht.2
        _ < 1 := by simpa using hT
    have hu : IsUnit (1 + t • T) := by
      have := isUnit_one_sub_of_norm_lt_one hn
      simpa [sub_neg_eq_add] using this
    exact ((hu.map ContinuousLinearMap.toLinearMapRingHom).map LinearMap.det).ne_zero
  have hc : ContinuousOn (fun t : ℝ => (1 + t • T).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  by_contra h
  push Not at h
  have h0 : (0:ℝ) ∈ Icc ((fun t : ℝ => (1 + t • T).det) 1) ((fun t : ℝ => (1 + t • T).det) 0) :=
    ⟨by simpa using h, by simp [ContinuousLinearMap.det]⟩
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc h0
  exact hunit t ht ht0

theorem integral_det_one_add_smul_fderiv_eq_volume {n : ℕ} (hn : 0 < n) (G : StandardInnerSpace n → StandardInnerSpace n) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (R : ℝ) (hR : tsupport G ⊆ closedBall 0 R) :
    ∃ ε > 0, ∀ s : ℝ, 0 ≤ s → s < ε →
      ∫ x in closedBall (0:StandardInnerSpace n) (R+1), (1 + s • fderiv ℝ G x).det =
        volume.real (closedBall (0:StandardInnerSpace n) (R+1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiff : Differentiable ℝ G := hG.differentiable one_ne_zero
  obtain ⟨C', hC'⟩ := (hG.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  obtain ⟨M', hM'⟩ := hG.continuous.bounded_above_of_compact_support hc
  set C := max C' 1 with hCdef
  set M := max M' 1 with hMdef
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : ∀ x, ‖fderiv ℝ G x‖ ≤ C := fun x => (hC' x).trans (le_max_left _ _)
  have hM : ∀ x, ‖G x‖ ≤ M := fun x => (hM' x).trans (le_max_left _ _)
  refine ⟨min (1 / (2 * C)) (1 / M), by positivity, fun s hs0 hs => ?_⟩
  have hsC : s * C < 1 := by
    have : s < 1 / (2 * C) := lt_of_lt_of_le hs (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hsM : s * M ≤ 1 := by
    have : s < 1 / M := lt_of_lt_of_le hs (min_le_right _ _)
    rw [lt_div_iff₀ hM0] at this
    linarith
  set φ : StandardInnerSpace n → StandardInnerSpace n := fun x => x + s • G x with hφ
  set B := closedBall (0:StandardInnerSpace n) (R+1) with hB
  have hder : ∀ x, HasFDerivAt φ (1 + s • fderiv ℝ G x) x := fun x =>
    (hasFDerivAt_id x).add ((hdiff x).hasFDerivAt.const_smul s)
  have hCn : ((Real.toNNReal C : NNReal) : ℝ) = C := Real.coe_toNNReal _ hC0.le
  have hsCn : ((Real.toNNReal (s * C) : NNReal) : ℝ) = s * C := Real.coe_toNNReal _ (by positivity)
  have hlip : LipschitzWith (Real.toNNReal C) G :=
    lipschitzWith_of_nnnorm_fderiv_le hdiff (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hCn]; exact hC x)
  have happrox : ApproximatesLinearOn φ
      ((ContinuousLinearEquiv.refl ℝ (StandardInnerSpace n) : StandardInnerSpace n ≃L[ℝ] StandardInnerSpace n) : StandardInnerSpace n →L[ℝ] StandardInnerSpace n) univ
      (Real.toNNReal (s * C)) := by
    intro x _ y _
    have h1 : φ x - φ y - (ContinuousLinearEquiv.refl ℝ (StandardInnerSpace n) : StandardInnerSpace n →L[ℝ] StandardInnerSpace n) (x - y) =
        s • (G x - G y) := by
      simp only [hφ, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, smul_sub]
      abel
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    have := hlip.dist_le_mul x y
    simp only [dist_eq_norm, hCn] at this ⊢
    rw [hsCn]
    calc s * ‖G x - G y‖ ≤ s * (C * ‖x - y‖) := by gcongr
      _ = s * C * ‖x - y‖ := by ring
  have hcN : Real.toNNReal (s * C) <
      ‖((ContinuousLinearEquiv.refl ℝ (StandardInnerSpace n)).symm : StandardInnerSpace n →L[ℝ] StandardInnerSpace n)‖₊⁻¹ := by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one, ← NNReal.coe_lt_coe, hsCn]
    simpa using hsC
  have hinj : Function.Injective φ := by
    intro x y hxy
    exact happrox.injOn (Or.inr hcN) (mem_univ x) (mem_univ y) hxy
  have hsurj : Function.Surjective φ := happrox.surjective (Or.inr hcN)
  have hfix : ∀ x, x ∉ tsupport G → φ x = x := fun x hx => by
    simp [hφ, image_eq_zero_of_notMem_tsupport hx]
  have himg : φ '' B = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxs : x ∈ tsupport G
      · have hxR := hR hxs
        rw [mem_closedBall, dist_zero_right] at hxR ⊢
        calc ‖x + s • G x‖ ≤ ‖x‖ + ‖s • G x‖ := norm_add_le _ _
          _ ≤ R + s * M := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
            gcongr
            exact hM x
          _ ≤ R + 1 := by linarith
      · rw [hfix x hxs]; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, ?_, rfl⟩
      by_cases hxs : x ∈ tsupport G
      · have hxR := hR hxs
        rw [mem_closedBall, dist_zero_right] at hxR ⊢
        linarith
      · rwa [hfix x hxs] at hy
  have hpos : ∀ x, 0 < (1 + s • fderiv ℝ G x).det := fun x => by
    apply det_one_add_pos_of_norm_lt_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖fderiv ℝ G x‖ ≤ s * C := by gcongr; exact hC x
      _ < 1 := hsC
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_closedBall (x := (0:StandardInnerSpace n)) (ε := R + 1))
    (fun x _ => (hder x).hasFDerivWithinAt) hinj.injOn (fun _ => (1:ℝ))
  rw [himg] at key
  have h2 : ∫ x in B, (1 + s • fderiv ℝ G x).det =
      ∫ x in B, |(1 + s • fderiv ℝ G x).det| • (fun _ => (1:ℝ)) (φ x) := by
    congr 1; ext x; rw [smul_eq_mul, mul_one, abs_of_pos (hpos x)]
  rw [h2, ← key, setIntegral_const, smul_eq_mul, mul_one]

theorem integral_det_fderiv_eq_zero {n : ℕ} (hn : 0 < n) (G : StandardInnerSpace n → StandardInnerSpace n) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (R : ℝ) (hR : tsupport G ⊆ closedBall 0 R) :
    ∫ x in closedBall (0:StandardInnerSpace n) (R+1), (fderiv ℝ G x).det = 0 := by
  obtain ⟨ε, hε, h⟩ := integral_det_one_add_smul_fderiv_eq_volume hn G hG hc R hR
  let v : Fin (n+1) → ℝ := fun j => ε * (j : ℝ) / (n + 1)
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hv : Function.Injective v := by
    intro a b hab
    simp only [v] at hab
    rw [div_left_inj' hn1.ne', mul_right_inj' hε.ne'] at hab
    exact Fin.ext (by exact_mod_cast hab)
  have hv0 : ∀ j, 0 ≤ v j ∧ v j < ε := by
    intro j
    refine ⟨by positivity, ?_⟩
    simp only [v]
    rw [div_lt_iff₀ hn1]
    have : (j : ℝ) < n + 1 := by exact_mod_cast j.isLt
    nlinarith
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  simp_rw [det_eq_sum_interpolationBasis_coeff_mul_det_one_add n v hv (fderiv ℝ G _)]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, h _ (hv0 _).1 (hv0 _).2]
    rw [← Finset.sum_mul, sum_interpolationBasis_coeff_eq_zero n hn v hv, zero_mul]
  · intro j _
    have h1 : Continuous fun x => (1 + v j • fderiv ℝ G x).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (hcont.const_smul (v j)))
    have h2 : Continuous fun x => (Lagrange.basis Finset.univ v j).coeff n *
        (1 + v j • fderiv ℝ G x).det := h1.const_mul _
    exact h2.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

end MonopoleEquations.DeterminantDerivativeIntegral
