import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorDecay
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimates
open WeightedPuncturedPlane

theorem slowWeight_le_ten_of_le_norm_of_norm_le_two [Fact ScaleFunctionsProperties] (z : ℂ) (h1 : 1 / 8 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : slowWeight z ≤ 10 := by
  have WG := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨hc0, hc1, -⟩ := WG.2.1 z
  have hpos : 0 < ‖z‖ := by linarith
  have hlu : Real.log ‖z‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hll : -7 ≤ Real.log ‖z‖ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    have : ‖z‖⁻¹ ≤ 8 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    linarith
  have hs : √(1 + ‖z‖ ^ 2) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  unfold slowWeight
  nlinarith

theorem norm_fderiv_apply_add_smul_sq_div_le_of_mem_innerDisk [Fact ScaleFunctionsProperties] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γ : Fin 2 → W →L[ℝ] W')
    (γs : Fin 2 → W' →L[ℝ] W) (B : ℂ → W →L[ℝ] W') (η ε R : ℝ) (hε : 0 ≤ ε)
    (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0)
    (hR : ∀ z ∈ originComplement, z ∈ innerDisk → R < slowWeight z →
      ‖(z.re / ‖z‖) • γs 0 ∘L B z + (z.im / ‖z‖) • γs 1 ∘L B z - η • (1 : W →L[ℝ] W)‖ ≤ ε)
    (f : ℂ → W) (hf0 : f 0 = 0) (hsupp : ∀ z, f z ≠ 0 → R < slowWeight z) (z : ℂ) (hz : ‖z‖ < 1 / 4) :
    ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 ≤
      2 * (‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) + 2 * ε ^ 2 * (‖f z‖ ^ 2 / lengthScale z ^ 2) := by
  have hl0 : 0 < lengthScale z := Real.exp_pos _
  by_cases h0 : z = 0
  · subst h0
    simp only [hf0, map_zero, smul_zero, add_zero, norm_zero]
    have : (0 : ℝ) ^ 2 / lengthScale 0 ^ 2 = 0 := by simp
    rw [this]; positivity
  have WG := (Fact.out : ScaleFunctionsProperties)
  have hOm : z ∈ originComplement := Set.mem_compl_singleton_iff.mpr h0
  have hl : lengthScale z = ‖z‖ := ((WG.2.2.2.1 z hOm).2.2 (by linarith)).1
  have hz' : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
  have hxy : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hz'), Complex.sq_norm,
      Complex.normSq_apply]
    ring
  set M := (z.re / ‖z‖) • γs 0 ∘L B z + (z.im / ‖z‖) • γs 1 ∘L B z with hM
  have hid := radial_adjoint_firstOrderOperator_eq_of_lengthScale_eq_norm γ γs horth B f z h0 hl
  rw [← hM] at hid
  have heq : fderiv ℝ f z z + η • f z =
      ((z.re / ‖z‖) • γs 0 (firstOrderOperator γ B f z) + (z.im / ‖z‖) • γs 1 (firstOrderOperator γ B f z)) -
        (M - η • (1 : W →L[ℝ] W)) (f z) := by
    rw [hid, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    abel
  have hA := norm_smul_adjoint_add_smul_adjoint_le γ γs hadj horth _ _ hxy (firstOrderOperator γ B f z)
  have hBd : ‖(M - η • (1 : W →L[ℝ] W)) (f z)‖ ≤ ε * ‖f z‖ := by
    by_cases hfz : f z = 0
    · simp [hfz]
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hR z hOm hz (hsupp z hfz)) (norm_nonneg _))
  have hn : ‖fderiv ℝ f z z + η • f z‖ ≤ ‖firstOrderOperator γ B f z‖ + ε * ‖f z‖ := by
    rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hA hBd)
  have hsq : ‖fderiv ℝ f z z + η • f z‖ ^ 2 ≤ 2 * ‖firstOrderOperator γ B f z‖ ^ 2 + 2 * ε ^ 2 * ‖f z‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖firstOrderOperator γ B f z‖ - ε * ‖f z‖)]
  calc ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2
      ≤ (2 * ‖firstOrderOperator γ B f z‖ ^ 2 + 2 * ε ^ 2 * ‖f z‖ ^ 2) / lengthScale z ^ 2 := by gcongr
    _ = _ := by ring

end FirstOrderOperatorEstimates
end MonopoleEquations
