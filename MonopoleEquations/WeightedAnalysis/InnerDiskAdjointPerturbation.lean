import MonopoleEquations.WeightedAnalysis.InnerDiskScaledDerivBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InnerDiskCoercivity
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem norm_sub_le_of_isAdjointPair {T T' : W →L[ℝ] W'} {Ts Ts' : W' →L[ℝ] W} (h : IsAdjointPair T Ts) (h' : IsAdjointPair T' Ts') :
    ‖Ts - Ts'‖ ≤ ‖T - T'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  set d := (Ts - Ts') w with hd
  have key : ‖d‖ ^ 2 = ⟪(T - T') d, w⟫ := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.sub_apply, inner_sub_left, h, h',
      ← inner_sub_right, hd, ContinuousLinearMap.sub_apply]
  have hb : ⟪(T - T') d, w⟫ ≤ ‖T - T'‖ * ‖d‖ * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((T - T').le_opNorm d) (norm_nonneg _))
  rcases (norm_nonneg d).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : ‖d‖ * ‖d‖ ≤ ‖d‖ * (‖T - T'‖ * ‖w‖) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

theorem isAdjointPair_comp_angularRotation_comp {J Λ : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hΛ : IsAdjointPair Λ Λ) {g : W →L[ℝ] W'}
    {gs : W' →L[ℝ] W} (hadj : IsAdjointPair g gs) (z : ℂ) :
    IsAdjointPair (g ∘L angularRotation J z ∘L Λ) (Λ ∘L (cosArg z • (1 : W →L[ℝ] W) + sinArg z • J) ∘L gs) := by
  intro v w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  rw [hadj, ← hΛ, angularRotation_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_apply_left_eq_neg_of_skew hJ,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem norm_adjointZeroOrderModel_sub_le_of_close (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) {J Λ : W →L[ℝ] W} (hJ : IsAdjointPair J (-J))
    (hΛ : IsAdjointPair Λ Λ) (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hadj : IsAdjointPair (γ 0) (γs 0)) (B : ℂ → W →L[ℝ] W') (Bs : ℂ → W' →L[ℝ] W)
    (hBBs : ∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z))
    (hclose : ∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ innerDisk → R < slowWeight z → ‖B z - γ 0 ∘L angularRotation J z ∘L Λ‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ innerDisk → R < slowWeight z → ‖adjointZeroOrderModel J Λ γs z - adjointZerothOrderTerm γs Bs z‖ ≤ ε := by
  intro ε hε
  obtain ⟨-, h9, hρ⟩ := isScaledDerivBounded_fderiv_lengthScale hW
  obtain ⟨C, hC⟩ := ((hT (ℂ →L[ℝ] ℝ) ℝ ℝ).2.2.2.1 0 _ h9).2.1
  obtain ⟨R1, hR1⟩ := hclose (ε / 2) (by positivity)
  set K := max C 0 * (‖γs 0‖ + ‖γs 1‖) with hK
  refine ⟨max R1 (2 * K / ε), fun z hz hzT hR => ?_⟩
  have hR1' : R1 < slowWeight z := lt_of_le_of_lt (le_max_left _ _) hR
  have hR2 : 2 * K / ε < slowWeight z := lt_of_le_of_lt (le_max_right _ _) hR
  have hρz : 1 ≤ slowWeight z := hρ z
  have e : adjointZeroOrderModel J Λ γs z - adjointZerothOrderTerm γs Bs z = (Λ ∘L (cosArg z • (1 : W →L[ℝ] W) + sinArg z • J) ∘L γs 0 - Bs z) +
      ∑ i, (lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i := by
    simp only [adjointZeroOrderModel, adjointZerothOrderTerm, Fin.sum_univ_two, sub_smul]
    abel
  have hA : ‖Λ ∘L (cosArg z • (1 : W →L[ℝ] W) + sinArg z • J) ∘L γs 0 - Bs z‖ ≤ ε / 2 := by
    calc _ ≤ ‖γ 0 ∘L angularRotation J z ∘L Λ - B z‖ := norm_sub_le_of_isAdjointPair (isAdjointPair_comp_angularRotation_comp hJ hΛ hadj z) (hBBs z hz)
      _ = ‖B z - γ 0 ∘L angularRotation J z ∘L Λ‖ := norm_sub_rev _ _
      _ ≤ ε / 2 := hR1 z hz hzT hR1'
  have hterm : ∀ i, ‖(lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i‖ ≤
      max C 0 / slowWeight z * ‖γs i‖ := by
    intro i
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hd : ‖coordDirection i‖ = 1 := by fin_cases i <;> simp [coordDirection]
    have h1 : |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)| ≤ max C 0 := by
      have := (lengthScale z • fderiv ℝ slowWeight z).le_opNorm (coordDirection i)
      rw [hd, mul_one] at this
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
      have hc := hC z hz
      simp only [Real.rpow_zero, mul_one] at hc
      exact this.trans (hc.trans (le_max_left _ _))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < slowWeight z)]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  have hsum : ‖∑ i, (lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i‖ ≤ K / slowWeight z := by
    rw [Fin.sum_univ_two]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ max C 0 / slowWeight z * ‖γs 0‖ + max C 0 / slowWeight z * ‖γs 1‖ := add_le_add (hterm 0) (hterm 1)
      _ = K / slowWeight z := by rw [hK]; ring
  have hKe : K / slowWeight z ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_lt_iff₀ hε).mp hR2
    linarith
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hA (hsum.trans hKe)
    _ = ε := by ring

end
end InnerDiskCoercivity
end MonopoleEquations
