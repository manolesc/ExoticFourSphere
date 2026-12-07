import MonopoleEquations.WeightedAnalysis.MultiplicationOperatorBounds
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem exists_weightedNormIntegrand_firstOrderOperator_le [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W')
    (hB : IsScaledDerivBounded 0 B) (k : ℕ) :
    ∃ D, 0 ≤ D ∧ ∀ f : ℂ → W, IsScaledDerivBounded 0 f → ∀ g : ℂ → W', (∀ w ∈ originComplement, g w = slowWeight w • firstOrderOperator γ B f w) →
      ∀ z ∈ originComplement, weightedNormIntegrand k k g z ≤ D * weightedNormIntegrand ((k + 1 : ℕ) : ℝ) (k + 1) f z := by
  obtain ⟨Cρ, hCρ⟩ := ((Fact.out : ScaledJetCalculus) W' ℝ ℝ k).2.2.2.2.2.2 slowWeight isWeight_slowWeight
  obtain ⟨Cd, hCd⟩ := ((Fact.out : ScaledJetCalculus) W ℝ ℝ k).2.2.2.2.2.1
  obtain ⟨E, hE, hj⟩ := exists_scaledJetNormSq_clm_apply_le B hB k
  have hlin := ((Fact.out : ScaledJetCalculus) (ℂ →L[ℝ] W) W' ℝ k).2.2.2.2.1 (coordContraction γ)
  set F := 2 * ‖coordContraction γ‖ ^ 2 * |Cd| + 2 * E with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨|Cρ| * F, by positivity, fun f hf g hg z hz => ?_⟩
  have s1 : ContDiffOn ℝ ∞ (fun w => lengthScale w • fderiv ℝ f w) originComplement := (isScaledDerivBounded_lengthScale_smul_fderiv hf).contDiffOn
  have s2 : ContDiffOn ℝ ∞ (fun w => coordContraction γ (lengthScale w • fderiv ℝ f w)) originComplement :=
    (isScaledDerivBounded_clm_apply (coordContraction γ) (isScaledDerivBounded_lengthScale_smul_fderiv hf)).contDiffOn
  have s3 : ContDiffOn ℝ ∞ (fun w => B w (f w)) originComplement := by
    simpa using (isScaledDerivBounded_bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) hB hf).contDiffOn
  have sL1 : ContDiffOn ℝ ∞ (firstOrderOperator γ B f) originComplement := (isScaledDerivBounded_firstOrderOperator hB hf).contDiffOn
  have e1 : firstOrderOperator γ B f = (fun w => coordContraction γ (lengthScale w • fderiv ℝ f w)) + (fun w => B w (f w)) :=
    funext fun w => firstOrderOperator_eq γ B f w
  have hJ := scaledJetNormSq_nonneg (k + 1) f z
  have a : scaledJetNormSq k (firstOrderOperator γ B f) z ≤ 2 * scaledJetNormSq k (fun w => coordContraction γ (lengthScale w • fderiv ℝ f w)) z +
      2 * scaledJetNormSq k (fun w => B w (f w)) z := by
    rw [e1]; exact scaledJetNormSq_add_le s2 s3 k hz
  have b : scaledJetNormSq k (fun w => coordContraction γ (lengthScale w • fderiv ℝ f w)) z ≤ ‖coordContraction γ‖ ^ 2 * (|Cd| * scaledJetNormSq (k + 1) f z) :=
    (hlin _ s1 z hz).trans (mul_le_mul_of_nonneg_left ((hCd f hf.contDiffOn z hz).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hJ)) (sq_nonneg _))
  have c : scaledJetNormSq k (fun w => B w (f w)) z ≤ E * scaledJetNormSq (k + 1) f z := by
    have := hj f hf.contDiffOn z hz
    simp only [mul_zero, Real.rpow_zero, one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (scaledJetNormSq_mono (by omega) f z) hE)
  have hA : scaledJetNormSq k (firstOrderOperator γ B f) z ≤ F * scaledJetNormSq (k + 1) f z := by rw [hF]; nlinarith
  have hρ2 : 0 ≤ slowWeight z ^ 2 := sq_nonneg _
  have hg' : scaledJetNormSq k g z ≤ |Cρ| * slowWeight z ^ 2 * (F * scaledJetNormSq (k + 1) f z) := by
    rw [scaledJetNormSq_congr k hz hg]
    refine ((hCρ _ sL1 z hz).1).trans ?_
    calc Cρ * slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B f) z ≤ |Cρ| * slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B f) z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hρ2) (scaledJetNormSq_nonneg _ _ _)
      _ ≤ |Cρ| * slowWeight z ^ 2 * (F * scaledJetNormSq (k + 1) f z) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
  have hr : slowWeight z ^ (2 * ((k + 1 : ℕ) : ℝ)) = slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ 2 := by
    rw [← Real.rpow_natCast (slowWeight z) 2, ← Real.rpow_add (slowWeight_pos z)]; push_cast; ring_nf
  have hk := Real.rpow_nonneg (slowWeight_pos z).le (2 * (k : ℝ))
  unfold weightedNormIntegrand
  rw [hr]
  calc slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k g z / lengthScale z ^ 2
      ≤ slowWeight z ^ (2 * (k : ℝ)) * (|Cρ| * slowWeight z ^ 2 * (F * scaledJetNormSq (k + 1) f z)) / lengthScale z ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by have := lengthScale_pos z; positivity)]
        exact mul_le_mul_of_nonneg_left hg' hk
    _ = |Cρ| * F * (slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ 2 * scaledJetNormSq (k + 1) f z / lengthScale z ^ 2) := by ring

theorem isBoundedLinear_succ_of_representsFirstOrderOperator [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (hP : RepresentsFirstOrderOperator P γ B)
    (hB : IsScaledDerivBounded 0 B) (k : ℕ) : s.IsBoundedLinear s' (k + 1) k P := by
  obtain ⟨D, hD, hw⟩ := exists_weightedNormIntegrand_firstOrderOperator_le γ B hB k
  exact isBoundedLinear_of_weightedNormSq_le hs hs' P (k + 1) k D hD fun u =>
    weightedNormSq_le_of_forall_le (integrable_weightedNormIntegrand_of_isRapidlyDecaying (rapidEquivariantSubmodule_isRapidlyDecaying (P u)) _ _) (integrable_weightedNormIntegrand_of_isRapidlyDecaying (rapidEquivariantSubmodule_isRapidlyDecaying u) _ _)
      (hw u.1 (rapidEquivariantSubmodule_isRapidlyDecaying u 0) (P u).1 (hP u))

end WeightedFirstOrderOperator
end MonopoleEquations
