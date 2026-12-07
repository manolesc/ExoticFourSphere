import MonopoleEquations.BubblingCompactness.FieldStrengthNormContinuity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusChargeEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiffOn_coordinatePotential_and_fieldStrength_eq (hPC : FieldStrengthPullbackNaturality) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiffOn ℝ ∞ (coordinatePotential e A) W ∧
    (∀ x ∈ W, ∀ i j, fieldStrength Frame.flat (coordinatePotential e A) x i j =
      ∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n) ∧
    ∀ x ∈ W, ∀ f, flatTopologicalChargeDensity f (coordinatePotential e A) x = (e.coframe x).det * topologicalChargeDensity f (fieldStrength e A x) := by
  obtain ⟨h1, h2, h3, -⟩ := hPC r s Frame.flat e W W id e.coframe A (flat_isSmoothOn W he.isOpen) he
    contDiffOn_id (mapsTo_id W) (fun x hx => by
      rw [fderiv_id]
      show ContinuousLinearMap.id ℝ RealFourSpace ∘L ContinuousLinearMap.id ℝ RealFourSpace = e x ∘L (e x).inverse
      rw [(he.isInvertible x hx).self_comp_inverse]; rfl) hA
  exact ⟨h1, h2, fun x hx f => h3 x hx f⟩

theorem sq_sum_le_four_mul_sum_sq (v : Fin 4 → ℝ) : (∑ i, v i) ^ 2 ≤ 4 * ∑ i, v i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simpa using this

theorem sq_double_sum_le_sixteen_mul_sum_sq (u : Fin 4 → Fin 4 → ℝ) : (∑ m, ∑ n, u m n) ^ 2 ≤ 16 * ∑ m, ∑ n, u m n ^ 2 := by
  calc _ ≤ 4 * ∑ m, (∑ n, u m n) ^ 2 := sq_sum_le_four_mul_sum_sq _
    _ ≤ 4 * ∑ m, 4 * ∑ n, u m n ^ 2 := by gcongr with m; exact sq_sum_le_four_mul_sum_sq _
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem norm_sq_le_of_eq_sum_matrixEntry_smul (F G : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (O : RealFourSpace →L[ℝ] RealFourSpace) (i j : Fin 4)
    (h : G i j = ∑ m, ∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n) :
    ‖G i j‖ ^ 2 ≤ 16 * ‖O‖ ^ 4 * ∑ m, ∑ n, ‖F m n‖ ^ 2 := by
  have h1 : ‖G i j‖ ≤ ∑ m, ∑ n, ‖O‖ ^ 2 * ‖F m n‖ := by
    rw [h]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    gcongr
    rw [sq]; exact mul_le_mul (abs_matrixEntry_le_norm O m i) (abs_matrixEntry_le_norm O n j) (abs_nonneg _) (norm_nonneg _)
  calc ‖G i j‖ ^ 2 ≤ (∑ m, ∑ n, ‖O‖ ^ 2 * ‖F m n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 16 * ∑ m, ∑ n, (‖O‖ ^ 2 * ‖F m n‖) ^ 2 := sq_double_sum_le_sixteen_mul_sum_sq _
    _ = _ := by simp_rw [mul_pow, ← Finset.mul_sum]; ring

theorem fieldStrengthNormSq_eq_selfDual_sub_topologicalCharge (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    fieldStrengthNormSq e A x = 2 * ‖selfDualFieldStrength e A x‖ ^ 2 - ∑ f, topologicalChargeDensity f (fieldStrength e A x) := by
  unfold fieldStrengthNormSq
  rw [sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_skew e A x), sum_topologicalChargeDensity]
  show _ = 2 * ‖selfDualComponents _ (fieldStrength e A x)‖ ^ 2 - _
  ring

theorem fieldStrengthNormSq_eq_selfDualPart_add_antiSelfDualPart (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    fieldStrengthNormSq e A x = ‖selfDualComponents _ (fieldStrength e A x)‖ ^ 2 + ‖antiSelfDualComponents _ (fieldStrength e A x)‖ ^ 2 := by
  unfold fieldStrengthNormSq; exact sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_skew e A x)

theorem topologicalChargeDensity_le_fieldStrengthNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (f : GaugeFactor r s) :
    |topologicalChargeDensity f (fieldStrength e A x)| ≤ fieldStrengthNormSq e A x := by
  rw [fieldStrengthNormSq_eq_selfDualPart_add_antiSelfDualPart]; exact abs_topologicalChargeDensity_le f _

def momentMapBound (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) : ℝ := ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * ∑ a, ‖P.polarizedMomentMap a‖

theorem momentMapBound_nonneg (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) : 0 ≤ momentMapBound P τ := by
  unfold momentMapBound; positivity

theorem norm_selfDualFieldStrength_sq_le (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (x : RealFourSpace) (κ : ℝ)
    (hbg : D.BackgroundJetBound P τ 3 x κ) (hΦ : ‖D.spinor x‖ ≤ κ) :
    ‖selfDualFieldStrength D.frame D.potential x‖ ^ 2 ≤ 3 * (1 + momentMapBound P τ) ^ 2 * κ ^ 4 := by
  have hκ : 0 ≤ κ := hbg.nonneg
  have comp : ∀ a, ‖selfDualFieldStrength D.frame D.potential x a‖ ≤ (1 + momentMapBound P τ) * κ ^ 2 := by
    intro a
    have he : selfDualFieldStrength D.frame D.potential x a = D.curvatureResidual P τ a x + P.scaledMomentMap τ (D.spinor x) (D.spinor x) a := by
      simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual]
    have h1 : ‖D.curvatureResidual P τ a x‖ ≤ κ ^ 2 := by
      have := hbg.curvatureResidual_jetLe a [] (by simp)
      simpa [iteratedCovariantDerivAlong] using this
    have h2 : ‖P.scaledMomentMap τ (D.spinor x) (D.spinor x) a‖ ≤ momentMapBound P τ * κ ^ 2 := by
      refine le_trans (norm_scaledMomentMap_le P τ a _) ?_
      have hm : ‖P.polarizedMomentMap a‖ ≤ ∑ b, ‖P.polarizedMomentMap b‖ :=
        Finset.single_le_sum (f := fun b => ‖P.polarizedMomentMap b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      have hp : ‖D.spinor x‖ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΦ 2
      unfold momentMapBound
      have := norm_nonneg (InfinitesimalGaugeAlgebra.couplingScale τ)
      calc ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * ‖P.polarizedMomentMap a‖ * ‖D.spinor x‖ ^ 2 ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (∑ b, ‖P.polarizedMomentMap b‖) * κ ^ 2 := by
            gcongr
        _ = _ := rfl
    rw [he]
    calc _ ≤ ‖D.curvatureResidual P τ a x‖ + ‖P.scaledMomentMap τ (D.spinor x) (D.spinor x) a‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have hc := momentMapBound_nonneg P τ
  have q : ∀ a, ‖selfDualFieldStrength D.frame D.potential x a‖ ^ 2 ≤ ((1 + momentMapBound P τ) * κ ^ 2) ^ 2 := fun a =>
    pow_le_pow_left₀ (norm_nonneg _) (comp a) 2
  have := q 0; have := q 1; have := q 2
  nlinarith

theorem exists_sign_abs_det_coframe_eq {e : Frame} {z : RealFourSpace} {R : ℝ} (he : e.IsSmoothOn (ball z R)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ ball z R, |(e.coframe x).det| = σ * (e.coframe x).det := by
  have hc : ContinuousOn (fun x => (e.coframe x).det) (ball z R) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_coframe he)
  have hne : ∀ x ∈ ball z R, (e.coframe x).det ≠ 0 := fun x hx h => by
    have := det_coframe_mul_det e x (he.isInvertible x hx); rw [h, zero_mul] at this; exact zero_ne_one this
  by_cases h : ∃ x ∈ ball z R, (e.coframe x).det < 0
  · obtain ⟨x0, hx0, hneg⟩ := h
    refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have : (e.coframe x).det < 0 := by
      rcases lt_or_gt_of_ne (hne x hx) with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨y, hy, hy0⟩ := (convex_ball z R).isPreconnected.intermediate_value hx0 hx hc
          ⟨hneg.le, h1.le⟩
        exact hne y hy hy0
    rw [abs_of_neg this]; ring
  · push_neg at h
    exact ⟨1, Or.inl rfl, fun x hx => by rw [abs_of_nonneg (h x hx), one_mul]⟩

end AnnulusChargeEstimates
end MonopoleEquations
