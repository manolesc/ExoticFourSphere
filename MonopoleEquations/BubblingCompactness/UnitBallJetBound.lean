import MonopoleEquations.BubblingCompactness.JetBoundRealInequalities
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace JetBoundInduction

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def UnitBallJetBound (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (K : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  ∀ (D : LocalConfiguration r s V) (t : ℝ), D.IsSmooth → 0 < t → t ≤ 1 → ball 0 1 ⊆ D.domain → FrameBoundedOn D.frame (ball 0 1) 1 K →
    D.BackgroundJetBoundOn P τ (j + 3) (ball 0 1) t → (∀ y ∈ ball (0 : RealFourSpace) 1, D.jetNormSq P 0 y ≤ t ^ 4) →
    ∀ i ≤ j, ∀ y ∈ ball (0 : RealFourSpace) ((1 / 2) ^ j), D.jetNormSq P i y ≤ C * t ^ 4

theorem unitBallJetBound_zero (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (K : ℝ) : UnitBallJetBound P τ K 0 1 := by
  intro D t _ _ _ _ _ _ h0 i hi y hy
  obtain rfl : i = 0 := by omega
  rw [pow_zero] at hy
  rw [one_mul]
  exact h0 y hy

theorem normalized_jetNormSq_estimates (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (hD : D.IsSmooth) (j : ℕ)
    (C Cf Cg B m t sv : ℝ) (z : RealFourSpace) (hC : 1 ≤ C) (hCf0 : 0 < Cf) (hCg0 : 0 < Cg)
    (hB1 : Cf * C ^ (2 * j + 6) ≤ B) (hB2 : Cg * (C ^ (2 * (j + 1) + 6) + 1) ≤ B)
    (hCf : ∀ D : LocalConfiguration r s V, D.IsSmooth → ContDiffOn ℝ ∞ (D.jetNormSq P j) D.domain ∧ ∀ x ∈ D.domain,
      frameGradientSq D.frame (D.jetNormSq P j) x ≤ 4 * D.jetNormSq P j x * D.jetNormSq P (j + 1) x ∧
      ∀ t, D.BackgroundJetBound P τ (j + 3) x t → D.FieldJetBound P (j + 2) x t →
        (2 - 1) * D.jetNormSq P (j + 1) x - Cf * t ^ (2 * j + 6) ≤ frameSumSecondDeriv D.frame (D.jetNormSq P j) x ∧
        ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ ≤ Cf * t ^ 3)
    (hCg : ∀ D : LocalConfiguration r s V, D.IsSmooth → ContDiffOn ℝ ∞ (D.jetNormSq P (j + 1)) D.domain ∧ ∀ x ∈ D.domain,
      frameGradientSq D.frame (D.jetNormSq P (j + 1)) x ≤ 4 * D.jetNormSq P (j + 1) x * D.jetNormSq P (j + 1 + 1) x ∧
      ∀ t, D.BackgroundJetBound P τ (j + 1 + 3) x t → D.FieldJetBound P (j + 1 + 2) x t →
        (2 - 1) * D.jetNormSq P (j + 1 + 1) x - Cg * t ^ (2 * (j + 1) + 6) ≤
          frameSumSecondDeriv D.frame (D.jetNormSq P (j + 1)) x ∧
        ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ ≤ Cg * t ^ 3)
    (hz : z ∈ D.domain) (hm : 0 < m) (hm1 : m ≤ 1) (hs0 : 0 ≤ sv) (hts : t ≤ sv) (hs1 : sv ≤ 1)
    (hsm : sv ^ (2 * j + 4) = m) (hBg : D.BackgroundJetBound P τ (j + 1 + 3) z t) (hΦ : ‖D.spinor z‖ ≤ t)
    (hIH : ∀ i ≤ j, D.jetNormSq P i z ≤ C * m) :
    0 ≤ m⁻¹ * D.jetNormSq P j z ∧ m⁻¹ * D.jetNormSq P j z ≤ C ∧ 0 ≤ m⁻¹ * D.jetNormSq P (j + 1) z ∧
      0 ≤ m⁻¹ * D.jetNormSq P (j + 1 + 1) z ∧
      m⁻¹ * D.jetNormSq P (j + 1) z - B ≤ frameSumSecondDeriv D.frame (fun y => m⁻¹ * D.jetNormSq P j y) z ∧
      m⁻¹ * D.jetNormSq P (j + 1 + 1) z - B * (1 + m⁻¹ * D.jetNormSq P (j + 1) z * √(m⁻¹ * D.jetNormSq P (j + 1) z))
        ≤ frameSumSecondDeriv D.frame (fun y => m⁻¹ * D.jetNormSq P (j + 1) y) z ∧
      frameGradientSq D.frame (fun y => m⁻¹ * D.jetNormSq P j y) z ≤
        4 * (m⁻¹ * D.jetNormSq P j z) * (m⁻¹ * D.jetNormSq P (j + 1) z) ∧
      frameGradientSq D.frame (fun y => m⁻¹ * D.jetNormSq P (j + 1) y) z ≤
        4 * (m⁻¹ * D.jetNormSq P (j + 1) z) * (m⁻¹ * D.jetNormSq P (j + 1 + 1) z) := by
  have hC0 : 0 ≤ C := by linarith
  have hT0 : 0 ≤ C * sv := mul_nonneg hC0 hs0
  have htT : t ≤ C * sv := hts.trans (le_mul_of_one_le_left hs0 hC)
  have hlow : ∀ n ≤ j, D.jetNormSq P n z ≤ (C * sv) ^ (2 * n + 4) := fun n hn =>
    calc D.jetNormSq P n z ≤ C * m := hIH n hn
      _ = C * sv ^ (2 * j + 4) := by rw [hsm]
      _ ≤ (C * sv) ^ (2 * n + 4) := mul_pow_le_mul_pow_of_one_le n j hC hs0 hs1 hn
  have hJ2 : D.FieldJetBound P (j + 2) z (C * sv) :=
    fieldJetBound_of_jetNormSq_le hT0 (hΦ.trans htT) fun n hn => hlow n (by omega)
  have hBg3 : D.BackgroundJetBound P τ (j + 3) z (C * sv) := backgroundJetBound_mono_scale (backgroundJetBound_mono_order hBg (by omega)) htT
  obtain ⟨hgradf, hlapf⟩ := (hCf D hD).2 z hz
  have hLf := (hlapf (C * sv) hBg3 hJ2).1
  obtain ⟨σ, hσ0, hσ⟩ := exists_nonneg_pow_eq (D.jetNormSq P (j + 1) z) (jetNormSq_nonneg _ _ _ _) (2 * j + 6)
    (by omega)
  have hT20 : 0 ≤ max (C * sv) σ := le_max_of_le_right hσ0
  have hJ3 : D.FieldJetBound P (j + 1 + 2) z (max (C * sv) σ) := by
    refine fieldJetBound_of_jetNormSq_le hT20 (hΦ.trans (htT.trans (le_max_left _ _))) fun n hn => ?_
    rcases Nat.lt_or_ge n (j + 1) with hn' | hn'
    · exact (hlow n (by omega)).trans (pow_le_pow_left₀ hT0 (le_max_left _ _) _)
    · obtain rfl : n = j + 1 := by omega
      calc D.jetNormSq P (j + 1) z = σ ^ (2 * j + 6) := hσ.symm
        _ ≤ (max (C * sv) σ) ^ (2 * j + 6) := pow_le_pow_left₀ hσ0 (le_max_right _ _) _
        _ = (max (C * sv) σ) ^ (2 * (j + 1) + 4) := by ring_nf
  have hBgJet : D.BackgroundJetBound P τ (j + 1 + 3) z (max (C * sv) σ) := backgroundJetBound_mono_scale hBg (htT.trans (le_max_left _ _))
  obtain ⟨hgradg, hlapg⟩ := (hCg D hD).2 z hz
  have hLg := (hlapg _ hBgJet hJ3).1
  have hg0 : 0 ≤ m⁻¹ * D.jetNormSq P (j + 1) z := mul_nonneg (inv_nonneg.2 hm.le) (jetNormSq_nonneg _ _ _ _)
  have hσm : σ ^ (2 * j + 6) = m * (m⁻¹ * D.jetNormSq P (j + 1) z) := by
    rw [hσ]; field_simp
  have hQ : (max (C * sv) σ) ^ (2 * (j + 1) + 6) ≤ C ^ (2 * (j + 1) + 6) * m +
      m * (1 + m⁻¹ * D.jetNormSq P (j + 1) z * √(m⁻¹ * D.jetNormSq P (j + 1) z)) := by
    refine (max_pow_le_pow_add_pow _ _ hT0 hσ0 _).trans (add_le_add ?_ ?_)
    · rw [← hsm]; exact mul_pow_le_pow_mul_pow_of_le j _ hC0 hs0 hs1 (by omega)
    · rw [show 2 * (j + 1) + 6 = 2 * j + 8 by ring]
      exact pow_le_mul_one_add_mul_sqrt_of_pow_eq j hm hm1 hg0 hσ0 hσm
  have hu : 1 ≤ 1 + m⁻¹ * D.jetNormSq P (j + 1) z * √(m⁻¹ * D.jetNormSq P (j + 1) z) := by
    have := mul_nonneg hg0 (Real.sqrt_nonneg (m⁻¹ * D.jetNormSq P (j + 1) z)); linarith
  refine ⟨mul_nonneg (inv_nonneg.2 hm.le) (jetNormSq_nonneg _ _ _ _), ?_, hg0,
    mul_nonneg (inv_nonneg.2 hm.le) (jetNormSq_nonneg _ _ _ _), ?_, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hm]
    calc D.jetNormSq P j z ≤ C * m := hIH j le_rfl
      _ = m * C := mul_comm _ _
  · rw [frameSumSecondDeriv_const_mul]
    refine inv_mul_sub_le_inv_mul_of_le hm hLf ?_ hCf0.le hB1
    rw [← hsm]; exact mul_pow_le_pow_mul_pow_of_le j _ hC0 hs0 hs1 (by omega)
  · rw [frameSumSecondDeriv_const_mul]
    exact inv_mul_sub_mul_le_inv_mul_of_le hm hLg hQ hu hCg0.le (pow_nonneg hC0 _) hB2
  · rw [frameGradientSq_const_mul]; exact inv_sq_mul_le_four_mul_inv_mul_of_le hgradf
  · rw [frameGradientSq_const_mul]; exact inv_sq_mul_le_four_mul_inv_mul_of_le hgradg

end JetBoundInduction
end MonopoleEquations
