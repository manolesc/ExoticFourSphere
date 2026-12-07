import MonopoleEquations.NeckSplicingLimits.GaugeConjugateTransportBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates

theorem norm_bounds_inner_neck_segment {z u d a₀ : RealFourSpace} {lam μ R R' ε B : ℝ} (hlam : 0 < lam) (hR : 0 < R) (ha₀ : 0 < ‖a₀‖)
    (hR' : R' * ‖a₀‖ = 2 * R) (hε : ε ≤ ‖a₀‖ / 4) (hε0 : 0 ≤ ε) (hd : ‖d - a₀‖ ≤ ε / 2)
    (hu : ‖u‖ ≤ R' * (ε / 2)) (hμ : R' * lam ≤ μ) (hup : (2 * ‖a₀‖ + ε) * μ < B) :
    (R * lam < ‖z + lam • u + (R' * lam) • d - z‖ ∧ ‖z + lam • u + (R' * lam) • d - z‖ < 4 * R * lam) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      R * lam < ‖z + lam • u + (R' * lam) • d + t • (z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)) - z‖ ∧
      ‖z + lam • u + (R' * lam) • d + t • (z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)) - z‖ < B ∧
      1 / 3 * (‖z + lam • u + (R' * lam) • d - z‖ + t * ‖z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)‖) ≤
      ‖z + lam • u + (R' * lam) • d + t • (z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)) - z‖ := by
  have hR'0 : 0 < R' := by
    by_contra h; push_neg at h; nlinarith
  set a := d + R'⁻¹ • u with ha_def
  have ha : ‖a - a₀‖ ≤ ε := by
    have : a - a₀ = (d - a₀) + R'⁻¹ • u := by rw [ha_def]; abel
    rw [this]
    calc _ ≤ ‖d - a₀‖ + ‖R'⁻¹ • u‖ := norm_add_le _ _
      _ = ‖d - a₀‖ + R'⁻¹ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR'0.le)]
      _ ≤ ε / 2 + R'⁻¹ * (R' * (ε / 2)) := by gcongr
      _ = ε := by field_simp; ring
  have hX : z + lam • u + (R' * lam) • d - z = (R' * lam) • a := by
    rw [ha_def, smul_add, smul_smul]
    have : R' * lam * R'⁻¹ = lam := by field_simp
    rw [this]; abel
  have hWX : z + lam • u + μ • d - (z + lam • u + (R' * lam) • d) = (μ - R' * lam) • d := by
    rw [sub_smul]; abel
  have hm : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ‖a₀‖ * (α + β) ≤ ‖α • a₀ + β • a₀‖ := fun α β hα hβ => by
    rw [← add_smul, norm_smul, Real.norm_of_nonneg (add_nonneg hα hβ)]; linarith
  have hd' : ‖d - a₀‖ ≤ ε := by linarith
  have hα : 0 ≤ R' * lam := by positivity
  have hRl : R' * lam * ‖a₀‖ = 2 * R * lam := by rw [mul_right_comm, hR']
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hX, norm_smul, Real.norm_of_nonneg hα]
    obtain ⟨-, -, -, h1, h2, -, -⟩ := norm_smul_add_smul_bounds_of_norm_sub_le hm ha hd' hα (le_refl (0 : ℝ))
    constructor
    · have : R' * lam * (‖a₀‖ - ε) ≤ R' * lam * ‖a‖ := mul_le_mul_of_nonneg_left h2 hα
      have : R' * lam * ε ≤ R' * lam * (‖a₀‖ / 4) := mul_le_mul_of_nonneg_left hε hα
      nlinarith
    · have : R' * lam * ‖a‖ ≤ R' * lam * (‖a₀‖ + ε) := mul_le_mul_of_nonneg_left h1 hα
      have : R' * lam * ε ≤ R' * lam * (‖a₀‖ / 4) := mul_le_mul_of_nonneg_left hε hα
      nlinarith
  · have hβ : 0 ≤ t * (μ - R' * lam) := mul_nonneg ht.1 (by linarith)
    have hpt : z + lam • u + (R' * lam) • d + t • (z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)) - z =
        (R' * lam) • a + (t * (μ - R' * lam)) • d := by
      rw [hWX, smul_smul, ← hX]; abel
    have hnorm : ‖z + lam • u + (R' * lam) • d - z‖ + t * ‖z + lam • u + μ • d - (z + lam • u + (R' * lam) • d)‖ =
        R' * lam * ‖a‖ + t * (μ - R' * lam) * ‖d‖ := by
      rw [hX, hWX, norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg (by linarith)]; ring
    rw [hpt, hnorm]
    obtain ⟨l1, -, l3, -, -, -, -⟩ := norm_smul_add_smul_bounds_of_norm_sub_le hm ha hd' hα hβ
    have hsum1 : R' * lam ≤ R' * lam + t * (μ - R' * lam) := by linarith
    have hsum2 : R' * lam + t * (μ - R' * lam) ≤ μ := by nlinarith [ht.2]
    have hs0 : 0 ≤ R' * lam + t * (μ - R' * lam) := by linarith
    have hup' := (norm_smul_add_smul_bounds_of_norm_sub_le hm ha hd' hα hβ).2.1
    refine ⟨?_, ?_, ?_⟩
    · have : (‖a₀‖ - ε) * (R' * lam) ≤ (‖a₀‖ - ε) * (R' * lam + t * (μ - R' * lam)) :=
        mul_le_mul_of_nonneg_left hsum1 (by linarith)
      nlinarith
    · have : (‖a₀‖ + ‖a₀‖ + ε) * (R' * lam + t * (μ - R' * lam)) ≤ (‖a₀‖ + ‖a₀‖ + ε) * μ :=
        mul_le_mul_of_nonneg_left hsum2 (by linarith)
      nlinarith
    · have : (‖a₀‖ + ‖a₀‖ + ε) * (R' * lam + t * (μ - R' * lam)) ≤
          (9 / 4 * ‖a₀‖) * (R' * lam + t * (μ - R' * lam)) := mul_le_mul_of_nonneg_right (by linarith) hs0
      have : (3 / 4 * ‖a₀‖) * (R' * lam + t * (μ - R' * lam)) ≤
          (‖a₀‖ - ε) * (R' * lam + t * (μ - R' * lam)) := mul_le_mul_of_nonneg_right (by linarith) hs0
      nlinarith

theorem norm_bounds_outer_neck_segment {z u d a₀ b₀ bb : RealFourSpace} {lam μ m ε ρ δ τ R : ℝ}
    (hm : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → m * (α + β) ≤ ‖α • a₀ + β • b₀‖) (hm0 : 0 < m) (hε0 : 0 ≤ ε)
    (hε : ε ≤ m / 2) (hεb : ε ≤ ‖b₀‖ / 4) (hμ : 0 < μ) (ha : ‖d + (lam / μ) • u - a₀‖ ≤ ε)
    (hb : ‖bb - b₀‖ ≤ ε) (hτ0 : 0 ≤ τ) (hτ : τ * (2 * ‖b₀‖) = δ) (hρ : 0 < ρ)
    (hup : (‖a₀‖ + ε) * μ < δ * ρ / 8) (hlow : R * lam < m / 2 * μ) :
    (δ * ρ / 4 < ‖z + lam • u + μ • d + (τ * ρ) • bb - z‖ ∧ ‖z + lam • u + μ • d + (τ * ρ) • bb - z‖ < δ * ρ) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      R * lam < ‖z + lam • u + μ • d + t • (z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)) - z‖ ∧
      ‖z + lam • u + μ • d + t • (z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)) - z‖ < δ * ρ ∧
      m / 2 / (‖a₀‖ + ‖b₀‖ + m / 2) * (‖z + lam • u + μ • d - z‖ +
        t * ‖z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)‖) ≤
      ‖z + lam • u + μ • d + t • (z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)) - z‖ := by
  set a := d + (lam / μ) • u with ha_def
  have hW : z + lam • u + μ • d - z = μ • a := by
    rw [ha_def, smul_add, smul_smul, mul_div_cancel₀ _ hμ.ne']; abel
  have hQW : z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d) = (τ * ρ) • bb := by abel
  have hτρ : 0 ≤ τ * ρ := mul_nonneg hτ0 hρ.le
  have hτb : τ * ρ * ‖b₀‖ = δ * ρ / 2 := by nlinarith
  obtain ⟨-, -, -, na1, -, nb1, nb2⟩ := norm_smul_add_smul_bounds_of_norm_sub_le hm ha hb hμ.le hτρ
  have hb0 : 0 ≤ ‖b₀‖ := norm_nonneg _
  have key1 : τ * ρ * ‖bb‖ ≤ τ * ρ * (‖b₀‖ + ε) := mul_le_mul_of_nonneg_left nb1 hτρ
  have key2 : τ * ρ * (‖b₀‖ - ε) ≤ τ * ρ * ‖bb‖ := mul_le_mul_of_nonneg_left nb2 hτρ
  have key3 : τ * ρ * ε ≤ τ * ρ * (‖b₀‖ / 4) := mul_le_mul_of_nonneg_left hεb hτρ
  have key4 : μ * ‖a‖ ≤ μ * (‖a₀‖ + ε) := mul_le_mul_of_nonneg_left na1 hμ.le
  refine ⟨?_, fun t ht => ?_⟩
  · have hQ : z + lam • u + μ • d + (τ * ρ) • bb - z = μ • a + (τ * ρ) • bb := by rw [← hW]; abel
    rw [hQ]
    have n1 : ‖μ • a‖ = μ * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hμ.le]
    have n2 : ‖(τ * ρ) • bb‖ = τ * ρ * ‖bb‖ := by rw [norm_smul, Real.norm_of_nonneg hτρ]
    constructor
    · have := norm_sub_norm_le ((τ * ρ) • bb) (-(μ • a))
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      nlinarith
    · have := norm_add_le (μ • a) ((τ * ρ) • bb)
      nlinarith
  · have hβ : 0 ≤ t * (τ * ρ) := mul_nonneg ht.1 hτρ
    have hpt : z + lam • u + μ • d + t • (z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)) - z =
        μ • a + (t * (τ * ρ)) • bb := by rw [hQW, smul_smul, ← hW]; abel
    have hnorm : ‖z + lam • u + μ • d - z‖ + t * ‖z + lam • u + μ • d + (τ * ρ) • bb - (z + lam • u + μ • d)‖ =
        μ * ‖a‖ + t * (τ * ρ) * ‖bb‖ := by
      rw [hW, hQW, norm_smul, norm_smul, Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg hτρ]; ring
    rw [hpt, hnorm]
    obtain ⟨l1, l2, l3, -, -, -, -⟩ := norm_smul_add_smul_bounds_of_norm_sub_le hm ha hb hμ.le hβ
    have hβ1 : t * (τ * ρ) * ‖bb‖ ≤ τ * ρ * ‖bb‖ := by
      have : t * (τ * ρ * ‖bb‖) ≤ 1 * (τ * ρ * ‖bb‖) :=
        mul_le_mul_of_nonneg_right ht.2 (by positivity)
      linarith
    have hs0 : 0 ≤ μ + t * (τ * ρ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have : (m - ε) * μ ≤ (m - ε) * (μ + t * (τ * ρ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · nlinarith
    · have hK : 0 < ‖a₀‖ + ‖b₀‖ + m / 2 := by positivity
      have : (‖a₀‖ + ‖b₀‖ + ε) * (μ + t * (τ * ρ)) ≤ (‖a₀‖ + ‖b₀‖ + m / 2) * (μ + t * (τ * ρ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hs0
      have hc0 : 0 ≤ m / 2 / (‖a₀‖ + ‖b₀‖ + m / 2) := by positivity
      calc m / 2 / (‖a₀‖ + ‖b₀‖ + m / 2) * (μ * ‖a‖ + t * (τ * ρ) * ‖bb‖)
          ≤ m / 2 / (‖a₀‖ + ‖b₀‖ + m / 2) * ((‖a₀‖ + ‖b₀‖ + m / 2) * (μ + t * (τ * ρ))) :=
            mul_le_mul_of_nonneg_left (l3.trans this) hc0
        _ = m / 2 * (μ + t * (τ * ρ)) := by field_simp
        _ ≤ (m - ε) * (μ + t * (τ * ρ)) := mul_le_mul_of_nonneg_right (by linarith) hs0
        _ ≤ _ := l1

end NeckTransportEstimates
end MonopoleEquations
