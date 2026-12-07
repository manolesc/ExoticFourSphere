import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightAnnulus

theorem neckWeight_nonneg (θ : ℝ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ neckWeight θ a b t :=
  add_nonneg (Real.rpow_nonneg (div_nonneg ha ht) _) (Real.rpow_nonneg (div_nonneg ht hb) _)

theorem annulus_subset_annulus_of_le_right {p : RealFourSpace} {a b c : ℝ} (hbc : b ≤ c) : annulus p a b ⊆ annulus p a c :=
  fun _ hx => ⟨ball_subset_ball hbc hx.1, hx.2⟩

theorem annulus_subset_annulus_of_le_left {p : RealFourSpace} {a b c : ℝ} (hab : a ≤ b) : annulus p b c ⊆ annulus p a c :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (closedBall_subset_closedBall hab h)⟩

theorem eventually_inv_succ_small_and_cast_large {η Λ R₀ δ₀ : ℝ} (hη : 0 < η) (hδ₀ : 0 < δ₀) :
    ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ η / 2 ∧ Λ ≤ (m : ℝ) + 1 ∧ R₀ ≤ (m : ℝ) ∧
      1 / ((m : ℝ) + 1) ≤ δ₀ := by
  have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ η / 2 :=
    h0.eventually (eventually_le_nhds (by positivity))
  have h2 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ δ₀ := h0.eventually (eventually_le_nhds hδ₀)
  have h3 : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Λ)
  have h4 : ∀ᶠ m : ℕ in atTop, R₀ ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R₀)
  filter_upwards [h1, h2, h3, h4] with m a b c d
  exact ⟨a, by linarith, d, b⟩

end NeckWeightAnnulus
open NeckWeightAnnulus

theorem existsUniformNeckUnitaryOfDecay [Fact ExistsNeckGaugeOfDecay] [Fact FactorwiseNormalizeIsSmoothRetraction] : ExistsUniformNeckUnitaryOfDecay := by
  intro r s ι l U A z lam L L₀ z' ρ L' L₀' W att g g' v A' K K' hE hv hK hK' hF hF' hA' hN
  obtain ⟨θ, hθ, H⟩ := (Fact.out : ExistsNeckGaugeOfDecay) r s ι l U A z lam L L₀ z' ρ L' L₀' W att g g' v A' K K'
    hE hv hK hK' hF hF' hA' hN
  have H' := fun k : ℕ => H (1 / ((k : ℝ) + 1)) (by positivity) ((k : ℝ) + 1)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith) (k : ℝ) (1 / ((k : ℝ) + 1)) (by positivity)
  choose Rk hRk δk hδk ιk hιk hev using H'
  obtain ⟨ι₀, hι₀, φ, hφ, hlim⟩ := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.tendsto_subseq hιk
  refine ⟨ι₀, hι₀, ?_⟩
  unfold HasNeckAlmostFlatGauge
  refine ⟨θ, hθ, ?_⟩
  intro η hη Λ hΛ R₀ δ₀ hδ₀
  have hstar : Tendsto (fun j => star (ιk (φ j))) atTop (𝓝 (star ι₀)) :=
    (continuous_star.tendsto ι₀).comp hlim
  have hclose : ∀ᶠ j in atTop, ‖star (ιk (φ j)) - star ι₀‖ ≤ η / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hstar).eventually
      (eventually_le_nhds (show (0 : ℝ) < η / 2 by positivity))
    exact this
  obtain ⟨j, hj, hm1, hm2, hm3, hm4⟩ :=
    (hclose.and (hφ.tendsto_atTop.eventually (eventually_inv_succ_small_and_cast_large (Λ := Λ) (R₀ := R₀) hη hδ₀))).exists
  set m := φ j with hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR : 0 ≤ Rk m := hm0.trans (hRk m)
  have hδ : 0 < δk m := (hδk m).1
  refine ⟨Rk m, hm3.trans (hRk m), δk m, ⟨hδ, (hδk m).2.trans hm4⟩, ?_⟩
  filter_upwards [hev m, hE.eventually_scale_pos] with n hn hp
  obtain ⟨σ, h1, h2, h3, h4⟩ := hn
  obtain ⟨hl, hρ, -⟩ := hp
  have hle : 1 / ((m : ℝ) + 1) ≤ η := hm1.trans (by linarith)
  refine ⟨σ, h1, ?_, ?_, ?_⟩
  · intro x hx
    have hω := neckWeight_nonneg θ (mul_nonneg hR hl.le) (mul_pos hδ hρ).le (norm_nonneg (x - z n))
    exact (h2 x hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hω) (norm_nonneg _))
  · intro y hy
    have hw : Λ * Rk m * lam n ≤ ((m : ℝ) + 1) * Rk m * lam n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hR) hl.le
    exact (h3 y (annulus_subset_annulus_of_le_right hw hy)).trans hle
  · intro y hy
    have hΛ0 : 0 < Λ := by linarith
    have hw : δk m * ρ n / ((m : ℝ) + 1) ≤ δk m * ρ n / Λ :=
      div_le_div_of_nonneg_left (mul_pos hδ hρ).le hΛ0 hm2
    have hy' := (h4 y (annulus_subset_annulus_of_le_left hw hy)).trans hm1
    calc ‖σ (affineRescale (z' n) (ρ n) (L' n) y) * star (g' n y) - star ι₀‖
        = ‖(σ (affineRescale (z' n) (ρ n) (L' n) y) * star (g' n y) - star (ιk m)) +
            (star (ιk m) - star ι₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖σ (affineRescale (z' n) (ρ n) (L' n) y) * star (g' n y) - star (ιk m)‖ +
            ‖star (ιk m) - star ι₀‖ := norm_add_le _ _
      _ ≤ η := by linarith

instance instFactExistsUniformNeckUnitaryOfDecay [Fact ExistsNeckGaugeOfDecay] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact ExistsUniformNeckUnitaryOfDecay :=
  ⟨existsUniformNeckUnitaryOfDecay⟩

end MonopoleEquations
