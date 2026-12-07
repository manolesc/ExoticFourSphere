import MonopoleEquations.NeckSplicingLimits.AffineChartForest
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightIntegrals

theorem mem_annulus {z y : RealFourSpace} {c d : ℝ} : y ∈ annulus z c d ↔ c < ‖y - z‖ ∧ ‖y - z‖ < d := by
  simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]; tauto

theorem annulus_subset_annulus {z : RealFourSpace} {c d c' d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) : annulus z c' d' ⊆ annulus z c d := by
  intro y hy; rw [mem_annulus] at hy ⊢; constructor <;> linarith [hy.1, hy.2]

theorem neckWeight_nonneg (θ a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ neckWeight θ a b t := by
  unfold neckWeight; positivity

theorem neckWeight_le_neckWeight_of_le {θ θ' a a' b b' t : ℝ} (hθ' : 0 < θ') (hθ : θ' ≤ θ) (ha : 0 < a) (haa : a ≤ a')
    (hbb : b' ≤ b) (h1 : a' < t) (h2 : t < b') : neckWeight θ a b t ≤ neckWeight θ' a' b' t := by
  have ht : 0 < t := by linarith
  have hb' : 0 < b' := by linarith
  have ha' : 0 < a' := by linarith
  unfold neckWeight
  apply add_le_add
  · calc (a / t) ^ θ ≤ (a' / t) ^ θ :=
          Real.rpow_le_rpow (div_pos ha ht).le (div_le_div_of_nonneg_right haa ht.le) (by linarith)
      _ ≤ (a' / t) ^ θ' := Real.rpow_le_rpow_of_exponent_ge (div_pos ha' ht) ((div_le_one ht).2 h1.le) hθ
  · calc (t / b) ^ θ ≤ (t / b') ^ θ :=
          Real.rpow_le_rpow (div_pos ht (by linarith)).le (div_le_div_of_nonneg_left ht.le hb' hbb)
            (by linarith)
      _ ≤ (t / b') ^ θ' := Real.rpow_le_rpow_of_exponent_ge (div_pos ht hb') ((div_le_one hb').2 h2.le) hθ

theorem exists_eventually_le_neckWeight_div_sq {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam ρ : ι → ℝ}
    (hpos : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n) (h : NeckPointwiseDecay l f z lam ρ) :
    ∃ θ₀ > 0, ∀ θ ∈ Ioc 0 θ₀, ∀ η > 0, ∃ R₀ > 0, ∃ δ₀ > 0, ∀ R ≥ R₀, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l,
      ∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n),
        f n x ≤ η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖ ^ 2 := by
  obtain ⟨θ₀, hθ₀, H⟩ := h
  refine ⟨θ₀, hθ₀, fun θ hθ η hη => ?_⟩
  obtain ⟨R₀, hR₀, δ₀, hδ₀, Hn⟩ := H η hη
  refine ⟨R₀, hR₀, δ₀, hδ₀, fun R hR δ hδ => ?_⟩
  filter_upwards [Hn, hpos] with n hn hp x hx
  have hx' : x ∈ annulus (z n) (R₀ * lam n) (δ₀ * ρ n) :=
    annulus_subset_annulus (mul_le_mul_of_nonneg_right hR hp.1.le) (mul_le_mul_of_nonneg_right hδ.2 hp.2.le) hx
  refine (hn x hx').trans ?_
  have ht := mem_annulus.1 hx
  have hRl : 0 < R₀ * lam n := mul_pos hR₀ hp.1
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (neckWeight_le_neckWeight_of_le hθ.1 hθ.2 hRl
    (mul_le_mul_of_nonneg_right hR hp.1.le) (mul_le_mul_of_nonneg_right hδ.2 hp.2.le) ht.1 ht.2) hη.le

theorem neckWeight_sq_div_pow_four_le {θ a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    neckWeight θ a b t ^ 2 / t ^ 4 ≤
      2 * a ^ (2 * θ) * t ^ (-(2 * θ) - 4) + 2 * b ^ (-(2 * θ)) * t ^ (2 * θ - 4) := by
  have e4 : t ^ (4 : ℝ) = t ^ 4 := by exact_mod_cast Real.rpow_natCast t 4
  have eX : ((a / t) ^ θ) ^ 2 / t ^ 4 = a ^ (2 * θ) * t ^ (-(2 * θ) - 4) := by
    rw [sq, ← Real.rpow_add (div_pos ha ht), Real.div_rpow ha.le ht.le, Real.rpow_sub ht, e4,
      Real.rpow_neg ht.le, show θ + θ = 2 * θ by ring]
    field_simp
  have eY : ((t / b) ^ θ) ^ 2 / t ^ 4 = b ^ (-(2 * θ)) * t ^ (2 * θ - 4) := by
    rw [sq, ← Real.rpow_add (div_pos ht hb), Real.div_rpow ht.le hb.le, Real.rpow_sub ht, e4,
      Real.rpow_neg hb.le, show θ + θ = 2 * θ by ring]
    field_simp
  unfold neckWeight
  have h4 : 0 < t ^ 4 := by positivity
  have key : ((a / t) ^ θ + (t / b) ^ θ) ^ 2 ≤ 2 * ((a / t) ^ θ) ^ 2 + 2 * ((t / b) ^ θ) ^ 2 := by
    nlinarith [sq_nonneg ((a / t) ^ θ - (t / b) ^ θ)]
  calc ((a / t) ^ θ + (t / b) ^ θ) ^ 2 / t ^ 4
      ≤ (2 * ((a / t) ^ θ) ^ 2 + 2 * ((t / b) ^ θ) ^ 2) / t ^ 4 := div_le_div_of_nonneg_right key h4.le
    _ = 2 * (((a / t) ^ θ) ^ 2 / t ^ 4) + 2 * (((t / b) ^ θ) ^ 2 / t ^ 4) := by ring
    _ = _ := by rw [eX, eY]; ring

end NeckWeightIntegrals
end MonopoleEquations
