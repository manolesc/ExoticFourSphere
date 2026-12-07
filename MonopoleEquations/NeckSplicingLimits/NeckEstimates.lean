import MonopoleEquations.NeckSplicingLimits.NeckMassVanishing
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightIntegrals

theorem mul_neckWeight_div_sq_le_of_comparable_scales {θ c C₁ R R' δ δ' η' lam lam' ρ ρ' t s : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hC : 1 ≤ C₁)
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η') (hlam : 0 < lam) (hlam' : 0 < lam') (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (ht1 : R' * lam' < t) (_ht2 : t < δ' * ρ') (hs1 : c / 2 * t ≤ s)
    (hs2 : s ≤ 2 * C₁ * t) (hll : lam ≤ C₁ * lam') (hρρ : ρ' ≤ C₁ * ρ) (hR' : 2 * R * C₁ / c ≤ R')
    (hδ' : δ' ≤ δ / (2 * C₁ ^ 2)) (hδ'p : 0 < δ') :
    C₁ * (η' * c ^ 2 / (4 * C₁) * neckWeight θ (R * lam) (δ * ρ) s / s ^ 2) ≤
      η' * neckWeight θ (R' * lam') (δ' * ρ') t / t ^ 2 := by
  have hC0 : 0 < C₁ := by linarith
  have hR'p : 0 < R' := lt_of_lt_of_le (by positivity) hR'
  have ht : 0 < t := lt_trans (by positivity) ht1
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hom : neckWeight θ (R * lam) (δ * ρ) s ≤ neckWeight θ (R' * lam') (δ' * ρ') t := by
    unfold neckWeight
    apply add_le_add
    · apply Real.rpow_le_rpow (by positivity) _ hθ.le
      rw [div_le_div_iff₀ hs ht]
      calc R * lam * t ≤ R * (C₁ * lam') * t := by gcongr
        _ = (2 * R * C₁ / c) * lam' * (c / 2 * t) := by field_simp
        _ ≤ R' * lam' * s := by gcongr
    · apply Real.rpow_le_rpow (by positivity) _ hθ.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc s * (δ' * ρ') ≤ (2 * C₁ * t) * ((δ / (2 * C₁ ^ 2)) * (C₁ * ρ)) := by gcongr
        _ = t * (δ * ρ) := by field_simp
  have hom0 : 0 ≤ neckWeight θ (R * lam) (δ * ρ) s :=
    neckWeight_nonneg _ _ _ _ (by positivity) (by positivity) hs.le
  have hfac : C₁ * (η' * c ^ 2 / (4 * C₁)) / s ^ 2 ≤ η' / t ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : C₁ * (η' * c ^ 2 / (4 * C₁)) = η' * (c ^ 2 / 4) := by field_simp
    have h2 : (c / 2 * t) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    rw [e]
    calc η' * (c ^ 2 / 4) * t ^ 2 = η' * ((c / 2 * t) ^ 2) := by ring
      _ ≤ η' * s ^ 2 := mul_le_mul_of_nonneg_left h2 hη.le
  calc C₁ * (η' * c ^ 2 / (4 * C₁) * neckWeight θ (R * lam) (δ * ρ) s / s ^ 2)
      = (C₁ * (η' * c ^ 2 / (4 * C₁)) / s ^ 2) * neckWeight θ (R * lam) (δ * ρ) s := by ring
    _ ≤ (η' / t ^ 2) * neckWeight θ (R' * lam') (δ' * ρ') t := mul_le_mul hfac hom hom0 (by positivity)
    _ = η' * neckWeight θ (R' * lam') (δ' * ρ') t / t ^ 2 := by ring

theorem neckPointwiseDecay_of_comp_of_norm_sub_bounds {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam ρ : ι → ℝ}
    (hpos : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n) (hN : NeckPointwiseDecay l f z lam ρ) :
    ∀ (f' : ι → RealFourSpace → ℝ) (z' : ι → RealFourSpace) (lam' ρ' : ι → ℝ) (χ : RealFourSpace → RealFourSpace) (x₀ : RealFourSpace) (τ c C : ℝ), 0 < τ → 0 < c →
    0 ≤ C → (∀ x ∈ ball x₀ τ, ∀ y ∈ ball x₀ τ, c * ‖x - y‖ ≤ ‖χ x - χ y‖ ∧ ‖χ x - χ y‖ ≤ C * ‖x - y‖) →
    Tendsto z' l (𝓝 x₀) → (∀ᶠ n in l, 0 < lam' n ∧ 0 < ρ' n ∧ lam n ≤ C * lam' n ∧ ρ' n ≤ C * ρ n ∧
      ρ' n ≤ C ∧ ‖χ (z' n) - z n‖ ≤ C * lam n ∧ ∀ x ∈ ball x₀ τ, f' n x ≤ C * f n (χ x)) →
    NeckPointwiseDecay l f' z' lam' ρ' := by
  intro f' z' lam' ρ' χ x₀ τ c C hτ hc hC0 hbil hz hev
  obtain ⟨θ, hθ, H⟩ := hN
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hCmax : C ≤ max C 1 := le_max_left _ _
  set C₁ := max C 1
  have hC1p : 0 < C₁ := by linarith
  refine ⟨θ, hθ, fun η' hη' => ?_⟩
  obtain ⟨R, hR, δ, hδ, Hn⟩ := H (η' * c ^ 2 / (4 * C₁)) (by positivity)
  refine ⟨2 * R * C₁ / c + 2 * C₁ ^ 2 / c + C₁, by positivity,
    min (δ / (2 * C₁ ^ 2)) (τ / (2 * C₁)), by positivity, ?_⟩
  have hz' : ∀ᶠ n in l, dist (z' n) x₀ < τ / 2 := (Metric.tendsto_nhds.1 hz) _ (by positivity)
  filter_upwards [Hn, hpos, hev, hz'] with n hn hp he hzn x hx
  obtain ⟨hl', hr', hll, hρρ, hρC, hχz, hf'⟩ := he
  set R' := 2 * R * C₁ / c + 2 * C₁ ^ 2 / c + C₁ with hR'def
  set δ' := min (δ / (2 * C₁ ^ 2)) (τ / (2 * C₁)) with hδ'def
  have hδ'p : 0 < δ' := by positivity
  have ht := mem_annulus.1 hx
  set t := ‖x - z' n‖ with htdef
  have hA : 0 ≤ 2 * R * C₁ / c := by positivity
  have hB : 0 ≤ 2 * C₁ ^ 2 / c := by positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have hll1 : lam n ≤ C₁ * lam' n := hll.trans (mul_le_mul_of_nonneg_right hCmax hl'.le)
  have hρρ1 : ρ' n ≤ C₁ * ρ n := hρρ.trans (mul_le_mul_of_nonneg_right hCmax hp.2.le)
  have hδτ : δ' * ρ' n ≤ τ / 2 := by
    calc δ' * ρ' n ≤ (τ / (2 * C₁)) * C₁ :=
          mul_le_mul (min_le_right _ _) (hρC.trans hCmax) hr'.le (by positivity)
      _ = τ / 2 := by field_simp
  have hxb : x ∈ ball x₀ τ := by
    rw [mem_ball]
    calc dist x x₀ ≤ dist x (z' n) + dist (z' n) x₀ := dist_triangle _ _ _
      _ < τ := by rw [dist_eq_norm]; linarith [ht.2]
  have hzb : z' n ∈ ball x₀ τ := by rw [mem_ball]; linarith
  have hL := hbil x hxb (z' n) hzb
  set s := ‖χ x - z n‖ with hsdef
  have tri1 : s ≤ ‖χ x - χ (z' n)‖ + ‖χ (z' n) - z n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have tri2 : ‖χ x - χ (z' n)‖ ≤ s + ‖χ (z' n) - z n‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (χ x) (z n) (χ (z' n))
    rwa [norm_sub_rev (z n)] at this
  have hRl : R' * lam' n < t := ht.1
  have hlt : lam n ≤ t := by
    have : C₁ * lam' n ≤ R' * lam' n := mul_le_mul_of_nonneg_right (by linarith) hl'.le
    linarith
  have hlt2 : C₁ * lam n ≤ c / 2 * t := by
    have h1 : C₁ * lam n ≤ C₁ * (C₁ * lam' n) := mul_le_mul_of_nonneg_left hll1 hC1p.le
    have h2 : C₁ * (C₁ * lam' n) = c / 2 * ((2 * C₁ ^ 2 / c) * lam' n) := by field_simp
    have h3 : (2 * C₁ ^ 2 / c) * lam' n ≤ R' * lam' n := mul_le_mul_of_nonneg_right (by linarith) hl'.le
    have h4 : c / 2 * ((2 * C₁ ^ 2 / c) * lam' n) ≤ c / 2 * t :=
      mul_le_mul_of_nonneg_left (h3.trans hRl.le) (by positivity)
    linarith
  have hχz1 : ‖χ (z' n) - z n‖ ≤ C₁ * lam n := hχz.trans (mul_le_mul_of_nonneg_right hCmax hp.1.le)
  have hs1 : c / 2 * t ≤ s := by linarith [hL.1]
  have hs2 : s ≤ 2 * C₁ * t := by
    have : C * t ≤ C₁ * t := mul_le_mul_of_nonneg_right hCmax ht0.le
    have : C₁ * lam n ≤ C₁ * t := mul_le_mul_of_nonneg_left hlt hC1p.le
    linarith [hL.2]
  have hsann : χ x ∈ annulus (z n) (R * lam n) (δ * ρ n) := by
    rw [mem_annulus]
    constructor
    · have h1 : R * lam n ≤ R * (C₁ * lam' n) := mul_le_mul_of_nonneg_left hll1 hR.le
      have h2 : R * (C₁ * lam' n) = c / 2 * ((2 * R * C₁ / c) * lam' n) := by field_simp
      have h3 : (2 * R * C₁ / c) * lam' n ≤ R' * lam' n := mul_le_mul_of_nonneg_right (by linarith) hl'.le
      have h4 : c / 2 * ((2 * R * C₁ / c) * lam' n) < c / 2 * t :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt h3 hRl) (by positivity)
      linarith
    · have h1 : 2 * C₁ * t < 2 * C₁ * (δ' * ρ' n) := mul_lt_mul_of_pos_left ht.2 (by positivity)
      have h2 : 2 * C₁ * (δ' * ρ' n) ≤ 2 * C₁ * ((δ / (2 * C₁ ^ 2)) * (C₁ * ρ n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (min_le_left _ _) hρρ1 hr'.le (by positivity)
      have h3 : 2 * C₁ * ((δ / (2 * C₁ ^ 2)) * (C₁ * ρ n)) = δ * ρ n := by field_simp
      linarith
  have hfn := hn (χ x) hsann
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hq : 0 ≤ η' * c ^ 2 / (4 * C₁) * neckWeight θ (R * lam n) (δ * ρ n) s / s ^ 2 := by
    have := neckWeight_nonneg θ (R * lam n) (δ * ρ n) s (mul_pos hR hp.1).le (mul_pos hδ hp.2).le hs0.le
    positivity
  calc f' n x ≤ C * f n (χ x) := hf' x hxb
    _ ≤ C * (η' * c ^ 2 / (4 * C₁) * neckWeight θ (R * lam n) (δ * ρ n) s / s ^ 2) :=
        mul_le_mul_of_nonneg_left hfn hC0
    _ ≤ C₁ * (η' * c ^ 2 / (4 * C₁) * neckWeight θ (R * lam n) (δ * ρ n) s / s ^ 2) :=
        mul_le_mul_of_nonneg_right hCmax hq
    _ ≤ η' * neckWeight θ (R' * lam' n) (δ' * ρ' n) t / t ^ 2 :=
        mul_neckWeight_div_sq_le_of_comparable_scales hθ hc hC1 hR hδ hη' hp.1 hl' hp.2 hr' ht.1 ht.2 hs1 hs2 hll1 hρρ1 (by linarith)
          (min_le_left _ _) hδ'p

end NeckWeightIntegrals

theorem neckEstimates : NeckEstimates := by
  intro ι l f z lam ρ hpos hN
  exact ⟨NeckWeightIntegrals.exists_eventually_le_neckWeight_div_sq hpos hN, NeckWeightIntegrals.neckMassVanishes_of_abs_le_mul hpos hN, NeckWeightIntegrals.neckPointwiseDecay_of_comp_of_norm_sub_bounds hpos hN⟩

instance instFactNeckEstimates : Fact NeckEstimates := ⟨neckEstimates⟩

end MonopoleEquations
