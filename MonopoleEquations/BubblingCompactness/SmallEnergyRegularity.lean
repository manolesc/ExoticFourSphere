import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PowerRootInequalities

theorem max_pow_six_le_add (a b : ℝ) : max a b ^ 6 ≤ a ^ 6 + b ^ 6 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have : 0 ≤ a ^ 6 := by positivity
    linarith
  · rw [max_eq_left h]; have : 0 ≤ b ^ 6 := by positivity
    linarith

theorem sqrt_sqrt_pow_six {u : ℝ} (hu : 0 ≤ u) : (√(√u)) ^ 6 = u * √u := by
  have h1 : (√(√u)) ^ 2 = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have h2 : (√u) ^ 2 = u := Real.sq_sqrt hu
  calc (√(√u)) ^ 6 = ((√(√u)) ^ 2) ^ 3 := by ring
    _ = (√u) ^ 2 * √u := by rw [h1]; ring
    _ = u * √u := by rw [h2]

theorem sqrt_sqrt_pow_four {u : ℝ} (hu : 0 ≤ u) : (√(√u)) ^ 4 = u := by
  have h1 : (√(√u)) ^ 2 = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have h2 : (√u) ^ 2 = u := Real.sq_sqrt hu
  calc (√(√u)) ^ 4 = ((√(√u)) ^ 2) ^ 2 := by ring
    _ = u := by rw [h1, h2]

end PowerRootInequalities

open PowerRootInequalities in
theorem smallEnergyRegularity_holds [Fact SubsolutionEpsilonRegularity] : SmallEnergyRegularity := by
  intro K C
  set C₁ : ℝ := |C 0 1| + 1 with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨ε, C₂, hε, hC₂, hH⟩ := (Fact.out : SubsolutionEpsilonRegularity) K C₁
  refine ⟨ε, C₂ * (C₁ + 1), hε, by positivity, ?_⟩
  intro e j x ρ κ hρ hρ1 hK hB hint hen
  have hκ : 0 ≤ κ := hB.scale_nonneg
  have hlap : ∀ y ∈ ball x ρ, 0 ≤ j 0 y ∧
      -(C₁ * κ ^ 6 + C₁ * (j 0 y * √(j 0 y))) ≤ frameSumSecondDeriv e (j 0) y := by
    intro y hy
    have hu := hB.nonneg 0 y hy
    refine ⟨hu, ?_⟩
    set t := max κ (√(√(j 0 y))) with ht
    have hκt : κ ≤ t := le_max_left _ _
    have ht0 : 0 ≤ t := hκ.trans hκt
    have hjt : ∀ i ≤ 0, j i y ≤ t ^ (2 * i + 4) := by
      intro i hi
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      calc j 0 y = (√(√(j 0 y))) ^ 4 := (sqrt_sqrt_pow_four hu).symm
        _ ≤ t ^ (2 * 0 + 4) := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h1 := hB.le_frameSumSecondDeriv 0 le_rfl 1 one_pos y hy t hκt hjt
    have h2 : t ^ 6 ≤ κ ^ 6 + j 0 y * √(j 0 y) := by
      have := max_pow_six_le_add κ (√(√(j 0 y)))
      rwa [sqrt_sqrt_pow_six hu] at this
    have h3 : 0 ≤ j (0 + 1) y := hB.nonneg _ y hy
    have h4 := mul_le_mul_of_nonneg_left h2 hC₁.le
    have h5 : C 0 1 * t ^ 6 ≤ C₁ * t ^ 6 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith [hC₁def])) (by positivity)
    norm_num at h1
    norm_num at h3
    linarith
  have hfin := hH e (j 0) x ρ (C₁ * κ ^ 6) hρ hρ1 (by positivity) hB.frame_isSmoothOn hK
    (hB.contDiffOn 0) hint hlap hen
  have hE : 0 ≤ (∫ y in ball x ρ, j 0 y) / ρ ^ 4 :=
    div_nonneg (setIntegral_nonneg measurableSet_ball fun y hy => hB.nonneg 0 y hy) (by positivity)
  have ha : 0 ≤ κ ^ 6 * ρ ^ 2 := by positivity
  have hmain : C₁ * κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4 ≤
      (C₁ + 1) * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4) := by
    nlinarith [mul_nonneg hC₁.le hE]
  calc j 0 x ≤ C₂ * (C₁ * κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4) := hfin
    _ ≤ C₂ * ((C₁ + 1) * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4)) :=
      mul_le_mul_of_nonneg_left hmain hC₂.le
    _ = C₂ * (C₁ + 1) * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4) := by ring

instance instFactSmallEnergyRegularity [Fact SubsolutionEpsilonRegularity] : Fact SmallEnergyRegularity := ⟨smallEnergyRegularity_holds⟩

end MonopoleEquations
