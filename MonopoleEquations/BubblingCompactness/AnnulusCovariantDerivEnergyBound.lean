import MonopoleEquations.BubblingCompactness.AnnulusFieldStrengthEnergyBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem integral_annulus_iteratedCovariantDerivNormSq_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {K κ CP ε a b a' b' : ℝ}
    {e : Frame} {Γ : Connection W} {ψ : RealFourSpace → W} {z : RealFourSpace} {j0 : RealFourSpace → ℝ}
    (hPsi : ∀ (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (w : RealFourSpace → ℝ) (z : RealFourSpace) (b κ : ℝ)
      (S S' : Set RealFourSpace), 0 < b → 2 * b ≤ 1 →
      ((S = ball z b ∧ S' = ball z (2 * b)) ∨
        ∃ a, 0 < a ∧ 4 * a ≤ b ∧ S = annulus z a b ∧ S' = annulus z (a / 2) (2 * b)) →
      e.IsSmoothOn S' → FrameBoundedOn e S' 2 K → Γ.IsMetricOn S' → ContDiffOn ℝ ∞ ψ S' → IntegrableOn w S' →
      (∀ y ∈ S', ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ w y) →
      (∫ y in S, iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ CP * (κ ^ 2 * b ^ 2 + κ * ∫ y in S', w y))
    (hκ : 0 ≤ κ) (hCP : 0 ≤ CP)
    (he : e.IsSmoothOn (ball z b)) (hK : FrameBoundedOn e (ball z b) 2 K) (hΓ : Γ.IsMetricOn (annulus z a b))
    (hψ : ContDiffOn ℝ ∞ ψ (annulus z a b))
    (hψb : ∀ y ∈ annulus z a b, ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ κ * (1 + √(j0 y) * √(√(j0 y))))
    (hnn : ∀ y ∈ annulus z a b, 0 ≤ j0 y) (hint : IntegrableOn j0 (annulus z a b))
    (hsmall : (∫ y in annulus z a b, j0 y) ≤ ε)
    (ha' : 0 < a') (h1 : a ≤ a' / 16) (h2 : a' ≤ b') (h3 : 16 * b' ≤ b) (hb1 : b ≤ 1) :
    (∫ y in annulus z (a' / 2) (2 * b'), iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤
      CP * (κ ^ 2 * (2 * b') ^ 2 +
        κ * (κ * ((4 * b') ^ 4 * volumeUnitBall + b' * ε + (4 * b') ^ 4 * volumeUnitBall / b' ^ 3))) := by
  have hb' : 0 < b' := ha'.trans_le h2
  set S' := annulus z (a' / 2 / 2) (2 * (2 * b')) with hS'
  have hS'sub : S' ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have hS'ball : S' ⊆ ball z (4 * b') := annulus_subset_ball (by linarith)
  have hS'b : S' ⊆ ball z b := hS'sub.trans (annulus_subset_ball (le_refl b))
  have hE' : (∫ y in S', j0 y) ≤ ε := (setIntegral_mono_set_of_nonneg hint hnn (measurableSet_annulus _ _ _) hS'sub).trans hsmall
  obtain ⟨hwi, hwb⟩ := integral_weight_le_of_subset_ball (j0 := j0) (κ := κ) hb' hκ (measurableSet_annulus _ _ _) hS'ball
    (hint.mono_set hS'sub) hE'
  have hpw : ∀ y ∈ S', ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ κ * (1 + b' * j0 y + 1 / b' ^ 3) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hψb y (hS'sub hy)
    refine ⟨h1, h2.trans ?_⟩
    have := sqrt_mul_sqrt_sqrt_le_mul_add_inv_pow_three (hnn y (hS'sub hy)) hb'
    have : 1 + √(j0 y) * √(√(j0 y)) ≤ 1 + b' * j0 y + 1 / b' ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_left this hκ
  have h := hPsi e Γ ψ (fun y => κ * (1 + b' * j0 y + 1 / b' ^ 3)) z (2 * b') κ
    (annulus z (a' / 2) (2 * b')) S' (by positivity) (by linarith)
    (Or.inr ⟨a' / 2, by positivity, by linarith, rfl, rfl⟩)
    (isSmoothOn_mono he hS'b (isOpen_annulus _ _ _)) (frameBoundedOn_mono hK hS'b le_rfl) (isMetricOn_mono hΓ hS'sub)
    (hψ.mono hS'sub) hwi hpw
  refine h.trans ?_
  gcongr

end AnnulusIntegralEstimates
end MonopoleEquations
