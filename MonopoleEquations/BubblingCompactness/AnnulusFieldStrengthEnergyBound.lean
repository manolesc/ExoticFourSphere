import MonopoleEquations.BubblingCompactness.DecayWeightIntegralBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

variable {r s : ℕ}

theorem sqrt_le_of_le_sq {X ε : ℝ} (hε : 0 < ε) (h : X ≤ ε ^ 2) : √X ≤ ε := by
  calc √X ≤ √(ε ^ 2) := Real.sqrt_le_sqrt h
    _ = ε := Real.sqrt_sq hε.le

theorem setIntegral_mono_of_le {f g : RealFourSpace → ℝ} {S : Set RealFourSpace} (hS : MeasurableSet S) (hf : IntegrableOn f S)
    (hg : IntegrableOn g S) (h : ∀ y ∈ S, f y ≤ g y) : (∫ y in S, f y) ≤ ∫ y in S, g y :=
  setIntegral_mono_on hf hg hS h

theorem integral_annulus_fieldStrength_sq_le {K κ CE εE CR ε b₀ a b a' b' : ℝ} {e : Frame} {A : GaugePotential r s} {z : RealFourSpace}
    {j0 : RealFourSpace → ℝ}
    (hCE : ∀ (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (a b κ δ₁ δ₂ : ℝ), 0 < a → a ≤ b → δ₁ ≤ εE →
      δ₂ ≤ εE → e.IsSmoothOn (ball z (8 * b)) →
      FrameBoundedOn e (ball z (8 * b)) 0 K → ContDiffOn ℝ ∞ A (annulus z (a / 8) (8 * b)) →
      (∀ y ∈ annulus z (a / 4) (4 * b), ‖selfDualFieldStrength e A y‖ ≤ κ) →
      (∀ y ∈ annulus z (a / 8) (a / 2), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₁ / a ^ 2) →
      (∀ y ∈ annulus z (2 * b) (8 * b), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₂ / b ^ 2) →
      (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤ εE →
      (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤
        CE * (δ₁ ^ 2 + δ₂ ^ 2 + κ ^ 2 * b ^ 4))
    (hεE : 0 < εE) (hCR : 0 ≤ CR) (hεs : ε ≤ εE) (hsm : 32 ^ 4 * CR * (κ ^ 6 * b₀ + ε) ≤ εE ^ 2)
    (he : e.IsSmoothOn (ball z b)) (hK : FrameBoundedOn e (ball z b) 2 K) (hA : ContDiffOn ℝ ∞ A (annulus z a b))
    (hfP : ∀ y ∈ annulus z a b, ‖selfDualFieldStrength e A y‖ ≤ κ)
    (hgF : ∀ y ∈ annulus z a b, ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2 ≤ j0 y)
    (hnn : ∀ y ∈ annulus z a b, 0 ≤ j0 y) (hint : IntegrableOn j0 (annulus z a b))
    (hsmall : (∫ y in annulus z a b, j0 y) ≤ ε)
    (hpt : ∀ y ρ T, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ T → T ⊆ annulus z a b → MeasurableSet T →
      j0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ∫ x in T, j0 x) / ρ ^ 4)
    (ha' : 0 < a') (h1 : a ≤ a' / 16) (h2 : a' ≤ b') (h3 : 16 * b' ≤ b) (hbb : b ≤ b₀)
    (hb₀ : b₀ ≤ 1) :
    (∫ y in annulus z (a' / 4) (4 * b'), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤
      CE * (32 ^ 4 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z (a' / 16) a', j0 y) +
        16 * CR * (64 * κ ^ 6 * b' ^ 6 + ∫ y in annulus z b' (16 * b'), j0 y) + κ ^ 2 * b' ^ 4) := by
  set E₁ := ∫ y in annulus z (a' / 16) a', j0 y with hE₁
  set E₂ := ∫ y in annulus z b' (16 * b'), j0 y with hE₂
  have hb' : 0 < b' := ha'.trans_le h2
  have hb'1 : b' ≤ 1 := by linarith
  have hS1 : annulus z (a' / 16) a' ⊆ annulus z a b := annulus_subset_annulus h1 (by linarith)
  have hS2 : annulus z b' (16 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) h3
  have E1n : 0 ≤ E₁ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS1 hy)
  have E2n : 0 ≤ E₂ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS2 hy)
  have E1e : E₁ ≤ ε := (setIntegral_mono_set_of_nonneg hint hnn (measurableSet_annulus _ _ _) hS1).trans hsmall
  have E2e : E₂ ≤ ε := (setIntegral_mono_set_of_nonneg hint hnn (measurableSet_annulus _ _ _) hS2).trans hsmall
  have b6 : b' ^ 6 ≤ b₀ := (pow_le_of_le_one hb'.le hb'1 (by norm_num)).trans (by linarith)
  have hk6 : 0 ≤ κ ^ 6 := by positivity
  set X₁ := 32 ^ 4 * CR * (κ ^ 6 * b' ^ 6 + E₁) with hX₁
  set X₂ := 16 * CR * (64 * κ ^ 6 * b' ^ 6 + E₂) with hX₂
  have X1n : 0 ≤ X₁ := by positivity
  have X2n : 0 ≤ X₂ := by positivity
  have X1s : X₁ ≤ εE ^ 2 := by
    refine le_trans ?_ hsm
    have : κ ^ 6 * b' ^ 6 + E₁ ≤ κ ^ 6 * b₀ + ε := by nlinarith
    have h32 : (0 : ℝ) ≤ 32 ^ 4 * CR := by positivity
    simpa [hX₁, mul_assoc] using mul_le_mul_of_nonneg_left this h32
  have X2s : X₂ ≤ εE ^ 2 := by
    refine le_trans ?_ hsm
    have : 64 * κ ^ 6 * b' ^ 6 + E₂ ≤ 64 * (κ ^ 6 * b₀ + ε) := by nlinarith
    have : X₂ ≤ 16 * CR * (64 * (κ ^ 6 * b₀ + ε)) := by
      rw [hX₂]; exact mul_le_mul_of_nonneg_left this (by positivity)
    have h0 : 0 ≤ CR * (κ ^ 6 * b₀ + ε) := by
      have : 0 ≤ ε := E1n.trans E1e
      have : 0 ≤ b₀ := by linarith
      positivity
    nlinarith
  have pt1 : ∀ y ∈ annulus z (a' / 8) (a' / 2), ∀ i j, ‖fieldStrength e A y i j‖ ≤ √X₁ / a' ^ 2 := by
    intro y hy i j
    have hy' := mem_annulus.1 hy
    set ρ := ‖y - z‖ / 4 with hρ
    have hρ0 : 0 < ρ := by linarith
    have hball : ball y ρ ⊆ annulus z (a' / 16) a' := ball_subset_annulus (by linarith) (by linarith)
    have hj := hpt y ρ _ hρ0 (by linarith) hball hS1 (measurableSet_annulus _ _ _)
    have hya : y ∈ annulus z a b := annulus_subset_annulus (by linarith) (by linarith) hy
    have hf := (norm_apply_sq_le_sum_norm_sq (fieldStrength e A y) i j).trans (hgF y hya)
    apply le_sqrt_div_sq_of_sq_le_div_pow_four X1n ha' (norm_nonneg _)
    refine hf.trans (hj.trans ?_)
    have hρ6 : ρ ^ 6 ≤ b' ^ 6 := pow_le_pow_left₀ hρ0.le (by linarith) 6
    have hρa : a' / 32 ≤ ρ := by linarith
    have hn : CR * (κ ^ 6 * ρ ^ 6 + E₁) ≤ CR * (κ ^ 6 * b' ^ 6 + E₁) := by
      have := mul_le_mul_of_nonneg_left hρ6 hk6; nlinarith
    calc CR * (κ ^ 6 * ρ ^ 6 + E₁) / ρ ^ 4 ≤ CR * (κ ^ 6 * b' ^ 6 + E₁) / (a' / 32) ^ 4 := by
          gcongr
      _ = X₁ / a' ^ 4 := by rw [hX₁]; field_simp
  have hbound₂ : ∀ y ∈ annulus z (2 * b') (8 * b'), ∀ i j, ‖fieldStrength e A y i j‖ ≤ √X₂ / b' ^ 2 := by
    intro y hy i j
    have hy' := mem_annulus.1 hy
    set ρ := ‖y - z‖ / 4 with hρ
    have hρ0 : 0 < ρ := by linarith
    have hball : ball y ρ ⊆ annulus z b' (16 * b') := ball_subset_annulus (by linarith) (by linarith)
    have hj := hpt y ρ _ hρ0 (by linarith) hball hS2 (measurableSet_annulus _ _ _)
    have hya : y ∈ annulus z a b := annulus_subset_annulus (by linarith) (by linarith) hy
    have hf := (norm_apply_sq_le_sum_norm_sq (fieldStrength e A y) i j).trans (hgF y hya)
    apply le_sqrt_div_sq_of_sq_le_div_pow_four X2n hb' (norm_nonneg _)
    refine hf.trans (hj.trans ?_)
    have hρ6 : ρ ^ 6 ≤ (2 * b') ^ 6 := pow_le_pow_left₀ hρ0.le (by linarith) 6
    have hρa : b' / 2 ≤ ρ := by linarith
    have hn : CR * (κ ^ 6 * ρ ^ 6 + E₂) ≤ CR * (64 * κ ^ 6 * b' ^ 6 + E₂) := by
      have := mul_le_mul_of_nonneg_left hρ6 hk6
      have e : κ ^ 6 * (2 * b') ^ 6 = 64 * κ ^ 6 * b' ^ 6 := by ring
      nlinarith
    calc CR * (κ ^ 6 * ρ ^ 6 + E₂) / ρ ^ 4 ≤ CR * (64 * κ ^ 6 * b' ^ 6 + E₂) / (b' / 2) ^ 4 := by
          gcongr
      _ = X₂ / b' ^ 4 := by rw [hX₂]; field_simp; ring
  have hAo : annulus z (a' / 4) (4 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have hgFi : IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) (annulus z (a' / 4) (4 * b')) :=
    integrableOn_annulus_of_continuousOn (continuousOn_sum_norm_fieldStrength_sq (isSmoothOn_mono he (annulus_subset_ball (le_refl b)) (isOpen_annulus z a b)) hA)
      (by linarith) (by linarith)
  have hEsm : (∫ y in annulus z (a' / 4) (4 * b'), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤ εE := by
    refine le_trans ?_ hεs
    refine le_trans ?_ hsmall
    refine le_trans (setIntegral_mono_of_le (measurableSet_annulus _ _ _) hgFi (hint.mono_set hAo)
      (fun y hy => hgF y (hAo hy))) ?_
    exact setIntegral_mono_set_of_nonneg hint hnn (measurableSet_annulus _ _ _) hAo
  have hball8 : ball z (8 * b') ⊆ ball z b := ball_subset_ball (by linarith)
  have h := hCE e A z a' b' κ (√X₁) (√X₂) ha' h2 (sqrt_le_of_le_sq hεE X1s) (sqrt_le_of_le_sq hεE X2s)
    (isSmoothOn_mono he hball8 isOpen_ball) (frameBoundedOn_mono hK hball8 (by norm_num))
    (hA.mono (annulus_subset_annulus (by linarith) (by linarith))) (fun y hy => hfP y (hAo hy)) pt1 hbound₂ hEsm
  rw [Real.sq_sqrt X1n, Real.sq_sqrt X2n] at h
  exact h

end AnnulusIntegralEstimates
end MonopoleEquations
