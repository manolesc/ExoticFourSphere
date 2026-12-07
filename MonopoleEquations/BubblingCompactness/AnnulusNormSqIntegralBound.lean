import MonopoleEquations.BubblingCompactness.AnnulusCovariantDerivEnergyBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x := by
  unfold iteratedCovariantDerivNormSq; positivity

theorem integral_norm_sq_annulus_le {W' W'' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {K κ CR εD bD CD M H b₀ a b a' b' : ℝ}
    {γ : Fin 4 → (W' →L[ℝ] W'')} {e : Frame} {Γ' : Connection W'} {χ : RealFourSpace → W'} {z : RealFourSpace}
    {j0 j1 : RealFourSpace → ℝ}
    (hChi : ∀ (γ : Fin 4 → (W' →L[ℝ] W'')) (e : Frame) (Γ : Connection W') (χ : RealFourSpace → W')
      (z : RealFourSpace) (a b B δ m₁ m₂ : ℝ), IsAnticommutingSymbol γ → 0 < a → a < b → b ≤ bD → 0 ≤ B → 0 < δ → δ ≤ 1 →
      e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 1 K →
      Γ.IsMetricOn (annulus z (a / 2) (2 * b)) → ContDiffOn ℝ ∞ χ (annulus z (a / 2) (2 * b)) →
      (∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e Γ γ χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ + B * ‖y - z‖ ^ (δ - 3) ∧
        ‖sumCovariantDerivSq e Γ χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ ^ 2 + εD * √(iteratedCovariantDerivNormSq e Γ 1 χ y) / ‖y - z‖ +
          B * ‖y - z‖ ^ (δ - 4)) →
      (∀ y, ‖y - z‖ = a → ‖χ y‖ ≤ m₁ / a ^ 2) → (∀ y, ‖y - z‖ = b → ‖χ y‖ ≤ m₂ / b ^ 2) →
      ∀ y ∈ annulus z a b, ‖χ y‖ ≤ CD * (m₁ * (a / ‖y - z‖) ^ (1 / 4 : ℝ) +
        m₂ * (‖y - z‖ / b) ^ (7 / 4 : ℝ) + B * ‖y - z‖ ^ δ) / ‖y - z‖ ^ 2)
    (hCD : 0 < CD) (hγ : IsAnticommutingSymbol γ) (hκ : 0 ≤ κ) (hCR : 0 ≤ CR) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hκM : κ * √M ≤ εD) (hκb : κ * b₀ ≤ εD) (hbD : b₀ ≤ bD)
    (he : e.IsSmoothOn (ball z b)) (hK : FrameBoundedOn e (ball z b) 2 K) (hΓ : Γ'.IsMetricOn (annulus z a b))
    (hχ : ContDiffOn ℝ ∞ χ (annulus z a b)) (hχj : ∀ y ∈ annulus z a b, ‖χ y‖ ^ 2 ≤ j0 y)
    (hbd : ∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e Γ' γ χ y‖ ≤ κ * (1 + √(j0 y)) ∧
      ‖sumCovariantDerivSq e Γ' χ y‖ ≤ κ * (1 + √(j0 y) + √(j0 y) * ‖χ y‖ + √(j1 y) + √(iteratedCovariantDerivNormSq e Γ' 1 χ y)))
    (hnn : ∀ y ∈ annulus z a b, 0 ≤ j0 y) (hnn1 : ∀ y ∈ annulus z a b, 0 ≤ j1 y)
    (hptwise : ∀ y ρ T, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ T → T ⊆ annulus z a b → MeasurableSet T →
      j0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ∫ x in T, j0 x) / ρ ^ 4)
    (hj0 : ∀ y, a' / 8 ≤ ‖y - z‖ → ‖y - z‖ ≤ 8 * b' → j0 y ≤ M / ‖y - z‖ ^ 4)
    (hj1 : ∀ x, a' / 4 ≤ ‖x - z‖ → ‖x - z‖ ≤ 4 * b' → j1 x ≤ H / ‖x - z‖ ^ 6)
    (ha' : 0 < a') (h1 : a ≤ a' / 16) (h2 : a' ≤ b') (h3 : 16 * b' ≤ b) (hbb : b ≤ b₀)
    (hb₀1 : b₀ ≤ 1) :
    (∫ y in annulus z a' b', ‖χ y‖ ^ 2) ≤ 3 * CD ^ 2 * volumeUnitBall *
      (4 * (256 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z (a' / 16) a', j0 y)) +
        2 * (256 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z b' (16 * b'), j0 y)) +
        2 * (κ * (1 + √M + √H)) ^ 2 * b' ^ 2) := by
  set E₁ := ∫ y in annulus z (a' / 16) a', j0 y with hE₁
  set E₂ := ∫ y in annulus z b' (16 * b'), j0 y with hE₂
  have hb' : 0 < b' := ha'.trans_le h2
  have hS1 : annulus z (a' / 16) a' ⊆ annulus z a b := annulus_subset_annulus h1 (by linarith)
  have hS2 : annulus z b' (16 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) h3
  have E1n : 0 ≤ E₁ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS1 hy)
  have E2n : 0 ≤ E₂ := setIntegral_nonneg (measurableSet_annulus _ _ _) fun y hy => hnn y (hS2 hy)
  set B := κ * (1 + √M + √H) with hBdef
  have hB : 0 ≤ B := by positivity
  have X1n : 0 ≤ 256 * CR * (κ ^ 6 * b' ^ 6 + E₁) := by positivity
  have X2n : 0 ≤ 256 * CR * (κ ^ 6 * b' ^ 6 + E₂) := by positivity
  set m₁ := √(256 * CR * (κ ^ 6 * b' ^ 6 + E₁)) with hm₁
  set m₂ := √(256 * CR * (κ ^ 6 * b' ^ 6 + E₂)) with hm₂
  have hk6 : 0 ≤ κ ^ 6 := by positivity
  have hyp : ∀ y ∈ annulus z (a' / 4) (4 * b'),
      ‖covariantFirstOrderOperator e Γ' γ χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ + B * ‖y - z‖ ^ ((1 : ℝ) - 3) ∧
      ‖sumCovariantDerivSq e Γ' χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ ^ 2 + εD * √(iteratedCovariantDerivNormSq e Γ' 1 χ y) / ‖y - z‖ +
        B * ‖y - z‖ ^ ((1 : ℝ) - 4) := by
    intro y hy
    have hy' := mem_annulus.1 hy
    have hya : y ∈ annulus z a b := annulus_subset_annulus (by linarith) (by linarith) hy
    have hr : 0 < ‖y - z‖ := by linarith
    have hκr : κ * ‖y - z‖ ≤ εD :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hκ) hκb
    exact le_and_le_of_decay_bounds hr (by linarith) hκ hM hH (norm_nonneg _) (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (hnn y hya)
      (hnn1 y hya) (hj0 y (by linarith) (by linarith)) (hj1 y (by linarith) (by linarith))
      hκM hκr (hbd y hya).1 (hbd y hya).2
  have bd1 : ∀ y, ‖y - z‖ = a' / 4 → ‖χ y‖ ≤ m₁ / (a' / 4) ^ 2 := by
    intro y hy
    have hya : y ∈ annulus z a b := mem_annulus.2 ⟨by linarith, by linarith⟩
    have hball : ball y (a' / 16) ⊆ annulus z (a' / 16) a' := ball_subset_annulus (by linarith) (by linarith)
    have hj := hptwise y (a' / 16) _ (by positivity) (by linarith) hball hS1 (measurableSet_annulus _ _ _)
    apply le_sqrt_div_sq_of_sq_le_div_pow_four X1n (by positivity) (norm_nonneg _)
    refine (hχj y hya).trans (hj.trans ?_)
    have hρ6 : (a' / 16) ^ 6 ≤ b' ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hn : CR * (κ ^ 6 * (a' / 16) ^ 6 + E₁) ≤ CR * (κ ^ 6 * b' ^ 6 + E₁) := by
      have := mul_le_mul_of_nonneg_left hρ6 hk6; nlinarith
    calc CR * (κ ^ 6 * (a' / 16) ^ 6 + E₁) / (a' / 16) ^ 4
        ≤ CR * (κ ^ 6 * b' ^ 6 + E₁) / (a' / 16) ^ 4 := by gcongr
      _ = 256 * CR * (κ ^ 6 * b' ^ 6 + E₁) / (a' / 4) ^ 4 := by field_simp; ring
  have bd2 : ∀ y, ‖y - z‖ = 4 * b' → ‖χ y‖ ≤ m₂ / (4 * b') ^ 2 := by
    intro y hy
    have hya : y ∈ annulus z a b := mem_annulus.2 ⟨by linarith, by linarith⟩
    have hball : ball y b' ⊆ annulus z b' (16 * b') := ball_subset_annulus (by linarith) (by linarith)
    have hj := hptwise y b' _ hb' (by linarith) hball hS2 (measurableSet_annulus _ _ _)
    rw [← hE₂] at hj
    apply le_sqrt_div_sq_of_sq_le_div_pow_four X2n (by positivity) (norm_nonneg _)
    refine (hχj y hya).trans (hj.trans ?_)
    apply le_of_eq
    field_simp; ring
  have hsub : annulus z (a' / 4 / 2) (2 * (4 * b')) ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have hb8 : ball z (2 * (4 * b')) ⊆ ball z b := ball_subset_ball (by linarith)
  have hc := hChi γ e Γ' χ z (a' / 4) (4 * b') B 1 m₁ m₂ hγ (by positivity) (by linarith)
    (by linarith) hB one_pos le_rfl (isSmoothOn_mono he hb8 isOpen_ball)
    (frameBoundedOn_mono hK hb8 (by norm_num)) (isMetricOn_mono hΓ hsub) (hχ.mono hsub) hyp bd1 bd2
  have hfi : IntegrableOn (fun y => ‖χ y‖ ^ 2) (annulus z a' b') :=
    integrableOn_annulus_of_continuousOn ((hχ.continuousOn.norm).pow 2) (by linarith) (by linarith)
  have hpt : ∀ y ∈ annulus z a' b', ‖χ y‖ ^ 2 ≤ 3 * CD ^ 2 * (m₁ ^ 2 * (a' / 4) ^ (1 / 2 : ℝ) *
      ‖y - z‖ ^ (-9 / 2 : ℝ) + m₂ ^ 2 * (4 * b') ^ (-7 / 2 : ℝ) * ‖y - z‖ ^ (-1 / 2 : ℝ) +
      B ^ 2 * ‖y - z‖ ^ (-2 : ℝ)) := by
    intro y hy
    have hy' := mem_annulus.1 hy
    have hy4 : y ∈ annulus z (a' / 4) (4 * b') := annulus_subset_annulus (by linarith) (by linarith) hy
    exact sq_le_of_le_rpow_sum_div_sq (by linarith) (by positivity) (by positivity) (norm_nonneg _) hCD.le (hc y hy4)
  have h := setIntegral_annulus_le_of_rpow_bound (D := CD) ha' h2 hfi hpt
  rw [hm₁, hm₂, Real.sq_sqrt X1n, Real.sq_sqrt X2n] at h
  exact h

end AnnulusIntegralEstimates
end MonopoleEquations
