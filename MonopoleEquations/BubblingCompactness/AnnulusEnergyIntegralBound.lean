import MonopoleEquations.BubblingCompactness.AnnulusNormSqIntegralBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem integral_energy_annulus_le {r s : ℕ} {K κ : ℝ} {C : ℕ → ℝ → ℝ}
    {εR CR CH εE CE CP εD bD CD ε b₀ M H : ℝ} (hrestrict : JetInequalitiesRestrictLocalLimit)
    (hEps : ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ κ : ℝ), 0 < ρ → ρ ≤ 1 →
      FrameBoundedOn e (ball x ρ) 2 K → JetDensityInequalities C 0 e (ball x ρ) κ j → IntegrableOn (j 0) (ball x ρ) →
      (∫ y in ball x ρ, j 0 y) ≤ εR →
      j 0 x ≤ CR * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4))
    (hHR : ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ t : ℝ), 0 < ρ → ρ ≤ 1 →
      FrameBoundedOn e (ball x ρ) 1 K → JetDensityInequalities C 1 e (ball x ρ) t j → (∀ y ∈ ball x ρ, j 0 y ≤ t ^ 4) →
      j 1 x ≤ CH * t ^ 4 * (t + 1 / ρ) ^ (2 * 1))
    (hCE : ∀ (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (a b κ δ₁ δ₂ : ℝ), 0 < a → a ≤ b → δ₁ ≤ εE →
      δ₂ ≤ εE → e.IsSmoothOn (ball z (8 * b)) →
      FrameBoundedOn e (ball z (8 * b)) 0 K → ContDiffOn ℝ ∞ A (annulus z (a / 8) (8 * b)) →
      (∀ y ∈ annulus z (a / 4) (4 * b), ‖selfDualFieldStrength e A y‖ ≤ κ) →
      (∀ y ∈ annulus z (a / 8) (a / 2), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₁ / a ^ 2) →
      (∀ y ∈ annulus z (2 * b) (8 * b), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₂ / b ^ 2) →
      (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤ εE →
      (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤
        CE * (δ₁ ^ 2 + δ₂ ^ 2 + κ ^ 2 * b ^ 4))
    (hPsi : ∀ (W : Type) [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (w : RealFourSpace → ℝ) (z : RealFourSpace) (b κ : ℝ)
      (S S' : Set RealFourSpace), 0 < b → 2 * b ≤ 1 →
      ((S = ball z b ∧ S' = ball z (2 * b)) ∨
        ∃ a, 0 < a ∧ 4 * a ≤ b ∧ S = annulus z a b ∧ S' = annulus z (a / 2) (2 * b)) →
      e.IsSmoothOn S' → FrameBoundedOn e S' 2 K → Γ.IsMetricOn S' → ContDiffOn ℝ ∞ ψ S' → IntegrableOn w S' →
      (∀ y ∈ S', ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ w y) →
      (∫ y in S, iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ CP * (κ ^ 2 * b ^ 2 + κ * ∫ y in S', w y))
    (hChi : ∀ (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
      [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')) (e : Frame) (Γ : Connection W) (χ : RealFourSpace → W)
      (z : RealFourSpace) (a b B δ m₁ m₂ : ℝ), IsAnticommutingSymbol γ → 0 < a → a < b → b ≤ bD → 0 ≤ B → 0 < δ → δ ≤ 1 →
      e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 1 K →
      Γ.IsMetricOn (annulus z (a / 2) (2 * b)) → ContDiffOn ℝ ∞ χ (annulus z (a / 2) (2 * b)) →
      (∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e Γ γ χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ + B * ‖y - z‖ ^ (δ - 3) ∧
        ‖sumCovariantDerivSq e Γ χ y‖ ≤ εD * ‖χ y‖ / ‖y - z‖ ^ 2 + εD * √(iteratedCovariantDerivNormSq e Γ 1 χ y) / ‖y - z‖ +
          B * ‖y - z‖ ^ (δ - 4)) →
      (∀ y, ‖y - z‖ = a → ‖χ y‖ ≤ m₁ / a ^ 2) → (∀ y, ‖y - z‖ = b → ‖χ y‖ ≤ m₂ / b ^ 2) →
      ∀ y ∈ annulus z a b, ‖χ y‖ ≤ CD * (m₁ * (a / ‖y - z‖) ^ (1 / 4 : ℝ) +
        m₂ * (‖y - z‖ / b) ^ (7 / 4 : ℝ) + B * ‖y - z‖ ^ δ) / ‖y - z‖ ^ 2)
    (hεE : 0 < εE) (hCR : 0 ≤ CR) (hCH : 0 ≤ CH) (hCP : 0 ≤ CP) (hCD : 0 < CD)
    (hεR : ε ≤ εR) (hεE' : ε ≤ εE) (hε0 : 0 ≤ ε) (hsm : 32 ^ 4 * CR * (κ ^ 6 * b₀ + ε) ≤ εE ^ 2)
    (hMdef : M = 256 * CR * (κ ^ 6 * b₀ + ε))
    (hHdef : H = CH * (κ + 2 * M + 1) ^ 4 * (κ + 2 * M + 1 + 8) ^ 2)
    (hκM : κ * √M ≤ εD) (hκb : κ * b₀ ≤ εD) (hbD : b₀ ≤ bD) (hb₀1 : b₀ ≤ 1)
    {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
    {γ : Fin 4 → (W' →L[ℝ] W'')} {e : Frame} {A : GaugePotential r s} {Γ : Connection W} {ψ : RealFourSpace → W}
    {Γ' : Connection W'} {χ : RealFourSpace → W'} {j : ℕ → RealFourSpace → ℝ} {z : RealFourSpace} {a b : ℝ}
    (hγ : IsAnticommutingSymbol γ) (hbb : b ≤ b₀) (he : e.IsSmoothOn (ball z b)) (hK : FrameBoundedOn e (ball z b) 2 K)
    (hsys : CoupledFieldSystemOn γ C κ e (annulus z a b) A Γ ψ Γ' χ j) (hint : IntegrableOn (j 0) (annulus z a b))
    (hsmall : (∫ y in annulus z a b, j 0 y) ≤ ε) {a' b' : ℝ} (ha' : 0 < a') (h1 : a ≤ a' / 16)
    (h2 : a' ≤ b') (h3 : 16 * b' ≤ b) :
    (∫ y in annulus z a' b', j 0 y) ≤
      CE * (32 ^ 4 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z (a' / 16) a', j 0 y) +
        16 * CR * (64 * κ ^ 6 * b' ^ 6 + ∫ y in annulus z b' (16 * b'), j 0 y) + κ ^ 2 * b' ^ 4) +
      CP * (κ ^ 2 * (2 * b') ^ 2 +
        κ * (κ * ((4 * b') ^ 4 * volumeUnitBall + b' * ε + (4 * b') ^ 4 * volumeUnitBall / b' ^ 3))) +
      3 * CD ^ 2 * volumeUnitBall *
      (4 * (256 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z (a' / 16) a', j 0 y)) +
        2 * (256 * CR * (κ ^ 6 * b' ^ 6 + ∫ y in annulus z b' (16 * b'), j 0 y)) +
        2 * (κ * (1 + √M + √H)) ^ 2 * b' ^ 2) := by
  have hb' : 0 < b' := ha'.trans_le h2
  have hb1 : b ≤ 1 := hbb.trans hb₀1
  have hκ : 0 ≤ κ := hsys.jetDensityInequalities.scale_nonneg
  have hnn : ∀ y ∈ annulus z a b, 0 ≤ j 0 y := fun y hy => hsys.jetDensityInequalities.nonneg 0 y hy
  have hgF : ∀ y ∈ annulus z a b, ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2 ≤ j 0 y := by
    intro y hy; rw [hsys.energyDensity_eq y hy]
    have := iteratedCovariantDerivNormSq_nonneg e Γ 1 ψ y; nlinarith [sq_nonneg ‖χ y‖]
  have hχj : ∀ y ∈ annulus z a b, ‖χ y‖ ^ 2 ≤ j 0 y := by
    intro y hy; rw [hsys.energyDensity_eq y hy]
    have := iteratedCovariantDerivNormSq_nonneg e Γ 1 ψ y
    have : 0 ≤ ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2 := by positivity
    linarith
  have hEps' : ∀ y ρ, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ annulus z a b →
      j 0 y ≤ CR * (κ ^ 6 * ρ ^ 2 + (∫ x in ball y ρ, j 0 x) / ρ ^ 4) := by
    intro y ρ hρ hρ1 hyb
    exact hEps e j y ρ κ hρ hρ1 (frameBoundedOn_mono hK (hyb.trans (annulus_subset_ball le_rfl)) le_rfl)
      ((hrestrict C 1 κ e j (annulus z a b)).1 hsys.jetDensityInequalities (ball y ρ) hyb isOpen_ball 0 (by norm_num) κ le_rfl)
      (hint.mono_set hyb) ((setIntegral_mono_set_of_nonneg hint hnn (measurableSet_annulus _ _ _) hyb).trans (hsmall.trans hεR))
  have hpt := le_setIntegral_div_pow_four_of_ball_bound hCR hEps' (measurableSet_annulus z a b) hint hnn
  have hball : ∀ y ρ, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ annulus z a b →
      j 0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ε) / ρ ^ 4 := by
    intro y ρ hρ hρ1 hyb
    refine (hpt y ρ _ hρ hρ1 hyb subset_rfl (measurableSet_annulus _ _ _)).trans ?_
    gcongr
  have hj0 := le_div_norm_pow_four_of_ball_bound (j0 := j 0) hCR hε0 ha' h1 h3 (by linarith) hb₀1 hball
  rw [← hMdef] at hj0
  have hM0 : 0 ≤ M := by
    rw [hMdef]; have : 0 ≤ b₀ := by linarith
    positivity
  have hH' : ∀ x ρ t, 0 < ρ → ρ ≤ 1 → (∀ y ∈ ball x ρ, a' / 8 ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ 8 * b') →
      κ ≤ t → (∀ y ∈ ball x ρ, j 0 y ≤ t ^ 4) → j 1 x ≤ CH * t ^ 4 * (t + 1 / ρ) ^ 2 := by
    intro x ρ t hρ hρ1 hreg ht hj
    have hxb : ball x ρ ⊆ annulus z a b := fun y hy => by
      have := hreg y hy
      exact mem_annulus.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    have := hHR e j x ρ t hρ hρ1 (frameBoundedOn_mono hK (hxb.trans (annulus_subset_ball le_rfl)) (by norm_num))
      ((hrestrict C 1 κ e j (annulus z a b)).1 hsys.jetDensityInequalities (ball x ρ) hxb isOpen_ball 1 le_rfl t ht) hj
    simpa using this
  have hj1 := le_div_norm_pow_six_of_ball_estimate (j0 := j 0) (j1 := j 1) hκ hM0 hCH ha' (by linarith) hj0 hH'
  rw [← hHdef] at hj1
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have pF := integral_annulus_fieldStrength_sq_le hCE hεE hCR hεE' hsm he hK hsys.contDiffOn_potential (fun y hy => (hsys.pointwise_norm_bounds y hy).1) hgF hnn
    hint hsmall hpt ha' h1 h2 h3 hbb hb₀1
  have pP := integral_annulus_iteratedCovariantDerivNormSq_le (hPsi W) hκ hCP he hK hsys.isMetricOn_connection hsys.contDiffOn_section
    (fun y hy => ⟨(hsys.pointwise_norm_bounds y hy).2.1, (hsys.pointwise_norm_bounds y hy).2.2.1⟩) hnn hint hsmall ha' h1 h2 h3 hb1
  have pX := integral_norm_sq_annulus_le (hChi W' W'') hCD hγ hκ hCR hM0 hH0 hκM hκb hbD he hK hsys.isMetricOn_spinorConnection hsys.contDiffOn_spinor hχj
    (fun y hy => ⟨(hsys.pointwise_norm_bounds y hy).2.2.2.1, (hsys.pointwise_norm_bounds y hy).2.2.2.2⟩) hnn
    (fun y hy => hsys.jetDensityInequalities.nonneg 1 y hy) hpt hj0 hj1 ha' h1 h2 h3 hbb hb₀1
  have heA : e.IsSmoothOn (annulus z a b) := isSmoothOn_mono he (annulus_subset_ball le_rfl) (isOpen_annulus _ _ _)
  have hcF := continuousOn_sum_norm_fieldStrength_sq heA hsys.contDiffOn_potential
  have hcC : ContinuousOn (fun y => ‖χ y‖ ^ 2) (annulus z a b) := (hsys.contDiffOn_spinor.continuousOn.norm).pow 2
  have s4 : annulus z (a' / 4) (4 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have s2 : annulus z (a' / 2) (2 * b') ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have s1 : annulus z a' b' ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have s24 : annulus z a' b' ⊆ annulus z (a' / 4) (4 * b') := annulus_subset_annulus (by linarith) (by linarith)
  have s22 : annulus z a' b' ⊆ annulus z (a' / 2) (2 * b') := annulus_subset_annulus (by linarith) (by linarith)
  have iF4 := integrableOn_annulus_of_continuousOn (c' := a' / 4) (d' := 4 * b') hcF (by linarith) (by linarith)
  have iF2 := integrableOn_annulus_of_continuousOn (c' := a' / 2) (d' := 2 * b') hcF (by linarith) (by linarith)
  have iC2 := integrableOn_annulus_of_continuousOn (c' := a' / 2) (d' := 2 * b') hcC (by linarith) (by linarith)
  have iS2 : IntegrableOn (fun y => iteratedCovariantDerivNormSq e Γ 1 ψ y) (annulus z (a' / 2) (2 * b')) := by
    refine (((hint.mono_set s2).sub iF2).sub iC2).congr_fun ?_ (measurableSet_annulus _ _ _)
    intro y hy
    simp only [Pi.sub_apply]
    rw [hsys.energyDensity_eq y (s2 hy)]; ring
  have iF1 := iF2.mono_set s22
  have iS1 := iS2.mono_set s22
  have iC1 := iC2.mono_set s22
  have hsplit : (∫ y in annulus z a' b', j 0 y) = (∫ y in annulus z a' b', ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2) +
      (∫ y in annulus z a' b', iteratedCovariantDerivNormSq e Γ 1 ψ y) + ∫ y in annulus z a' b', ‖χ y‖ ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_annulus _ _ _) (fun y hy => hsys.energyDensity_eq y (s1 hy))]
    rw [integral_add (f := fun y => ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2 + iteratedCovariantDerivNormSq e Γ 1 ψ y)
      (g := fun y => ‖χ y‖ ^ 2) (iF1.add iS1) iC1,
      integral_add (f := fun y => ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2) (g := fun y => iteratedCovariantDerivNormSq e Γ 1 ψ y)
        iF1 iS1]
  have mF : (∫ y in annulus z a' b', ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2) ≤
      ∫ y in annulus z (a' / 4) (4 * b'), ∑ i, ∑ k, ‖fieldStrength e A y i k‖ ^ 2 :=
    setIntegral_mono_set_of_nonneg iF4 (fun y _ => by positivity) (measurableSet_annulus _ _ _) s24
  have mS : (∫ y in annulus z a' b', iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ ∫ y in annulus z (a' / 2) (2 * b'), iteratedCovariantDerivNormSq e Γ 1 ψ y :=
    setIntegral_mono_set_of_nonneg iS2 (fun y _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (measurableSet_annulus _ _ _) s22
  rw [hsplit]
  linarith

end AnnulusIntegralEstimates
end MonopoleEquations
