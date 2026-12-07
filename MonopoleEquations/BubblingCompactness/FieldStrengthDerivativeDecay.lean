import MonopoleEquations.BubblingCompactness.InversionPullbackDerivativeDecay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

theorem contDiffOn_negInvPullbackPotential [Fact NegInvPullbackIsConformal] (A₁ : GaugePotential r s) (hA : ContDiff ℝ ∞ A₁) :
    ContDiffOn ℝ ∞ (negInvPullbackPotential A₁) {0}ᶜ := by
  have h := ((Fact.out : NegInvPullbackIsConformal) r s A₁ univ isOpen_univ hA.contDiffOn).2.1
  rwa [preimage_univ, ← compl_eq_univ_sdiff] at h

theorem norm_covDeriv_fieldStrength_eq_of_gaugeTransform [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] (A A₁ : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    (hA₁ : ContDiff ℝ ∞ A₁) (hg : IsClutchingMap g)
    (hAg : ∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (negInvPullbackPotential A₁) y) (I : List (Fin 4)) (i j : Fin 4)
    {y : RealFourSpace} (hy : y ≠ 0) :
    ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection A) I (fun x => fieldStrength Frame.flat A x i j) y‖ =
      ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection (negInvPullbackPotential A₁)) I (fun x => fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j) y‖ := by
  have hB := contDiffOn_negInvPullbackPotential A₁ hA₁
  have hU : IsSmoothUnitaryOn g {0}ᶜ := ⟨hg.1, fun x hx => hg.2 x hx⟩
  have G := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (negInvPullbackPotential A₁) g
    (flat_isSmoothOn isOpen_compl_singleton) hB hU
  have hEq : EqOn A (gaugeTransform Frame.flat g (negInvPullbackPotential A₁)) {0}ᶜ := fun x hx => hAg x hx
  have hloc := eqOn_iteratedCovariantDerivAlong Frame.flat isOpen_compl_singleton (Γ := adjointConnection A)
    (Γ' := adjointConnection (gaugeTransform Frame.flat g (negInvPullbackPotential A₁))) (u := fun x => fieldStrength Frame.flat A x i j)
    (u' := fun x => InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j))
    (fun x hx => by
      show (fun i => InfinitesimalGaugeAlgebra.bracket (A x i)) = fun i => InfinitesimalGaugeAlgebra.bracket (gaugeTransform Frame.flat g (negInvPullbackPotential A₁) x i)
      rw [hEq hx])
    (fun x hx => by
      show fieldStrength Frame.flat A x i j = InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j)
      rw [eqOn_fieldStrength Frame.flat isOpen_compl_singleton hEq hx]
      exact G.2.1 x hx i j) I hy
  rw [hloc, G.2.2.2.2.2.2.2 I _ (contDiffOn_fieldStrength_flat isOpen_compl_singleton hB i j) y hy,
    G.2.2.2.2.2.1 y hy]

theorem exists_norm_covDeriv_fieldStrength_le_on_closedBall (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (I : List (Fin 4)) (i j : Fin 4) :
    ∃ M : ℝ, ∀ y ∈ closedBall (0 : RealFourSpace) 1,
      ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection A) I (fun x => fieldStrength Frame.flat A x i j) y‖ ≤ M :=
  (isCompact_closedBall 0 1).exists_bound_of_continuousOn
    ((contDiffOn_iteratedCovariantDerivAlong_flat isOpen_univ (contDiffOn_adjointConnection hA.contDiffOn)
      (contDiffOn_fieldStrength_flat isOpen_univ hA.contDiffOn i j) I).continuousOn.mono (subset_univ _))

theorem exists_norm_covDeriv_fieldStrength_le_div_pow [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact FieldStrengthPullbackNaturality] [Fact NegInvPullbackIsConformal]
    [Fact CurvatureGaugeCovariant] (A A₁ : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s) (hA : ContDiff ℝ ∞ A)
    (hA₁ : ContDiff ℝ ∞ A₁) (hg : IsClutchingMap g)
    (hAg : ∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (negInvPullbackPotential A₁) y) (I : List (Fin 4)) (i j : Fin 4) :
    ∃ C : ℝ, ∀ y, ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection A) I (fun x => fieldStrength Frame.flat A x i j) y‖ ≤
      C / (1 + ‖y‖) ^ (4 + I.length) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_covDeriv_negInvPullback_le_div_pow A₁ hA₁ I i j
  obtain ⟨M, hM⟩ := exists_norm_covDeriv_fieldStrength_le_on_closedBall A hA I i j
  set m := 4 + I.length
  set X := max M C₁
  refine ⟨2 ^ m * X, fun y => ?_⟩
  have hd : 0 < (1 + ‖y‖) ^ m := by positivity
  rcases le_or_gt ‖y‖ 1 with h | h
  · have hb := hM y (mem_closedBall_zero_iff.2 h)
    have hX : 0 ≤ X := le_trans (norm_nonneg _) (le_trans hb (le_max_left _ _))
    have h2 : (1 + ‖y‖) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    rw [le_div_iff₀ hd]
    calc _ ≤ X * (1 + ‖y‖) ^ m := mul_le_mul_of_nonneg_right (le_trans hb (le_max_left _ _)) hd.le
      _ ≤ X * 2 ^ m := mul_le_mul_of_nonneg_left h2 hX
      _ = 2 ^ m * X := mul_comm _ _
  · have hy0 : y ≠ 0 := by rintro rfl; simp at h; linarith
    have hp : 0 < ‖y‖ ^ m := by positivity
    have hb := hC₁ y h.le
    rw [← norm_covDeriv_fieldStrength_eq_of_gaugeTransform A A₁ g hA₁ hg hAg I i j hy0] at hb
    rw [show I.length + 4 = m by omega] at hb
    have hC0 : 0 ≤ C₁ := by
      have := le_trans (norm_nonneg _) hb
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hp))
    have hX : 0 ≤ X := le_trans hC0 (le_max_right _ _)
    have h2 : (1 + ‖y‖) ^ m ≤ 2 ^ m * ‖y‖ ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
    calc _ ≤ C₁ / ‖y‖ ^ m := hb
      _ ≤ X / ‖y‖ ^ m := div_le_div_of_nonneg_right (le_max_right _ _) hp.le
      _ = 2 ^ m * X / (2 ^ m * ‖y‖ ^ m) := by field_simp
      _ ≤ 2 ^ m * X / (1 + ‖y‖) ^ m := div_le_div_of_nonneg_left (by positivity) hd h2

end FieldStrengthDecayAtInfinity
end MonopoleEquations
