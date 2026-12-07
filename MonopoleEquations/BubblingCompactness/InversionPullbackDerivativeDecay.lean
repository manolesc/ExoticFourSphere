import MonopoleEquations.BubblingCompactness.RescaledInversionPullback
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

theorem exists_norm_covDeriv_negInvPullback_le_div_pow [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact FieldStrengthPullbackNaturality] [Fact NegInvPullbackIsConformal]
    (A₁ : GaugePotential r s) (hA : ContDiff ℝ ∞ A₁) (I : List (Fin 4)) (i j : Fin 4) :
    ∃ C : ℝ, ∀ y : RealFourSpace, 1 ≤ ‖y‖ →
      ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection (negInvPullbackPotential A₁)) I (fun x => fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j) y‖ ≤
        C / ‖y‖ ^ (I.length + 4) := by
  have hq : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ :=
    ((Fact.out : NegInvPullbackIsConformal) r s A₁ univ isOpen_univ hA.contDiffOn).1.1
  let Γf : ℝ → Connection (InfinitesimalGaugeAlgebra r s) := fun R => adjointConnection (fun x => R • negInvPullbackPotential A₁ (0 + R • x))
  let sf : ℝ → RealFourSpace → InfinitesimalGaugeAlgebra r s := fun R x => R ^ 4 • fieldStrength Frame.flat (negInvPullbackPotential A₁) (0 + R • x) i j
  have hΓ : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) (0 + I.length) Γf := by
    have h := uniformContDiffBound_of_contDiffOn_inv_scale (fun p => adjointAction (rescaledNegInvPullbackPotential A₁ p)) (adjointAction.contDiff.comp_contDiffOn (contDiffOn_rescaledNegInvPullbackPotential hq hA))
      (0 + I.length)
    refine ((Fact.out : UniformContDiffBoundClosure) ℝ RealFourSpace (Fin 4 → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) (Fin 4 → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s))
      (Fin 4 → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) principalIciOne (fun _ => unitAnnulus)).1 _ _ Γf h
      (eventually_principalIciOne fun R hR => fun x _ => ?_)
    show adjointAction (R • negInvPullbackPotential A₁ (0 + R • x)) = adjointAction (rescaledNegInvPullbackPotential A₁ (R⁻¹, x))
    rw [smul_negInvPullbackPotential_smul_eq A₁ (by positivity)]
  have hs : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) (0 + I.length) sf := by
    have h := uniformContDiffBound_of_contDiffOn_inv_scale (rescaledNegInvPullbackFieldStrength A₁ i j) (contDiffOn_rescaledNegInvPullbackFieldStrength hq hA i j) (0 + I.length)
    exact ((Fact.out : UniformContDiffBoundClosure) ℝ RealFourSpace (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) principalIciOne (fun _ => unitAnnulus)).1 _ _ sf h
      (eventually_principalIciOne fun R hR => fun x hx => pow_smul_fieldStrength_negInvPullbackPotential_eq A₁ hA hq (by positivity) (ne_zero_of_mem_unitAnnulus hx) i j)
  obtain ⟨C, hC⟩ := ((Fact.out : CovariantCoordinateBounds) ℝ (InfinitesimalGaugeAlgebra r s) principalIciOne (fun _ => unitAnnulus) (fun _ => Frame.flat)
    uniformlyBoundedFrames_flat).2.2 0 I Γf sf hΓ hs
  rw [principalIciOne, eventually_principal] at hC
  refine ⟨C, fun y hy => ?_⟩
  have hR : 0 < ‖y‖ := lt_of_lt_of_le one_pos hy
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  have hx : ‖y‖⁻¹ • y ∈ unitAnnulus := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]; norm_num
    · rw [mem_closedBall_zero_iff, hn]; norm_num
  have key := AffineRescaling.iteratedCovariantDerivAlong_rescaledFrame (e := Frame.flat) (x₀ := 0) (ρ := ‖y‖)
    (Γ := adjointConnection (negInvPullbackPotential A₁)) (Γ' := Γf ‖y‖) (AffineRescaling.adjointConnection_rescale (fun _ => rfl)) 4 I
    (s := fun x => fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j) (s' := sf ‖y‖) (fun _ => rfl) (‖y‖⁻¹ • y)
  rw [zero_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at key
  have hb := (hC ‖y‖ hy).2.2 0 le_rfl (‖y‖⁻¹ • y) hx
  rw [norm_iteratedFDeriv_zero] at hb
  replace hb : ‖iteratedCovariantDerivAlong Frame.flat (Γf ‖y‖) I (sf ‖y‖) (‖y‖⁻¹ • y)‖ ≤ C := hb
  have key' : iteratedCovariantDerivAlong Frame.flat (Γf ‖y‖) I (sf ‖y‖) (‖y‖⁻¹ • y) =
      ‖y‖ ^ (I.length + 4) • iteratedCovariantDerivAlong Frame.flat (adjointConnection (negInvPullbackPotential A₁)) I
        (fun x => fieldStrength Frame.flat (negInvPullbackPotential A₁) x i j) y := key
  rw [key', norm_smul, Real.norm_of_nonneg (by positivity)] at hb
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hb

end FieldStrengthDecayAtInfinity
end MonopoleEquations
