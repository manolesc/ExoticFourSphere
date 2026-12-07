import MonopoleEquations.RoundFourSphere.CovariantDerivativeDecay
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus

theorem integrable_norm_sq_of_le_inv_pow {W : Type} [NormedAddCommGroup W] {u : RealFourSpace → W} (hu : Continuous u) {C : ℝ}
    (h : ∀ y, ‖u y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3) : Integrable (fun y => ‖u y‖ ^ 2) := by
  have hi : Integrable (fun x : RealFourSpace => (1 + ‖x‖ ^ 2) ^ (-(6 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have he : (fun x : RealFourSpace => (1 + ‖x‖ ^ 2) ^ (-(6 : ℝ) / 2)) = fun x => (1 + ‖x‖ ^ 2)⁻¹ ^ 3 := by
    funext x
    rw [show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  rw [he] at hi
  refine (hi.const_mul C).mono' ((continuous_norm.comp hu).pow 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h y

theorem fderiv_norm_sq_smul_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : RealFourSpace → W}
    (hu : ContDiff ℝ ∞ u) : fderiv ℝ (fun w : RealFourSpace => ‖w‖ ^ 2 • u w) 0 = 0 := by
  have h1 := ((hasFDerivAt_id (0 : RealFourSpace)).norm_sq).smul (differentiableAt_of_contDiff hu 0).hasFDerivAt
  have e : (fun w : RealFourSpace => ‖w‖ ^ 2 • u w) = (fun x : RealFourSpace => ‖id x‖ ^ 2) • u := by funext w; simp
  rw [e, h1.fderiv]
  simp

end UnitaryGaugeActionCalculus

theorem selfDualClosedFormDecomposition [Fact ExistsGaugeRemovingRadialComponent] [Fact RadialFormFactorization] [Fact SmoothDivisionByCoordinate] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties]
    [Fact DivCovariantDerivSurjectiveOnSphere] : SelfDualClosedFormDecomposition := by
  intro r s v hv a a1 hS hd
  obtain ⟨ξ, ξ1, b, hS0, hξ10, hS', hd', hb, hb1⟩ := UnitaryGaugeActionCalculus.exists_gauge_removing_radialComponent hv hS hd
  obtain ⟨ψ1, hψ⟩ := UnitaryGaugeActionCalculus.exists_isWeightedSection_three_of_contract_eq_zero hv hS' hb hb1
  obtain ⟨hf, f', hf'⟩ := UnitaryGaugeActionCalculus.contDiff_codiff_and_isAdjointSection_six hv hψ hd'
  set a' := a - covariantDeriv Frame.flat (adjointConnection v.potential) ξ with ha'
  set f : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun y => (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).fst with hfdef
  obtain ⟨η, η1, hη, hlap⟩ := (Fact.out : DivCovariantDerivSurjectiveOnSphere) r s v hv (-f) (-f') (UnitaryGaugeActionCalculus.isWeightedSection_neg hf')
  have hη0 := UnitaryGaugeActionCalculus.isAdjointSection_zero_of_two hη
  refine ⟨ξ + η, ξ1 + fun w => ‖w‖ ^ 2 • η1 w, UnitaryGaugeActionCalculus.isWeightedSection_add hS0 hη0, by simp [hξ10], ?_⟩
  have hcη := UnitaryGaugeActionCalculus.contDiff_covariantDeriv hv.contDiff_potential hη.contDiff
  have hsplit : a - covariantDeriv Frame.flat (adjointConnection v.potential) (ξ + η) = a' - covariantDeriv Frame.flat (adjointConnection v.potential) η := by
    funext y
    simp only [Pi.sub_apply, ha',
      UnitaryGaugeActionCalculus.covariantDeriv_add (UnitaryGaugeActionCalculus.differentiableAt_of_contDiff hS0.contDiff y) (UnitaryGaugeActionCalculus.differentiableAt_of_contDiff hη.contDiff y)]
    abel
  rw [hsplit]
  have ha's : ContDiff ℝ ∞ a' := hS'.contDiff
  refine ⟨ha's.sub hcη, fun y => ?_, ?_⟩
  · rw [UnitaryGaugeActionCalculus.codiffSelfDualOperator_sub (UnitaryGaugeActionCalculus.differentiableAt_of_contDiff ha's y) (UnitaryGaugeActionCalculus.differentiableAt_of_contDiff hcη y)]
    have h1 := ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize Frame.flat (adjointConnection v.potential) (covariantDeriv Frame.flat (adjointConnection v.potential) η) y).1
    have h2 := UnitaryGaugeActionCalculus.codiffSelfDualOperator_covariantDeriv_snd_eq_zero hv.contDiff_potential hv.selfDualFieldStrength_eq_zero hη.contDiff y
    have h3 : divergence Frame.flat (adjointConnection v.potential) (covariantDeriv Frame.flat (adjointConnection v.potential) η) y =
        -(codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).fst := hlap y
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · simp [h1, h3]
    · simp [h2, hd' y]
  · have hρ := UnitaryGaugeActionCalculus.negativeAction_clutchingTransition_smooth_isometric hv
    obtain ⟨Ca, hCa⟩ := (((Fact.out : WeightedSectionCalculus) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) _ _ 3 hρ.2.1 hρ.2.2).1 a' ψ1 hψ).1
    obtain ⟨Cc, hCc⟩ := UnitaryGaugeActionCalculus.exists_norm_covariantDeriv_sq_le hv hη0 (by simp) (UnitaryGaugeActionCalculus.fderiv_norm_sq_smul_zero hη.contDiff_atInfinity)
    refine UnitaryGaugeActionCalculus.integrable_norm_sq_of_le_inv_pow (ha's.sub hcη).continuous (C := 2 * Ca + 2 * Cc) fun y => ?_
    have h1 : ‖(a' - covariantDeriv Frame.flat (adjointConnection v.potential) η) y‖ ≤
        ‖a' y‖ + ‖covariantDeriv Frame.flat (adjointConnection v.potential) η y‖ := norm_sub_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [hCa y, hCc y, sq_nonneg (‖a' y‖ - ‖covariantDeriv Frame.flat (adjointConnection v.potential) η y‖)]

instance instFactWeightedKernelIdentity
    [Fact ExistsGaugeRemovingRadialComponent] [Fact RadialFormFactorization] [Fact SmoothDivisionByCoordinate] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties]
    [Fact DivCovariantDerivSurjectiveOnSphere] : Fact SelfDualClosedFormDecomposition := ⟨selfDualClosedFormDecomposition⟩

end MonopoleEquations
