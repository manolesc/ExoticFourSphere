import MonopoleEquations.PhaseTransitionEnergy.WeightedMomentMapIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open FactorNormQuarticBound WeightedMomentMapBounds

theorem firstRepSolutionChargeBound [Fact CutoffWeightedEnergyEstimate] [Fact CutoffIntegrationByPartsIdentities] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact IntegratedEnergyIdentities]
    [Fact MomentMapNormSqLowerBounds] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : FirstRepSolutionChargeBound := by
  intro C hC
  obtain ⟨Kk, hKk, hKey⟩ := (‹Fact CutoffWeightedEnergyEstimate›).out
  set S := Real.exp (C / 2) * Real.sqrt ((C / 4 + 0) / (1 / 3)) with hSdef
  have hS0 : 0 ≤ S := by positivity
  set E2 := Real.exp (C - -C) with hE2
  set D := momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S + 3 + 2 * Kk * E2 * S ^ 2 * (C ^ 2 + C) + 2 * S ^ 2 * C with hDdef
  have hkM : 0 ≤ momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S := momentMapSqBoundConstant_nonneg _ (by norm_num) _
  have hD : 0 ≤ D := by positivity
  refine ⟨1 / (D + 1), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B M M' Ω ζ f β ε ℓ c hK hconf hscal hη hsol
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (‹Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary›).out
  have hv4 : ∀ w, 1 / 3 * ‖w‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings w := by
    obtain ⟨h1, h2, h3, h4⟩ := firstRepCouplings_values
    exact (‹Fact MomentMapNormSqLowerBounds›).out.2.2 firstRepCouplings (by rw [h1]) (by rw [h2]) (by rw [h3]) (by rw [h4]; norm_num)
  have hC0 := @Fact.out MatterFieldNormSqBound _
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ^ 2 ≤ (C / 4 + 0) / (1 / 3) :=
    @hC0 X _ _ _ _ _ 2 2 RepresentationSpace _ _ _ bifundamentalDoubletFirstRep 𝒜 B M' firstRepCouplings 0 c (1 / 3) C 0 hP (by norm_num) hC.le le_rfl hv4
      hsol hscal (fun a x _ => by simp [QuaternionicRepresentation.imQuaternionTensorAction])
  have hCS := @Fact.out ConformalSolutionTransfer _
  obtain ⟨u, hu, hlev, hΦ⟩ := @hCS X _ _ _ _ _ _ _ 2 2 RepresentationSpace _ _ _ bifundamentalDoubletFirstRep 𝒜 B M M' f firstRepCouplings c hP hK.contMDiff_conformalFactor hconf hsol
  have hS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S := by
    intro a x hx
    rw [hΦ a x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hs := Real.abs_le_sqrt (h0 a x hx)
    rw [abs_of_nonneg (norm_nonneg _)] at hs
    refine mul_le_mul (Real.exp_le_exp.2 ?_) hs (norm_nonneg _) (Real.exp_pos _).le
    have hf := abs_le.1 (hK.abs_conformalFactor_le ((𝒜.chart a).symm x))
    simp only [FiniteAtlas.localize, Function.comp_apply]
    linarith
  have hε := hK.tolerance_mem_Icc
  have hβ : 0 ≤ β := le_trans ENNReal.toReal_nonneg hK.volume_cutoff_ne_one_le
  have hA := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hM := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have hMA := (‹Fact HasSmoothOperations›).out M firstRepCouplings hP
  have hfΩ : ∀ p ∈ Ω, -C ≤ f p ∧ f p ≤ C := fun p _ => abs_le.1 (hK.abs_conformalFactor_le p)
  have hsolΩ : ∀ a, bifundamentalDoubletFirstRep.IsConformallyRescaledSolutionOn firstRepCouplings (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a) := by
    intro a
    have h := hu.2 a
    have sub : 𝒜.chartTargetOver Ω a ⊆ 𝒜.chartTarget a := fun x hx => hx.1
    exact ⟨h.contDiffOn_potential.mono sub, h.contDiffOn_section.mono sub, fun x hx => h.fieldStrength_eq x (sub hx), fun x hx => h.chiralOperator_eq x (sub hx)⟩
  obtain ⟨-, hkey, -⟩ := hKey M hP (fun φ => (firstRepCouplings_pos φ).le) hK.isOpen hK.normalizesImagIOn hK.contMDiff_cutoff hK.tsupport_cutoff_subset hK.contMDiff_conformalFactor hfΩ
    hu.1 hsolΩ
  have hηs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hK.contMDiff_cutoff.pow 2
  have hηt : tsupport (fun p => ζ p ^ 2) ⊆ Ω := by
    refine le_trans (closure_mono ?_) hK.tsupport_cutoff_subset
    intro p hp h
    exact hp (by simp [h])
  have hWI := (‹Fact CutoffIntegrationByPartsIdentities›).out M (1 / 4) hP hK.isOpen hK.normalizesImagIOn hηs hηt hK.contMDiff_conformalFactor hu.1
  have c1 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) := hWI.1.1
  have c5 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * M.twistCurvatureComponentZero (1 / 4) f a x) := hWI.1.2.2.2.2.1
  have hBd : B.HasOrthogonalAssociatedCocycles B.positiveActionCocycle := (‹Fact HasAssociatedBundleCocycles›).out B.positiveActionCocycle hP
  obtain ⟨-, cN2, -⟩ := ((‹Fact HasSmoothSectionCalculus›).out M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmooth_norm_sq hBd.positiveActionCocycle_isOrthogonalCocycle hu.1.isSmoothSection
  have cMu : 𝒜.IsContinuous fun a x => bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) := hMA.smooth_weightedMomentMapNormSq hu.1.isSmoothSection
  have cζ2 : 𝒜.IsContinuous fun a x => 𝒜.localize ζ a x ^ 2 := isContinuous_pow (hA.continuous_localize hK.contMDiff_cutoff.continuous) 2
  have cKEY : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
      M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 + bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x))) := by
    have e : (fun a x => 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
        M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 + bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x))) =
        fun a x => (1 / 2 : ℝ) * (𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) -
          (𝒜.localize ζ a x ^ 2 * M.twistCurvatureComponentZero (1 / 4) f a x) * ‖u.matterField a x‖ ^ 2 +
          𝒜.localize ζ a x ^ 2 * bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x) := by
      funext a x; ring
    rw [e]
    exact isContinuous_add (isContinuous_sub (isContinuous_mul (isContinuous_const _) c1) (isContinuous_mul c5 cN2)) (isContinuous_mul cζ2 cMu)
  set k := 3 + 2 * ε * S ^ 2 with hk
  have hI1 := hM.integral_mono (isContinuous_mul cζ2 cMu) (isContinuous_add (isContinuous_mul (isContinuous_const 2) cKEY)
    (isContinuous_mul (isContinuous_const k) cζ2)) fun a x hx => by
      refine sq_mul_le_of_quartic_le _ _ _ _ _ _ _ (norm_nonneg _) (hS a x hx) (by linarith [hv4 (u.matterField a x)]) hε.1 ?_
      intro hz
      have hp : (𝒜.chart a).symm x ∈ tsupport ζ := subset_tsupport _ hz
      exact (hK.connectionForm_and_twistCurvature_le a x ⟨hx, hp⟩).2
  rw [hM.integral_add (isContinuous_mul (isContinuous_const 2) cKEY) (isContinuous_mul (isContinuous_const k) cζ2), hM.integral_const_mul,
    hM.integral_const_mul] at hI1
  have eZ : M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2) = ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure := by
    show ∫ p, 𝒜.globalize (𝒜.localize fun p => ζ p ^ 2) p ∂M.frameGeometry.frameVolumeMeasure = _
    rw [hA.globalize_localize]
  rw [eZ] at hI1
  have hZ0 : 0 ≤ ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure := integral_nonneg fun p => sq_nonneg _
  have hZC : ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure ≤ C := by
    have := hM.isFiniteMeasure_volume
    have hint : Integrable (fun p => ζ p ^ 2) M.frameGeometry.frameVolumeMeasure := by
      have := hM.integrable_globalize (hA.continuous_localize (hK.contMDiff_cutoff.continuous.pow 2))
      rwa [hA.globalize_localize] at this
    calc ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure ≤ ∫ _p, (1 : ℝ) ∂M.frameGeometry.frameVolumeMeasure := by
          refine integral_mono hint (integrable_const _) fun p => ?_
          have hz := hK.cutoff_mem_Icc p
          show ζ p ^ 2 ≤ 1
          nlinarith
      _ = (M.frameGeometry.frameVolumeMeasure univ).toReal := by rw [integral_const, measureReal_def, smul_eq_mul, mul_one]
      _ ≤ C := hK.volume_univ_le
  have hR := integral_covariantDeriv_cutoff_mul_norm_sq_le M hK hS
  have hLs := sum_topologicalCharge_div_le M hP hK.contMDiff_cutoff.continuous hK.cutoff_mem_Icc hK.volume_cutoff_ne_one_le hu hS
  set Q := M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x)) with hQ
  set Ek := M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
      M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 + bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings (u.matterField a x))) with hEk
  set R := M.frameGeometry.integral (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 +
      𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) with hRdef
  set Z := ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure with hZ
  have hsum : ∑ φ, 8 * Real.pi ^ 2 * M.topologicalCharge φ u.potential / firstRepCouplings φ = 8 * Real.pi ^ 2 *
      (M'.topologicalCharge (.inl 0) c.potential + 2 * M'.topologicalCharge (.inl 1) c.potential + M'.topologicalCharge (.inr 0) c.potential +
        M'.topologicalCharge (.inr 1) c.potential / 3) := by
    obtain ⟨h1, h2, h3, h4⟩ := firstRepCouplings_values
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, h1, h2, h3, h4, hlev, hlev, hlev, hlev]
    ring
  rw [hsum] at hLs
  set Lg := M'.topologicalCharge (.inl 0) c.potential + 2 * M'.topologicalCharge (.inl 1) c.potential + M'.topologicalCharge (.inr 0) c.potential +
    M'.topologicalCharge (.inr 1) c.potential / 3 with hLg
  have hE2 : 0 ≤ Kk * E2 := mul_nonneg hKk.le (Real.exp_pos _).le
  have hE' : Kk * E2 * R ≤ Kk * E2 * (C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C) :=
    mul_le_mul_of_nonneg_left hR hE2
  have hkZ : k * Z ≤ 3 * (8 * Real.pi ^ 2 * ℓ + β) + 2 * ε * S ^ 2 * C := by
    have h1 : 2 * ε * S ^ 2 * Z ≤ 2 * ε * S ^ 2 * C :=
      mul_le_mul_of_nonneg_left hZC (by have := hε.1; positivity)
    have h2 := hK.integral_cutoff_sq_le
    rw [hk]; nlinarith
  have hmain : 8 * Real.pi ^ 2 * Lg ≤ 24 * Real.pi ^ 2 * ℓ +
      (2 * (Kk * E2 * (C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C)) + 3 * β + 2 * ε * S ^ 2 * C +
        momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S * β) := by
    linarith
  have hDε : 2 * (Kk * E2 * (C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C)) + 3 * β + 2 * ε * S ^ 2 * C +
      momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S * β ≤ D * (β + ε) := by
    have e : D * (β + ε) - (2 * (Kk * E2 * (C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C)) + 3 * β +
        2 * ε * S ^ 2 * C + momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S * β) = (2 * (Kk * E2) * S ^ 2 * C + 2 * S ^ 2 * C) * β +
        (momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S + 3 + 2 * (Kk * E2) * S ^ 2 * C ^ 2) * ε := by
      rw [hDdef]; ring
    have : 0 ≤ (2 * (Kk * E2) * S ^ 2 * C + 2 * S ^ 2 * C) * β +
        (momentMapSqBoundConstant bifundamentalDoubletFirstRep 3 S + 3 + 2 * (Kk * E2) * S ^ 2 * C ^ 2) * ε := by
      have := hε.1; positivity
    linarith
  have hD1 : D * (β + ε) < 1 := by
    calc D * (β + ε) ≤ D * (1 / (D + 1)) := mul_le_mul_of_nonneg_left hη hD
      _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h9 : (3 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hpi2 : 1 < 8 * Real.pi ^ 2 / 3 := by linarith
  have hfin : 8 * Real.pi ^ 2 * Lg < 8 * Real.pi ^ 2 * (3 * ℓ + 1 / 3) := by linarith
  exact lt_of_mul_lt_mul_left hfin (by positivity)

instance instFactDeepStratumEstimate
    [Fact CutoffWeightedEnergyEstimate] [Fact CutoffIntegrationByPartsIdentities] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact IntegratedEnergyIdentities]
    [Fact MomentMapNormSqLowerBounds] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : Fact FirstRepSolutionChargeBound := ⟨firstRepSolutionChargeBound⟩

end MonopoleEquations
