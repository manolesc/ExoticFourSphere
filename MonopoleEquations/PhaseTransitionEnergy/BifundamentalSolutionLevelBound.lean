import MonopoleEquations.PhaseTransitionEnergy.PointwiseEnergyInequality
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PointwiseEnergyInequality

set_option maxHeartbeats 1600000 in
theorem bifundamentalSolutionLevelBound_holds [Fact EnergyBudgetBound] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact WeightedMomentExcessLowerBound] [Fact MomentMapNormSqLowerBounds]
    [Fact QuarticCrossInvariantProperties] [Fact QuarticCrossInvariantGradBound] [Fact ExistsSmoothOddTruncation] [Fact TruncationCompIsOddFunction] [Fact OddFunctionDensityContinuous] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary]
    [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] : BifundamentalSolutionLevelBound := by
  obtain ⟨fBud⟩ : Fact EnergyBudgetBound := inferInstance
  obtain ⟨fConf⟩ : Fact ConformalSolutionTransfer := inferInstance
  obtain ⟨fC0⟩ : Fact MatterFieldNormSqBound := inferInstance
  obtain ⟨fE3⟩ : Fact WeightedMomentExcessLowerBound := inferInstance
  obtain ⟨fMono⟩ : Fact MomentMapNormSqLowerBounds := inferInstance
  obtain ⟨fTh⟩ : Fact QuarticCrossInvariantProperties := inferInstance
  obtain ⟨fGrad⟩ : Fact QuarticCrossInvariantGradBound := inferInstance
  obtain ⟨fTr⟩ : Fact ExistsSmoothOddTruncation := inferInstance
  obtain ⟨fOdd⟩ : Fact TruncationCompIsOddFunction := inferInstance
  obtain ⟨fMM⟩ : Fact OddFunctionDensityContinuous := inferInstance
  obtain ⟨fV⟩ : Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary := inferInstance
  obtain ⟨fMeas⟩ : Fact IntegralPropertiesHold := inferInstance
  obtain ⟨fAtl⟩ : Fact AtlasPropertiesHold := inferInstance
  intro C hC
  obtain ⟨Λ, m, θ, hΛ, hm, hθ, hE⟩ := fE3
  set S : ℝ := Real.exp (C / 2) * Real.sqrt (9 * C / 4) with hSdef
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨C', hC', hBud⟩ := fBud bifundamentalDoubletSecondRep (.inl 1) C S Λ fV hΛ
  obtain ⟨h, K, hK, hsm, hodd, hbd, hder, htr⟩ := fTr θ hθ
  obtain ⟨Cg, hCg, hgrad⟩ := fGrad
  set L : ℝ := K * Cg * S ^ 3 with hLdef
  have hL : 0 ≤ L := by positivity
  have hm' : 0 < min (1 / 2 : ℝ) m := lt_min (by norm_num) hm
  set K' : ℝ := L + (L / 2 + 1) / min (1 / 2) m with hK'def
  have hK' : 0 < K' := by positivity
  refine ⟨1 / (4 * K' * (C' + 2)), by positivity, ?_⟩
  intro lam hlam
  set τ : ℝ := lam / (4 * K' * (S ^ 4 * C + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨T₀, hT₀, hT⟩ := hE τ hτ
  refine ⟨T₀, hT₀, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B M M' Ω ζ f β ε ℓ t c hKV hPG hConf hscal hβε ht1 ht0 htr0 htr1 hSol
  by_contra hlev
  push Not at hlev
  have hA := fAtl 𝒜
  have hMA := fMeas M.frameGeometry
  have htnn : ∀ φ, 0 ≤ t φ := by
    intro φ
    match φ with
    | .inl 0 => linarith
    | .inl 1 => rw [ht1]; norm_num
    | .inr 0 => linarith
    | .inr 1 => linarith
  have hmono : ∀ w, 1 / 9 * ‖w‖ ^ 4 ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t w :=
    fMono.2.1 t (by linarith) (by rw [ht1]) (by linarith) (by linarith)
  have hc0 := fC0 M' (t := t) (η := 0) (c := c) (v := 1 / 9) (S := C) (H := 0) fV (by norm_num)
    hC.le le_rfl hmono hSol hscal (by intro a x _; simp [QuaternionicRepresentation.imQuaternionTensorAction])
  obtain ⟨u, hu, hlevu, hΦu⟩ := fConf M M' (f := f) (t := t) (c := c) fV hKV.contMDiff_conformalFactor hConf hSol
  have huS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S := by
    intro a x hx
    rw [hΦu a x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(𝒜.localize f a x / 2)) ≤ Real.exp (C / 2) := by
      apply Real.exp_le_exp.2
      have := (abs_le.1 (hKV.abs_conformalFactor_le ((𝒜.chart a).symm x))).1
      simp only [FiniteAtlas.localize, Function.comp]
      linarith
    have h2 : ‖c.matterField a x‖ ≤ Real.sqrt (9 * C / 4) := by
      have := hc0 a x hx
      rw [show (C / 4 + 0) / (1 / 9 : ℝ) = 9 * C / 4 by ring] at this
      exact Real.le_sqrt_of_sq_le this
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨hbCF, hbud⟩ := hBud M (Ω := Ω) (ζ := ζ) (f := f) (β := β) (ε := ε) (ℓ := ℓ) (t := t)
    (u := u) hKV htnn ht1 hu huS
  rw [hlevu] at hbud
  set U : 𝒜.LocalFamily ℝ := fun a x => h (quarticCrossInvariant (u.matterField a x)) with hUdef
  have hOdd : B.IsOddBoundedSmooth Ω U := fOdd hKV.normalizesImagIOn hu.1.isSmoothSection hsm hodd hbd
  have hgap := hPG U hOdd
  have hmmCF := (fMM M hKV.isOpen hKV.normalizesImagIOn hKV.contMDiff_cutoff.continuous hKV.tsupport_cutoff_subset hOdd).1
  set g : X → ℝ := fun p => 2 * ζ p ^ 2 + τ * S ^ 4 with hgdef
  have hgc : Continuous g := by
    have := hKV.contMDiff_cutoff.continuous; fun_prop
  have hgCF : 𝒜.IsContinuous (𝒜.localize g) := hA.continuous_localize hgc
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      M.cutoffPhaseTransitionDensity ζ U a x ≤ K' * (M.energyBudgetDensity t Λ ζ f u a x + 𝒜.localize g a x) := by
    intro a x hx
    have hxn : 𝒜.chartTarget a ∈ 𝓝 x := (hA.isOpen_chartTarget a).mem_nhds hx
    have hΨd : DifferentiableAt ℝ (u.matterField a) x :=
      ((hu.2 a).contDiffOn_section.differentiableOn (by simp)).differentiableAt hxn
    have hΘd : DifferentiableAt ℝ (fun y => quarticCrossInvariant (u.matterField a y)) x :=
      (fTh.1.differentiable (by simp) _).comp x hΨd
    have hhd : DifferentiableAt ℝ h (quarticCrossInvariant (u.matterField a x)) := hsm.differentiable (by simp) _
    have hcovU : covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x = deriv h (quarticCrossInvariant (u.matterField a x)) •
        covariantDeriv (M.frame a) (0 : Connection ℝ) (fun y => quarticCrossInvariant (u.matterField a y)) x := covariantDeriv_comp_of_differentiableAt _ hΘd hhd
    have hgr := hgrad (M.frame a) (u.potential a) ((M.frame a).scaledComplexGradient (1 / 4) (𝒜.localize f a)) (u.matterField a) x hΨd
    obtain ⟨hG0, hG1⟩ := hT t ht1 ht0 htr0 htr1 (u.matterField a x)
    have hn := huS a x hx
    have hn0 := norm_nonneg (u.matterField a x)
    have hb0 := norm_nonneg (M.twistedCovariantDeriv (1 / 4) f u a x)
    have hz := hKV.cutoff_mem_Icc ((𝒜.chart a).symm x)
    have hUx : U a x = h (quarticCrossInvariant (u.matterField a x)) := rfl
    have hpt1 := mul_add_le_mul_pointwise_energy (𝒜.localize ζ a x ^ 2) ‖u.matterField a x‖ ‖M.twistedCovariantDeriv (1 / 4) f u a x‖
      (bifundamentalDoubletSecondRep.weightedMomentMapNormSq t (u.matterField a x) + Λ * bifundamentalDoubletSecondRep.weightedPerpMomentMapNormSq t (u.matterField a x) - ‖u.matterField a x‖ ^ 4 / 2) τ m θ
      (quarticCrossInvariant (u.matterField a x)) ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x‖ (1 - U a x ^ 2) L (sq_nonneg _) hn0 hb0
      hL hm hG0 hG1 (by have := sq_nonneg (U a x); linarith) (by
        rcases le_or_gt θ |quarticCrossInvariant (u.matterField a x)| with hθx | hθx
        · obtain ⟨e1, e2⟩ := htr _ hθx
          left
          rw [hcovU, e2, zero_smul, norm_zero, hUx, e1]
          simp
        · right
          refine ⟨hθx, ?_⟩
          rw [hcovU, norm_smul, Real.norm_eq_abs]
          have e3 : ‖u.matterField a x‖ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hn0 hn 3
          calc |deriv h (quarticCrossInvariant (u.matterField a x))| *
                ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (fun y => quarticCrossInvariant (u.matterField a y)) x‖
              ≤ K * (Cg * ‖u.matterField a x‖ ^ 3 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖) :=
                mul_le_mul (hder _) hgr (norm_nonneg _) hK
            _ ≤ K * (Cg * S ^ 3 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖) := by gcongr
            _ = L * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ := by rw [hLdef]; ring)
    refine hpt1.trans (mul_le_mul_of_nonneg_left ?_ hK'.le)
    have e4 : ‖u.matterField a x‖ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ hn0 hn 4
    have e5 : 𝒜.localize ζ a x ^ 2 ≤ 1 := by
      show ζ ((𝒜.chart a).symm x) ^ 2 ≤ 1
      nlinarith
    have e6 : 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 4 ≤ S ^ 4 :=
      (mul_le_mul e5 e4 (by positivity) zero_le_one).trans_eq (one_mul _)
    have e6' := mul_le_mul_of_nonneg_left e6 hτ.le
    have e7 : 𝒜.localize g a x = 2 * 𝒜.localize ζ a x ^ 2 + τ * S ^ 4 := rfl
    have e8 : M.energyBudgetDensity t Λ ζ f u a x = 𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 -
        2 * ‖u.matterField a x‖ ^ 2 + bifundamentalDoubletSecondRep.weightedMomentMapNormSq t (u.matterField a x) + Λ * bifundamentalDoubletSecondRep.weightedPerpMomentMapNormSq t (u.matterField a x)) := rfl
    rw [e7, e8]
    generalize 𝒜.localize ζ a x ^ 2 = z at *
    generalize ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ = b at *
    generalize ‖u.matterField a x‖ = n at *
    generalize bifundamentalDoubletSecondRep.weightedMomentMapNormSq t (u.matterField a x) = q at *
    generalize bifundamentalDoubletSecondRep.weightedPerpMomentMapNormSq t (u.matterField a x) = y at *
    linear_combination e6'
  have := hMA.isFiniteMeasure_volume
  have hI1 : M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U) ≤
      M.frameGeometry.integral (fun a x => K' * (M.energyBudgetDensity t Λ ζ f u a x + 𝒜.localize g a x)) :=
    hMA.integral_mono hmmCF (isContinuous_const_mul_add K' hbCF hgCF) hpt
  have hI2 : M.frameGeometry.integral (fun a x => K' * (M.energyBudgetDensity t Λ ζ f u a x + 𝒜.localize g a x)) =
      K' * (M.frameGeometry.integral (M.energyBudgetDensity t Λ ζ f u) + M.frameGeometry.integral (𝒜.localize g)) := by
    have e1 := hMA.integral_const_mul K' (fun a x => M.energyBudgetDensity t Λ ζ f u a x + 𝒜.localize g a x)
    rw [e1, hMA.integral_add hbCF hgCF]
  have hζ2 : Integrable (fun p => ζ p ^ 2) M.frameGeometry.frameVolumeMeasure := by
    have h1 := hMA.integrable_globalize (hA.continuous_localize (f := fun p => ζ p ^ 2) (by have := hKV.contMDiff_cutoff.continuous; fun_prop))
    rwa [hA.globalize_localize] at h1
  have hI3 : M.frameGeometry.integral (𝒜.localize g) =
      2 * ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure + τ * S ^ 4 * (M.frameGeometry.frameVolumeMeasure univ).toReal := by
    unfold OrthonormalFrameMetric.integral
    rw [hA.globalize_localize g, hgdef, integral_add (hζ2.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, measureReal_def, smul_eq_mul]
    ring
  have hβ0 : 0 ≤ β := le_trans ENNReal.toReal_nonneg hKV.volume_cutoff_ne_one_le
  have hε0 := hKV.tolerance_mem_Icc.1
  have hvol0 : 0 ≤ (M.frameGeometry.frameVolumeMeasure univ).toReal := ENNReal.toReal_nonneg
  have hτS : τ * S ^ 4 * (M.frameGeometry.frameVolumeMeasure univ).toReal ≤ τ * S ^ 4 * C :=
    mul_le_mul_of_nonneg_left hKV.volume_univ_le (by positivity)
  have hX : M.frameGeometry.integral (M.energyBudgetDensity t Λ ζ f u) + M.frameGeometry.integral (𝒜.localize g) ≤
      (C' + 2) * (β + ε) + τ * S ^ 4 * C := by
    rw [hI3]
    have := hKV.integral_cutoff_sq_le
    have hpi : 0 ≤ Real.pi ^ 2 := by positivity
    have hl := mul_le_mul_of_nonneg_left hlev hpi
    have hC'e : C' * (β + ε) + 2 * β ≤ (C' + 2) * (β + ε) := by linarith
    linarith
  have h1 : K' * ((C' + 2) * (β + ε)) ≤ lam / 4 := by
    calc K' * ((C' + 2) * (β + ε)) ≤ K' * ((C' + 2) * (1 / (4 * K' * (C' + 2)) * lam)) := by
          gcongr
      _ = lam / 4 := by field_simp
  have h2 : K' * (τ * S ^ 4 * C) ≤ lam / 4 := by
    rw [show K' * (τ * S ^ 4 * C) = lam / 4 * (S ^ 4 * C / (S ^ 4 * C + 1)) by
      rw [hτdef]; field_simp]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]; linarith
  have h3 : K' * (M.frameGeometry.integral (M.energyBudgetDensity t Λ ζ f u) + M.frameGeometry.integral (𝒜.localize g)) ≤
      K' * ((C' + 2) * (β + ε) + τ * S ^ 4 * C) := mul_le_mul_of_nonneg_left hX hK'.le
  have : lam ≤ lam / 2 := by linarith
  linarith

instance instFactExceptionalSetEmpty
    [Fact EnergyBudgetBound] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact WeightedMomentExcessLowerBound] [Fact MomentMapNormSqLowerBounds]
    [Fact QuarticCrossInvariantProperties] [Fact QuarticCrossInvariantGradBound] [Fact ExistsSmoothOddTruncation] [Fact TruncationCompIsOddFunction] [Fact OddFunctionDensityContinuous] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary]
    [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] : Fact BifundamentalSolutionLevelBound := ⟨bifundamentalSolutionLevelBound_holds⟩

end MonopoleEquations
