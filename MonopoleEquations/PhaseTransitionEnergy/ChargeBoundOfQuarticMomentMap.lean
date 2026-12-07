import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace BifundamentalRestriction

theorem weightedMomentMapNormSq_smul {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (c : ℝ) (v : V) :
    P.weightedMomentMapNormSq t (c • v) = c ^ 4 * P.weightedMomentMapNormSq t v := by
  unfold QuaternionicRepresentation.weightedMomentMapNormSq QuaternionicRepresentation.momentMap
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  ring

theorem neg_sq_le_sq_mul_density_of_quartic_le {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (z g : ℝ) (e : ℝ) (w : V) (he : 0 < e)
    (h4 : ‖w‖ ^ 4 ≤ P.weightedMomentMapNormSq t w) :
    -(z ^ 2) ≤ z ^ 2 * (g ^ 2 / 2 - 2 * ‖e • w‖ ^ 2 + P.weightedMomentMapNormSq t (e • w) + 0 * P.weightedPerpMomentMapNormSq t (e • w)) := by
  rw [weightedMomentMapNormSq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  have hb : -1 ≤ g ^ 2 / 2 - 2 * (e * ‖w‖) ^ 2 + e ^ 4 * P.weightedMomentMapNormSq t w + 0 * P.weightedPerpMomentMapNormSq t (e • w) := by
    have : e ^ 4 * ‖w‖ ^ 4 ≤ e ^ 4 * P.weightedMomentMapNormSq t w := mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith [sq_nonneg ((e * ‖w‖) ^ 2 - 1), sq_nonneg g]
  nlinarith [sq_nonneg z]

end BifundamentalRestriction

open BifundamentalRestriction in
theorem chargeLtOfQuarticMomentMapBound_holds [Fact EnergyBudgetBound] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] :
    ChargeLtOfQuarticMomentMapBound := by
  intro r s V _ _ _ P φ₀ C v hP hC hv
  have hBud  := @Fact.out EnergyBudgetBound _
  obtain ⟨C', hC'0, hB⟩ := @hBud r s V _ _ _ P φ₀ C (Real.exp (C / 2) * Real.sqrt ((C / 4 + 0) / v)) 0 hP le_rfl
  refine ⟨8 * Real.pi ^ 2 / (C * (C' + 1)) / 2, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B M M' Ω ζ f β ε ℓ t c hK hconf hscal hη hℓ ht0 htφ hv4 hsol hΦ4
  by_contra hlt
  have hlt := not_lt.mp hlt
  have hC0  := @Fact.out MatterFieldNormSqBound _
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ^ 2 ≤ (C / 4 + 0) / v :=
    @hC0 X _ _ _ _ _ r s V _ _ _ P 𝒜 B M' t 0 c v C 0 hP hv hC.le le_rfl hv4 hsol hscal (fun a x _ => by simp [QuaternionicRepresentation.imQuaternionTensorAction])
  have hCS  := @Fact.out ConformalSolutionTransfer _
  obtain ⟨u, hu, hlev, hΦ⟩ := @hCS X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M M' f t c hP hK.contMDiff_conformalFactor hconf hsol
  have hS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ Real.exp (C / 2) * Real.sqrt ((C / 4 + 0) / v) := by
    intro a x hx
    rw [hΦ a x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hs := Real.abs_le_sqrt (h0 a x hx)
    rw [abs_of_nonneg (norm_nonneg _)] at hs
    refine mul_le_mul (Real.exp_le_exp.2 ?_) hs (norm_nonneg _) (Real.exp_pos _).le
    have hf := abs_le.1 (hK.abs_conformalFactor_le ((𝒜.chart a).symm x))
    simp only [FiniteAtlas.localize, Function.comp_apply]
    linarith
  obtain ⟨hcf, hbud⟩ := hB M hK ht0 htφ hu hS
  have hAt  := @Fact.out AtlasPropertiesHold _
  have hMe  := @Fact.out IntegralPropertiesHold _
  have hgc : 𝒜.IsContinuous (𝒜.localize fun p => -(ζ p ^ 2)) :=
    (@hAt X _ _ _ _ _ 𝒜).continuous_localize ((hK.contMDiff_cutoff.continuous.pow 2).neg)
  have hmono : M.frameGeometry.integral (𝒜.localize fun p => -(ζ p ^ 2)) ≤ M.frameGeometry.integral (M.energyBudgetDensity t 0 ζ f u) := by
    refine (@hMe X _ _ _ _ _ _ _ 𝒜 M.frameGeometry).integral_mono hgc hcf fun a x hx => ?_
    have h := neg_sq_le_sq_mul_density_of_quartic_le P t (𝒜.localize ζ a x) ‖M.twistedCovariantDeriv (1 / 4) f u a x‖
      (Real.exp (-(𝒜.localize f a x / 2))) (c.matterField a x) (Real.exp_pos _)
      (hΦ4 a x hx)
    rw [← hΦ a x hx] at h
    exact h
  have hgint : M.frameGeometry.integral (𝒜.localize fun p => -(ζ p ^ 2)) = -∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure := by
    unfold OrthonormalFrameMetric.integral
    rw [(@hAt X _ _ _ _ _ 𝒜).globalize_localize]
    exact integral_neg _
  have hβ : 0 ≤ β := le_trans ENNReal.toReal_nonneg hK.volume_cutoff_ne_one_le
  have hε : 0 ≤ ε := hK.tolerance_mem_Icc.1
  have hL : Real.pi ^ 2 * ℓ ≤ Real.pi ^ 2 * M.topologicalCharge φ₀ u.potential :=
    mul_le_mul_of_nonneg_left (hlev φ₀ ▸ hlt) (sq_nonneg _)
  have hlev' := hK.integral_cutoff_sq_le
  have h1 : 8 * Real.pi ^ 2 * ℓ ≤ (C' + 1) * (β + ε) := by nlinarith
  have h2 : (C' + 1) * (β + ε) ≤ (C' + 1) * (8 * Real.pi ^ 2 / (C * (C' + 1)) / 2) :=
    mul_le_mul_of_nonneg_left hη (by linarith)
  have hq : (C' + 1) * (8 * Real.pi ^ 2 / (C * (C' + 1)) / 2) = 4 * Real.pi ^ 2 / C := by
    field_simp
    ring
  have h3 : Real.pi ^ 2 * (1 / C) ≤ Real.pi ^ 2 * ℓ := mul_le_mul_of_nonneg_left hℓ (sq_nonneg _)
  have h4 : Real.pi ^ 2 * (1 / C) = Real.pi ^ 2 / C := by ring
  have h5 : 0 < Real.pi ^ 2 / C := by positivity
  have h6 : 4 * Real.pi ^ 2 / C = 4 * (Real.pi ^ 2 / C) := by ring
  linarith

instance instFactChargeLtOfQuarticMomentMapBound
    [Fact EnergyBudgetBound] [Fact ConformalSolutionTransfer] [Fact MatterFieldNormSqBound] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] : Fact ChargeLtOfQuarticMomentMapBound :=
  ⟨chargeLtOfQuarticMomentMapBound_holds⟩

end MonopoleEquations
