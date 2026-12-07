import MonopoleEquations.APrioriEstimates.PointwiseEnergyInequalitiesExistence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

theorem exists_pos_mul_sq_le (a ε : ℝ) (hε : 0 < ε) : ∃ η > 0, η ≤ 1 ∧ ∀ δ, 0 ≤ δ → δ ≤ η → a * δ ^ 2 ≤ ε := by
  refine ⟨min 1 (ε / (|a| + 1)), by positivity, min_le_left _ _, fun δ h0 h => ?_⟩
  have h1 := h.trans (min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity)).1 (h.trans (min_le_right _ _))
  have h3 : a * δ ^ 2 ≤ |a| * δ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
  have h4 : |a| * δ ^ 2 ≤ |a| * δ := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a)
  linarith

end CutoffDivergenceEnergyBound
open CutoffDivergenceEnergyBound

theorem antiSelfDualEnergySmallNearSeed [Fact NormSqDivCovariantDerivLowerBound] [Fact DivCovariantDerivCurvatureEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact UnitaryGaugeNormComparison] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact SelfDualCurrentIdentities] [Fact ScalarIdentities] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition]
    [Fact FieldStrengthIdentities] [Fact UniformContDiffBoundComp] [Fact LocalDivergenceTheorem] : AntiSelfDualEnergySmallNearSeed := by
  intro ε hε
  obtain ⟨k, hk, δ₁, δ₁0, δ₁1, hpt⟩ := exists_pointwiseEnergyInequalities
  obtain ⟨L, V, L0, hV, hcut⟩ := exists_isCutoffFunction_ball
  obtain ⟨η₁, η₁0, -, h₁⟩ := exists_pos_mul_sq_le (2432 * k ^ 2 * (32 * k ^ 4)) 1 one_pos
  obtain ⟨η₂, η₂0, -, h₂⟩ := exists_pos_mul_sq_le (2320 * k ^ 6 * L ^ 4 * V) (ε / 2) (by positivity)
  obtain ⟨δ, δ0, e0, e1, e2⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ η₁ ∧ δ ≤ η₂ :=
    ⟨min δ₁ (min η₁ η₂), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, δ0, fun K ρ₀ hρ => ?_⟩
  obtain ⟨c, hc, hpt⟩ := hpt K
  obtain ⟨r₀, r₀0, hcut⟩ := hcut K ρ₀ hρ
  obtain ⟨η₃, η₃0, η₃1, h₃⟩ := exists_pos_mul_sq_le (1420 * (k ^ 5 * c ^ 3) * V * (1 + L ^ 2)) (ε / 2) (by positivity)
  obtain ⟨r, r0, e3, e4⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ η₃ :=
    ⟨min r₀ η₃, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r', r'0, hr', hcut⟩ := hcut r r0 e3
  refine ⟨r', r'0, hr', fun e f lam a φ x hs hF hf hb => ?_⟩
  have he := hs.isUnitaryGauge.frame_isSmoothOn
  obtain ⟨S, χ, hC⟩ := hcut e x he hF
  obtain ⟨τ, t, h, Ju, Ja, Jc, sτ, su, sa, sc, hτ, H⟩ := hpt e _ f lam a φ δ hs hF hf δ0.le e0 hb
  have hD := leDivergence_cutoff_pow_four_mul_curvature_sq_sub he hC (by positivity) hk hc δ0.le (e0.trans δ₁1)
    (by linarith [h₁ δ δ0.le e1]) sτ su sa sc hτ H
  have sA := ((Fact.out : SeedAndUnitaryGaugeReduction) e _ f he hs.isUnitaryGauge.contDiffOn_f).2.2.2.1.add hs.isUnitaryGauge.contDiffOn_potential
  have sF := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he sA).2.1
  have cM : ContinuousOn (fun y => ‖antiSelfDualFieldStrength e (fun z => seedPotential e f z + a z) y‖ ^ 2) (ball x ρ₀) :=
    ((antiSelfDualComponents RankTwoGaugeAlgebra).continuous.comp_continuousOn sF.continuousOn).norm.pow 2
  refine (setIntegral_mul_volumeDensity_le_of_leDivergence he hC.isCompact_support hC.support_subset cM (w := fun y => χ y ^ 4) (hC.contDiff.continuous.pow 4).continuousOn
    measurableSet_ball hC.plateau_subset_support (fun y hy => by rw [hC.eq_one_of_mem_plateau y hy, one_pow]) (fun y => by positivity)
    (by positivity) hD hC.integral_volumeDensity_le).trans ?_
  have q1 := h₂ δ δ0.le e2
  have q2 := h₃ r r0.le e4
  have q3 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one r0.le (e4.trans η₃1) (by norm_num)
  have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 1420 * (k ^ 5 * c ^ 3) * V)
  have q5 : (2320 * k ^ 6 * δ ^ 2 * (L / r) ^ 4 + 1420 * (k ^ 5 * c ^ 3) * (1 + (L / r) ^ 2)) * (V * r ^ 4) =
      2320 * k ^ 6 * L ^ 4 * V * δ ^ 2 + 1420 * (k ^ 5 * c ^ 3) * V * (r ^ 4 + L ^ 2 * r ^ 2) := by
    field_simp
  rw [q5]
  linarith

instance instFactEnergySecondVariationFormula
    [Fact NormSqDivCovariantDerivLowerBound] [Fact DivCovariantDerivCurvatureEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact UnitaryGaugeNormComparison] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact SelfDualCurrentIdentities] [Fact ScalarIdentities] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition]
    [Fact FieldStrengthIdentities] [Fact UniformContDiffBoundComp] [Fact LocalDivergenceTheorem] : Fact AntiSelfDualEnergySmallNearSeed := ⟨antiSelfDualEnergySmallNearSeed⟩

end MonopoleEquations
