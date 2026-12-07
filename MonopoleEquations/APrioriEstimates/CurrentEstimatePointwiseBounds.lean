import MonopoleEquations.APrioriEstimates.CouplingWeightedDensity
import MonopoleEquations.APrioriEstimates.CutoffCurrentIntegral
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CouplingWeightedCurrentEstimate
open CutoffEnergyDensityEstimate

theorem fieldStrength_congr (e : Frame) {A B : GaugePotential 2 2} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] B) :
    fieldStrength e A x = fieldStrength e B x := by
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => B y j) := fun j => h.mono fun y hy => by
    simp only [hy]
  simp only [fieldStrength, Frame.directionalDeriv_congr (hj _), h.eq_of_nhds]

theorem covariantDeriv_mul_sq_of_covariantDeriv_eq_zero {e : Frame} {g h : RealFourSpace → ℝ} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (h0 : covariantDeriv e (0 : Connection ℝ) g x = 0) :
    covariantDeriv e (0 : Connection ℝ) (fun y => g y * h y ^ 2) x = (2 * g x * h x) • covariantDeriv e (0 : Connection ℝ) h x := by
  refine PiLp.ext fun i => ?_
  have h1 : ∀ u : RealFourSpace → ℝ, covariantDeriv e (0 : Connection ℝ) u x i = e.directionalDeriv i u x := fun u => by simp [covariantDeriv, covariantDerivAlong]
  have h2 : e.directionalDeriv i g x = 0 := by rw [← h1, h0]; rfl
  have h3 := congrArg (fun w : CotangentTensor ℝ => w i) (covariantDeriv_sq_eq_smul (e := e) hh)
  simp only [PiLp.smul_apply, smul_eq_mul, h1] at h3 ⊢
  rw [Frame.directionalDeriv_mul hg (hh.fun_pow 2), h2, h3]; ring

theorem weightedSelfDualNormSq_nonneg (w : SelfDualTensor RankTwoGaugeAlgebra) : 0 ≤ weightedSelfDualNormSq w := by nlinarith [(norm_sq_le_weightedSelfDualNormSq_and_le w).1, sq_nonneg ‖w‖]

theorem three_sub_nine_mul_le_and_le_one_add {e : Frame} {f : RealFourSpace → ℝ} {ε : ℝ} {x : RealFourSpace} (h : e.IsApproxParallelComplexStructureAt f ε x) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    3 - 9 * ε ≤ 3 * ‖quarterTwistSelfDualCurvature e f x‖ ^ 2 - 3 * ‖e.twistAntiSelfDualCurvature (quarterComplexGradient e f) x‖ ^ 2 ∧ quarterTwistSelfDualCurvature e f x 0 ≤ 1 + ε := by
  obtain ⟨-, h2, h3⟩ := h
  have h2' : ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ ≤ ε := h2
  have h3' : ‖e.twistAntiSelfDualCurvature (quarterComplexGradient e f) x‖ ≤ ε := h3
  have h4 : |quarterTwistSelfDualCurvature e f x 0 - 1| ≤ ε := by
    have := (PiLp.norm_apply_le (quarterTwistSelfDualCurvature e f x - unitSelfDualI) 0).trans h2'
    simpa [unitSelfDualI] using this
  have h5 : |quarterTwistSelfDualCurvature e f x 0| ≤ ‖quarterTwistSelfDualCurvature e f x‖ := PiLp.norm_apply_le (quarterTwistSelfDualCurvature e f x) 0
  obtain ⟨h6, h7⟩ := abs_le.1 h4
  have h8 : 1 - ε ≤ ‖quarterTwistSelfDualCurvature e f x‖ := by linarith [le_abs_self (quarterTwistSelfDualCurvature e f x 0)]
  have h9 := pow_le_pow_left₀ (by linarith) h8 2
  have h10 := pow_le_pow_left₀ (norm_nonneg _) h3' 2
  exact ⟨by nlinarith, by linarith⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem twistedCovariantDeriv_eq_zero_of_cutoff_eq_one [Fact AtlasPropertiesHold] [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] {δ₀ n} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {O : Set X}
    (hO : IsOpen O) (hρ : ∀ p ∈ O, S.cutoff p = 1)
    (hL : ∀ a, ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne)
    (hR : ∀ a y, 𝒜.localize S.cutoff a y = 1 → S.referencePotential a y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTargetOver O a) :
    S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x = 0 ∧ couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (c.potential a) x) = couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hU := A.isOpen_chartImage O hO a
  have he : (S.metric.frame a).IsSmoothOn (𝒜.chartTargetOver O a) := (S.metric.frame_isSmoothOn a).mono hU inter_subset_left
  have hf' : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor a) (𝒜.chartTargetOver O a) := (A.isSmooth_localize hf a).mono inter_subset_left
  have hok : ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsSmooth :=
    ⟨he, (hc.isConnection.smooth a).mono inter_subset_left, (hc.isSmoothSection.1 a).mono inter_subset_left⟩
  obtain ⟨-, -, -, h4, -, -, h7, -⟩ :=
    (((‹Fact LocalUnitaryGaugeExistsUnique›).out δ₀ n hT _ (𝒜.localize S.conformalFactor a) hok hf').2.2 _ _ (hL a)).2.2 x hx
  have h0 := (((‹Fact SeedAndUnitaryGaugeReduction›).out _ _ _ he hf').2.2.2.2.1 x hx).2.1
  constructor
  · have h4' : ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun _ => firstRepBasePointAtOne) x‖ = ‖S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x‖ := h4
    rw [h0, norm_zero] at h4'
    exact norm_eq_zero.1 h4'.symm
  · have h7' : ∀ φ, topologicalChargeDensity φ (fieldStrength (S.metric.frame a) (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) x) =
        topologicalChargeDensity φ (fieldStrength (S.metric.frame a) (c.potential a) x) := h7
    rw [fieldStrength_congr _ (eventually_of_mem (hU.mem_nhds hx) fun y hy => hR a y (hρ _ hy.2))]
    unfold couplingWeightedDensitySum; simp only [h7']

theorem couplingWeightedDensitySum_referencePotential_eq [Fact AtlasPropertiesHold] [Fact SeedAndUnitaryGaugeReduction] (S : ConformalStructureData B) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor)
    (hR : ∀ a y, 𝒜.localize S.cutoff a y = 1 → S.referencePotential a y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (h1 : S.cutoff =ᶠ[𝓝 ((𝒜.chart a).symm x)] fun _ => 1) :
    couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x) = 3 * ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 -
      3 * ‖(S.metric.frame a).twistAntiSelfDualCurvature (quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a)) x‖ ^ 2 := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have h2 : 𝒜.localize S.cutoff a =ᶠ[𝓝 x] fun _ => 1 := h1.comp_tendsto ((𝒜.chart a).continuousAt_symm hx)
  have h0 := (((‹Fact SeedAndUnitaryGaugeReduction›).out _ _ _ (S.metric.frame_isSmoothOn a) (A.isSmooth_localize hf a)).2.2.2.2.1 x hx).1
  rw [fieldStrength_congr _ (h2.mono fun y hy => hR a y hy), couplingWeightedDensitySum_eq_selfDual_sub_antiSelfDual]
  rw [← weightedSelfDualNormSq_eq_three_mul_norm_sq _ _ fun b => (h0 b).1, ← weightedSelfDualNormSq_eq_three_mul_norm_sq _ _ fun b => (h0 b).2]; rfl

def sqNormBound (K₀ C' : ℝ) : ℝ := 2 * K₀ ^ 2 + 2 * (‖antiSelfDualComponents RankTwoGaugeAlgebra‖ * C') ^ 2

variable [MeasurableSpace X]
theorem localDefectDensity_add_antiSelfDualFieldStrengthSq_le [Fact AtlasPropertiesHold] [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp]
    {δ₀ n} (hT : OrbitTubularNeighborhood δ₀ n) {C K₀ C' : ℝ} (S : ConformalStructureData B) {Ω Y : Set X} {ζ : X → ℝ} {R W ε v : ℝ}
    (hA : S.QuantitativeControl Ω Y ζ C R W ε v) (hε0 : 0 ≤ ε) {c : Configuration 𝒜 2 2 RepresentationSpace} {χ : X → ℝ} {O : Set X}
    (hε1 : ε ≤ 1) (hc : S.metric.IsSmoothConfiguration c) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (h01 : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (hY : tsupport χ ⊆ Y) (hO : IsOpen O) (hOs : tsupport (fun p => 1 - χ p) ⊆ O) (hρ : ∀ p ∈ O, S.cutoff p = 1)
    (hL : ∀ a, ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne)
    (hK : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K₀ ∧ (𝒜.localize ζ a x ≠ 1 → ‖selfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ≤ K₀))
    (hR : ∀ a y, 𝒜.localize S.cutoff a y = 1 → S.referencePotential a y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y)
    (hRb : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (∃ Q : IsometricBallChart S.metric.frameGeometry Ω ((𝒜.chart a).symm x), S.ChartBounded Q C) →
      ‖fieldStrength (S.metric.frame a) (S.referencePotential a) x‖ ≤ C')
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒜.localize (fun p => χ p * ζ p ^ 2) a x * S.localDefectDensity c a x + 𝒜.localize χ a x * S.antiSelfDualFieldStrengthSq c a x ≤
      12 * (cutoffCurrentZeroDivergence S.metric (fun p => χ p * ζ p ^ 2) S.conformalFactor c a x + gradCutoffInnerCurrentZero S.metric (fun p => χ p * ζ p ^ 2) S.conformalFactor c a x) +
      16 * Real.exp (C / 2) *
        (cutoffExpWeightedHigherCurrentDivergence S.metric (fun p => χ p * ζ p ^ 2) S.conformalFactor c a x + expWeightedGradCutoffInnerHigherCurrents S.metric (fun p => χ p * ζ p ^ 2) S.conformalFactor c a x) -
      6 * (couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (c.potential a) x) - couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x)) +
      estimateConstant (Real.exp (C / 2)) C K₀ (sqNormBound K₀ C') * (𝒜.localize (fun p => χ p * ζ p ^ 2) a x * S.sqResidual c a x +
        ε * (tsupport χ).indicator 1 ((𝒜.chart a).symm x) + {p | ζ p ≠ 1}.indicator 1 ((𝒜.chart a).symm x)) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hW : SelfDualCurrentIdentities := Fact.out
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (‹Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary›).out
  set p := (𝒜.chart a).symm x with hp
  set N : ℝ := {p | ζ p ≠ 1}.indicator 1 p with hN
  set I : ℝ := (tsupport χ).indicator 1 p with hI
  have hN0 : 0 ≤ N := indicator_nonneg (fun _ _ => zero_le_one) _
  have hN1 : N ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
  have hI0 : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨hχ0, hχ1⟩ := h01 p
  obtain ⟨hζ0, hζ1⟩ := hA.cutoff_nonneg_and_le_one p
  have hG : 0 ≤ sqNormBound K₀ C' := by unfold sqNormBound; positivity
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA.norm_deriv_cutoff_le a x ⟨hx, trivial⟩)
  have hon := fun h : p ∈ O => twistedCovariantDeriv_eq_zero_of_cutoff_eq_one hT S hA.qualitative.contMDiff_conformalFactor hc hO hρ hL hR (a := a) (x := x) ⟨hx, h⟩
  have hχO : p ∉ O → χ p = 1 := fun h => by
    have := image_eq_zero_of_notMem_tsupport fun h' => h (hOs h')
    linarith
  have hcw : couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (c.potential a) x) = weightedSelfDualNormSq (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) - weightedSelfDualNormSq (antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x) :=
    couplingWeightedDensitySum_eq_selfDual_sub_antiSelfDual _
  have hz : (1 - χ p) * (weightedSelfDualNormSq (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) - weightedSelfDualNormSq (antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x) -
      couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x)) = 0 := by
    by_cases h : p ∈ O
    · rw [← hcw, (hon h).2]; ring
    · rw [hχO h]; ring
  have hg : χ p * (1 - ζ p ^ 2) * (weightedSelfDualNormSq (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) - couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x)) ≤
      sqNormBound K₀ C' * N := by
    by_cases h1 : ζ p = 1
    · rw [h1]; simpa using mul_nonneg hG hN0
    by_cases h2 : χ p = 0
    · rw [h2]; simpa using mul_nonneg hG hN0
    obtain ⟨Q, hQ, -⟩ := hA.exists_boundedChart p (hY (subset_tsupport _ h2))
    have b1 := pow_le_pow_left₀ (norm_nonneg _) ((hK a x hx).2 h1) 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) (((antiSelfDualComponents RankTwoGaugeAlgebra).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hRb a x hx ⟨Q, hQ⟩) (norm_nonneg _))) 2
    have b3 : weightedSelfDualNormSq (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) - couplingWeightedDensitySum (fieldStrength (S.metric.frame a) (S.referencePotential a) x) ≤ sqNormBound K₀ C' := by
      rw [couplingWeightedDensitySum_eq_selfDual_sub_antiSelfDual]; unfold sqNormBound
      linarith [(norm_sq_le_weightedSelfDualNormSq_and_le (selfDualFieldStrength (S.metric.frame a) (c.potential a) x)).2, (norm_sq_le_weightedSelfDualNormSq_and_le (antiSelfDualComponents RankTwoGaugeAlgebra (fieldStrength (S.metric.frame a) (S.referencePotential a) x))).2,
        weightedSelfDualNormSq_nonneg (selfDualComponents RankTwoGaugeAlgebra (fieldStrength (S.metric.frame a) (S.referencePotential a) x))]
    have b4 : N = 1 := indicator_of_mem (show p ∈ {p | ζ p ≠ 1} from h1) _
    have b5 : 0 ≤ χ p * (1 - ζ p ^ 2) := mul_nonneg hχ0 (by nlinarith)
    have b6 : χ p * (1 - ζ p ^ 2) ≤ 1 := by nlinarith [mul_nonneg hχ0 (sq_nonneg (ζ p))]
    rw [b4]
    nlinarith [mul_le_mul_of_nonneg_left b3 b5]
  have al := hW.algebraic_identities (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x) (c.matterField a x) hP
  have hr : ∀ (J : RealFourSpace) (k : ℝ), ‖J‖ ≤ k * ‖S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x‖ * ‖c.matterField a x‖ →
      |⟪covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => χ p * ζ p ^ 2) a) x, J⟫| ≤
        2 * k * χ p * ζ p * C * ‖S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x‖ * ‖c.matterField a x‖ * N := by
    intro J k hJ
    by_cases h : p ∈ O
    · rw [(hon h).1, norm_zero] at hJ ⊢
      rw [show J = 0 from norm_le_zero_iff.1 (by simpa using hJ)]; simp
    have hd : ∀ {g : X → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g → DifferentiableAt ℝ (𝒜.localize g a) x := fun hg =>
      ((A.isSmooth_localize hg a).contDiffAt ((A.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
    have e1 : covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => χ p * ζ p ^ 2) a) x =
        (2 * χ p * ζ p) • covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x :=
      covariantDeriv_mul_sq_of_covariantDeriv_eq_zero (hd hχ) (hd hA.contMDiff_cutoff) (covariantDeriv_eq_zero_of_isLocalMax (Eventually.of_forall fun y =>
        show χ _ ≤ χ p by rw [hχO h]; exact (h01 _).2))
    have e2 : ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ C * N := by
      by_cases h1 : ζ p = 1
      · rw [covariantDeriv_eq_zero_of_isLocalMax (u := 𝒜.localize ζ a) (x := x) (Eventually.of_forall fun y =>
          show ζ _ ≤ ζ p by rw [h1]; exact (hA.cutoff_nonneg_and_le_one _).2), norm_zero]
        positivity
      · rw [show N = 1 from indicator_of_mem (show p ∈ {p | ζ p ≠ 1} from h1) _, mul_one]
        exact hA.norm_deriv_cutoff_le a x ⟨hx, trivial⟩
    rw [e1, real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity)]
    have e3 := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul e2 hJ (norm_nonneg _) (by positivity))
    calc _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = _ := by ring
  have hr1 := hr _ 1 (by rw [one_mul]; exact al.2.2.1 0)
  have hr2 := hr _ 2 (norm_selfDualCurrent_add_le hW hP _ _)
  have hfm := (norm_sq_le_weightedSelfDualNormSq_and_le (antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x)).1
  have hl : 𝒜.localize (fun p => χ p * ζ p ^ 2) a x = χ p * ζ p ^ 2 := rfl
  have hl' : 𝒜.localize χ a x = χ p := rfl
  unfold cutoffCurrentZeroDivergence cutoffExpWeightedHigherCurrentDivergence gradCutoffInnerCurrentZero expWeightedGradCutoffInnerHigherCurrents
  rw [hl, hl', hcw]
  by_cases h0 : χ p * ζ p = 0
  · have z1 : χ p * ζ p ^ 2 = 0 := by rw [sq, ← mul_assoc, h0, zero_mul]
    rw [show 2 * 1 * χ p * ζ p = 0 by linarith] at hr1
    rw [show 2 * 2 * χ p * ζ p = 0 by linarith] at hr2
    simp only [zero_mul, abs_nonpos_iff] at hr1 hr2
    rw [z1, hr1, hr2]
    have := energy_inequality_of_cutoff_mul_eq_zero (K₀ := K₀) (C := C) (X := Real.exp (C / 2)) hχ0 h0 hε0 hN0 hI0 hG hfm (sq_nonneg _) hz hg
    unfold ConformalStructureData.antiSelfDualFieldStrengthSq
    linarith
  have hχs : p ∈ tsupport χ := subset_tsupport _ (left_ne_zero_of_mul h0)
  have hζs : p ∈ tsupport ζ := subset_tsupport _ (right_ne_zero_of_mul h0)
  have kv := hA.approx_logPotential_on_support a x ⟨hx, hζs, hY hχs⟩
  obtain ⟨k1, k2⟩ := three_sub_nine_mul_le_and_le_one_add kv hε0 hε1
  rw [← couplingWeightedDensitySum_referencePotential_eq S hA.qualitative.contMDiff_conformalFactor hR hx (hA.seedCutoff_eventuallyEq_one p hζs)] at k1
  have hf : |S.conformalFactor p| ≤ C := by
    obtain ⟨Q, hQ, -⟩ := hA.exists_boundedChart p (hY hχs)
    have := hQ.2.1 0 (mem_ball_self one_pos) 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero, Function.comp_apply, Q.map_zero] at this
  obtain ⟨f1, f2⟩ := abs_le.1 hf
  have hlf : 𝒜.localize S.conformalFactor a x = S.conformalFactor p := rfl
  have hTΨ : 0 ≤ ‖S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x‖ * ‖c.matterField a x‖ := by positivity
  have hκ := mul_le_mul_of_nonneg_right kv.1 hTΨ
  have D := (‹Fact DoubletFirstMomentNormSqDecomp›).out 1 3 (c.matterField a x)
  have := energy_inequality_of_bounds (x := Real.exp (-2 * (1 / 4) * S.conformalFactor p)) (X := Real.exp (C / 2))
    (W := S.metric.antiholomorphicMomentDensity (1 / 4) S.conformalFactor c a x) (D := ‖principalSymbol bifundamentalDoubletFirstRep.symbol (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x)‖ ^ 2)
    (φ1 := S.metric.twistCurvatureComponentZero (1 / 4) S.conformalFactor a x) (I := I)
    (m := ‖bifundamentalDoubletFirstRep.momentMap (c.matterField a x) 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap (c.matterField a x) 2‖ ^ 2)
    (e0 := bifundamentalDoubletFirstRep.currentDivergenceError 0 ((S.metric.frame a).connectionFormJKPart x) (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x) (c.matterField a x))
    (e12 := bifundamentalDoubletFirstRep.currentDivergenceError 1 ((S.metric.frame a).connectionFormJKPart x) (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x) (c.matterField a x) +
      bifundamentalDoubletFirstRep.currentDivergenceError 2 ((S.metric.frame a).connectionFormJKPart x) (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x) (c.matterField a x))
    hχ0 hχ1 hζ0 hζ1 (norm_nonneg (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x)) (norm_nonneg (c.matterField a x)) (hK a x hx).1 hC
    (Real.exp_pos _) (Real.exp_pos _) (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith))
    (Real.exp_le_exp.2 (by linarith)) hε0 hε1 hN0 hN1
    (by rw [show I = 1 from indicator_of_mem hχs _]; nlinarith [mul_nonneg hχ0 hζ0])
    hG (D.2 le_rfl (by norm_num)) (by positivity) (sq_nonneg _) hfm
    (norm_sq_le_weightedSelfDualNormSq_and_le (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x)).2 (sq_nonneg _) (sq_nonneg _)
    (two_mul_sum_inner_momentMap_eq (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) (c.matterField a x)) D.1
    (by
      have h1 := sum_norm_momentMap_sq_div_four_le (selfDualFieldStrength (S.metric.frame a) (c.potential a) x) (c.matterField a x)
      have h2 := antiholomorphicPartNormSq_nonneg (P := bifundamentalDoubletFirstRep) (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x)
      unfold CompatibleMetric.antiholomorphicMomentDensity QuaternionicRepresentation.curvatureResidual
      linarith)
    k2 ((al.2.2.2.2.1 0 _).trans (by linarith)) ((abs_currentDivergenceError_add_le hW hP _ _ _).trans (by linarith))
    (hr1.trans_eq (by ring)) (hr2.trans_eq (by ring)) k1 hz hg
  have e1 : S.localDefectDensity c a x = ‖S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x‖ ^ 2 + (doubletFirstDefect 1 3 (c.matterField a x) + (‖c.matterField a x‖ ^ 2 - 3) ^ 2 +
    (‖bifundamentalDoubletFirstRep.momentMap (c.matterField a x) 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap (c.matterField a x) 2‖ ^ 2)) + ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ^ 2 := rfl
  have e2 : S.sqResidual c a x = ‖principalSymbol bifundamentalDoubletFirstRep.symbol (S.metric.twistedCovariantDeriv (1 / 4) S.conformalFactor c a x)‖ ^ 2 +
    ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x‖ ^ 2 := rfl
  rw [e1, e2, hlf]
  unfold ConformalStructureData.antiSelfDualFieldStrengthSq
  linarith

end CouplingWeightedCurrentEstimate
end MonopoleEquations
