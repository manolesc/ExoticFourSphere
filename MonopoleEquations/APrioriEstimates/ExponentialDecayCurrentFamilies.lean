import MonopoleEquations.APrioriEstimates.ExponentialDecayWeightedEstimates
import MonopoleEquations.APrioriEstimates.WeightedDivergenceVectorFields
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialDecayWeight
open CutoffFieldDivergence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def sourceCurrentFamily (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) : 𝒜.LocalFamily RealFourSpace := fun a y => symbolPairingCurrent (α a y) (φ a y)
def nonlinearCurrentFamily (S : ConformalStructureData B) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) : 𝒜.LocalFamily RealFourSpace := fun a y =>
  selfDualCurrentNonlinearPart (Real.exp (-(𝒜.localize S.conformalFactor a y) / 2)) (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a)
    (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z) (fun z => firstRepBasePointAtOne + φ a z) y)
    (seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) y) (φ a y)
def gradNormSqFamily (S : ConformalStructureData B) (φ : 𝒜.LocalFamily RepresentationSpace) : 𝒜.LocalFamily RealFourSpace := fun a =>
  covariantDeriv (S.metric.frame a) (0 : Connection ℝ) fun y => ‖φ a y‖ ^ 2

theorem norm_covariantDeriv_norm_sq_le [Fact ScalarIdentities] [Fact SelfDualCurrentIdentities] [Fact SeedAndUnitaryGaugeReduction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {e : Frame} {U : Set RealFourSpace}
    {f : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (h : IsUnitaryGauge e U f a φ) {x : RealFourSpace} (hx : x ∈ U) :
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x‖ ≤ 2 * ‖φ x‖ * ‖seedCovariantDeriv e f φ x‖ := by
  obtain ⟨h1, -, -, h4, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f h.frame_isSmoothOn h.contDiffOn_f
  exact scalarIdentities.norm_covariantDeriv_normSq_le ((Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) h.frame_isSmoothOn h4 h1).1 x hx
    ((h.contDiffOn_spinor.contDiffAt (h.frame_isSmoothOn.isOpen.mem_nhds hx)).differentiableAt (by simp))

theorem abs_add_abs_le_of_norm_sub_unitSelfDualI_le {v : SelfDualTensor ℝ} {ε : ℝ} (h : ‖v - unitSelfDualI‖ ≤ ε) : |v 1| + |v 2| ≤ 2 * ε := by
  have h1 := PiLp.norm_apply_le (v - unitSelfDualI) 1
  have h2 := PiLp.norm_apply_le (v - unitSelfDualI) 2
  simp [unitSelfDualI] at h1 h2 h
  linarith

theorem setOf_depth_pos_subset_of_admissible {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω) : {p | 0 < S.depth p} ⊆ Ω := fun p (hp : 0 < S.depth p) =>
  h.tsupport_cutoff_subset (subset_tsupport _ (by rw [Function.mem_support, h.cutoff_eq_one_of_neg_one_le_depth p (by linarith)]; exact one_ne_zero))

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]

theorem bounds_of_depth_pos_of_depth_le [Fact SeedAndUnitaryGaugeReduction] [Fact AtlasPropertiesHold] {C C' : ℝ} (hC' : 0 < C') {S : ConformalStructureData B} {Ω Y : Set X}
    {ζ : X → ℝ} {R W ε v : ℝ} (h : S.QuantitativeControl Ω Y ζ C R W ε v) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hQ : (∃ Q : IsometricBallChart S.metric.frameGeometry Ω ((𝒜.chart a).symm x), S.ChartBounded Q C) →
      ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.conformalFactor a) x‖ ≤ C' ∧ ((𝒜.chart a).symm x ∈ Ω →
      ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ C' ∧ ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ C'))
    (hx : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a) (hR : 𝒜.localize S.depth a x ≤ R) :
    |𝒜.localize S.conformalFactor a x| ≤ C ∧ ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ C' ∧ ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ C' ∧
      ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ C' ∧ ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ ε ∧
      |quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x 1| + |quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x 2| ≤ 2 * ε := by
  have h0 : 0 < S.depth ((𝒜.chart a).symm x) := hx.2
  have hY := h.sublevel_subset _ hR
  obtain ⟨Q, hb, -⟩ := h.exists_boundedChart _ hY
  obtain ⟨q1, q2⟩ := hQ ⟨Q, hb⟩
  obtain ⟨q2, q3⟩ := q2 (setOf_depth_pos_subset_of_admissible h.qualitative h0)
  have kv := h.approx_logPotential_on_support a x ⟨hx.1, subset_tsupport _ (by
    rw [Function.mem_support, h.cutoff_eq_one_of_depth_ge _ (by linarith)]; exact one_ne_zero), hY⟩
  have hf := hb.2.1 0 (Metric.mem_ball_self one_pos) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Function.comp_apply, Q.map_zero, Real.norm_eq_abs] at hf
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) (S.metric.frame a) (𝒜.chartTarget a) (𝒜.localize S.conformalFactor a) (S.metric.frame_isSmoothOn a)
    ((atlasPropertiesHold 𝒜).isSmooth_localize h.qualitative.contMDiff_conformalFactor a)
  refine ⟨hf, ?_, q2, q3, kv.1, abs_add_abs_le_of_norm_sub_unitSelfDualI_le kv.2.1⟩
  rw [(h5 x hx.1).2.2.2]
  linarith

theorem one_le_mul_and_le_mul_of_inv_sq_mul_le_sq {t' θ k ph l : ℝ} (ht : 0 < t') (ht1 : t' ≤ 1) (hph : 0 ≤ ph)
    (hl : 1 ≤ l) (h : (t' ^ 2)⁻¹ * (1 + θ ^ 2 + k ^ 2 + ph) ≤ l ^ 2) :
    1 ≤ t' * l ∧ θ ≤ t' * l ∧ k ≤ t' * l ∧ θ ^ 2 + k ^ 2 + ph ≤ l ^ 2 := by
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow] at h
  have h0 : 0 ≤ t' * l := by positivity
  refine ⟨abs_le_of_sq_le_sq' ?_ h0 |>.2, abs_le_of_sq_le_sq' ?_ h0 |>.2,
    abs_le_of_sq_le_sq' ?_ h0 |>.2, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · have : (t' * l) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h0 (by nlinarith) 2
    linarith

end ExponentialDecayWeight
end MonopoleEquations
