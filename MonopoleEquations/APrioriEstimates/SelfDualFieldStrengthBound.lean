import MonopoleEquations.APrioriEstimates.UniformFrameBounds
import MonopoleEquations.APrioriEstimates.InnerProductDivergenceEstimates
import MonopoleEquations.APrioriEstimates.PointwiseEnergyInequalities
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

set_option maxHeartbeats 800000 in
theorem pointwiseEnergyInequalities_of_le {κ c δ t h p b α l N fp F0 nu du na da nc dc nτ : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (δ0 : 0 ≤ δ)
    (t0 : 0 ≤ t) (h0 : 0 ≤ h) (p0 : 0 ≤ p) (b0 : 0 ≤ b) (α0 : 0 ≤ α) (l0 : 0 ≤ l) (N0 : 0 ≤ N)
    (f0 : 0 ≤ fp) (F00 : 0 ≤ F0) (hb : b ≤ κ * t) (ht : t ≤ κ * b) (hα : α ≤ κ * t) (hN : N ≤ κ)
    (hl : l ≤ c * (1 + t)) (hf : fp ≤ c) (hF : F0 ≤ c) (u1 : b ^ 2 ≤ κ * (du + c)) (u2 : nu ≤ 2 * δ * b)
    (τ : nτ ≤ 2 * t * h) (a2 : na ≤ t * (h + l + 4 * ((κ * p + c) * N)))
    (a1 : h ^ 2 - l ^ 2 - 8 * (c + (κ * p + c)) * t ^ 2 - h * (4 * ((κ * p + c) * N)) ≤ da)
    (c2 : nc ≤ α * (fp + p)) (c1 : p ^ 2 ≤ fp ^ 2 + 2 * dc + (fp + p) * (F0 + 4 * (κ * α ^ 2))) :
    PointwiseEnergyInequalities (20 * κ ^ 6) (40 * κ ^ 6 * c ^ 2) δ t h p nu du na da nc dc nτ := by
  have κ0 : 0 < κ := by linarith
  have k : ∀ n ≤ 6, κ ^ n ≤ κ ^ 6 := fun n hn => pow_le_pow_right₀ hκ hn
  have k0 := k 0 (by norm_num)
  have k1 := k 1 (by norm_num)
  have cc : c ≤ c ^ 2 := by nlinarith
  have c6 : c ^ 2 ≤ κ ^ 6 * c ^ 2 := by nlinarith
  have c7 : κ ^ 6 * c ≤ κ ^ 6 * c ^ 2 := by gcongr
  have hQ : 4 * ((κ * p + c) * N) ≤ 4 * ((κ * p + c) * κ) := by gcongr
  refine ⟨t0, h0, p0, ?_, ?_, τ, ?_, ?_, ?_, ?_⟩
  · have d0 : 0 ≤ du + c := by
      by_contra hn
      nlinarith [mul_pos κ0 (neg_pos.2 (not_le.1 hn)), sq_nonneg b]
    have e1 : t ^ 2 ≤ (κ * b) ^ 2 := by gcongr
    have e2 := mul_le_mul_of_nonneg_left u1 (sq_nonneg κ)
    have e3 := mul_le_mul_of_nonneg_right (k 3 (by norm_num)) d0
    have e4 := mul_nonneg (pow_nonneg κ0.le 6) d0
    have e5 := mul_nonneg (pow_nonneg κ0.le 6) (sq_nonneg c)
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hb δ0
    have e2 := mul_le_mul_of_nonneg_right k1 (mul_nonneg δ0 t0)
    have e3 := mul_nonneg (pow_nonneg κ0.le 6) (mul_nonneg δ0 t0)
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hQ h0
    have e2 := sq_nonneg (h - 4 * ((κ * p + c) * κ))
    have e3 := sq_nonneg (κ ^ 2 * p - κ * c)
    have e4 : l ^ 2 ≤ (c * (1 + t)) ^ 2 := by gcongr
    have e5 := sq_nonneg (c * (1 - t))
    have e6 := mul_nonneg κ0.le (sq_nonneg (p - t ^ 2))
    have e7 := mul_le_mul_of_nonneg_right (k 4 (by norm_num)) (sq_nonneg p)
    have e8 := mul_le_mul_of_nonneg_right k1 (sq_nonneg p)
    have e9 := mul_le_mul_of_nonneg_right k1 (pow_nonneg t0 4)
    have e10 := mul_le_mul_of_nonneg_right (k 2 (by norm_num)) (sq_nonneg c)
    have e11 := mul_le_mul_of_nonneg_right c6 (sq_nonneg t)
    have e12 := mul_le_mul_of_nonneg_right cc (sq_nonneg t)
    have e13 := mul_nonneg (pow_nonneg κ0.le 6) (pow_nonneg t0 4)
    have e14 := mul_nonneg (sq_nonneg c) (sq_nonneg t)
    linarith [sq_nonneg c]
  · refine a2.trans (mul_le_mul_of_nonneg_left ?_ t0)
    have e7 := mul_le_mul_of_nonneg_right (k 2 (by norm_num)) p0
    have e8 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ c)
    have e9 := mul_nonneg (pow_nonneg κ0.le 6) p0
    have e11 := mul_le_mul_of_nonneg_right (cc.trans c6) t0
    have e12 := mul_nonneg (mul_nonneg (pow_nonneg κ0.le 6) (sq_nonneg c)) t0
    linarith
  · have w0 : F0 + 4 * (κ * α ^ 2) ≤ c + 4 * (κ * (κ * t) ^ 2) := by gcongr
    have e1 : (fp + p) * (F0 + 4 * (κ * α ^ 2)) ≤ (c + p) * (c + 4 * (κ * (κ * t) ^ 2)) := by gcongr
    have e2 : fp ^ 2 ≤ c ^ 2 := by gcongr
    have e3 := sq_nonneg (c - (c + 4 * (κ * (κ * t) ^ 2)))
    have e4 := sq_nonneg (p - (c + 4 * (κ * (κ * t) ^ 2)))
    have e5 := sq_nonneg (c - 4 * (κ * (κ * t) ^ 2))
    have e13 := mul_nonneg (pow_nonneg κ0.le 6) (pow_nonneg t0 4)
    linarith [sq_nonneg c]
  · have e1 : α * (fp + p) ≤ (κ * t) * (c + p) := by gcongr
    have e2 : κ * (p + c) * t ≤ 20 * κ ^ 6 * (p + 40 * κ ^ 6 * c ^ 2) * t := by
      gcongr <;> linarith
    linarith

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}

theorem curvature_twistedConnection_eq [Fact CurvatureIdentities] [Fact GaugeConnectionIdentities] (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {A : GaugePotential 2 2} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (hq : ContDiffOn ℝ ∞ (spinConnection e f) U) {y : RealFourSpace} (hy : y ∈ U) (i j : Fin 4) :
    curvature e (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)) y i j = bifundamentalDoubletFirstRep.infinitesimalAction (fieldStrength e A y i j) + curvature e (spinConnection e f) y i j := by
  have hG : GaugeConnectionIdentities := Fact.out
  have h1 : bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f) = bifundamentalDoubletFirstRep.gaugeConnection A + spinConnection e f := by
    funext x i; exact add_comm _ _
  rw [h1, (Fact.out : CurvatureIdentities).curvature_add he (hG.connections_isMetricOn hV he hA).1.contDiffOn hq y hy, (hG.curvature_eq_infinitesimalAction hV he hA y hy i j).1]
  simp only [QuaternionicRepresentation.gaugeConnection, spinConnection, mul_smul_comm, smul_mul_assoc, hV.infinitesimalAction_mul_quaternionMul_comm, sub_self, add_zero, sub_zero]

theorem exists_norm_selfDualFieldStrength_le (K c₀ : ℝ) : ∃ c, 0 ≤ c ∧ ∀ e U f lam a φ, IsUnitaryGaugeSolution e U f lam a φ → ∀ y ∈ U, lam y ≤ K →
    ‖φ y‖ ≤ 1 → ‖quarterTwistSelfDualCurvature e f y‖ ≤ c₀ → ‖selfDualFieldStrength e (fun z => seedPotential e f z + a z) y‖ ≤ c := by
  have hc : Continuous fun z : ℝ × SelfDualTensor ℝ × RepresentationSpace => (WithLp.toLp 2 fun b => z.2.1 b • diagonalImagUnit +
      z.1 ^ 2 • (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap b (firstRepBasePointAtOne + z.2.2) (firstRepBasePointAtOne + z.2.2)) - unitSelfDualI b • diagonalImagUnit) : SelfDualTensor RankTwoGaugeAlgebra) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b => ?_)
    fun_prop
  obtain ⟨c, h⟩ := ((isCompact_Icc (a := (1 : ℝ)) (b := K)).prod
    ((isCompact_closedBall (0 : SelfDualTensor ℝ) c₀).prod (isCompact_closedBall (0 : RepresentationSpace) 1))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|c|, abs_nonneg _, fun e U f lam a φ hs y hy h1 h2 h3 => le_trans ?_ (le_abs_self c)⟩
  refine le_trans (le_of_eq ?_) (h (lam y, quarterTwistSelfDualCurvature e f y, φ y)
    ⟨⟨hs.one_le_lam y hy, h1⟩, by simpa using h3, by simpa using h2⟩)
  congr 1
  ext1 b
  exact hs.selfDualFieldStrength_eq y hy b

end CutoffDivergenceEnergyBound
end MonopoleEquations
