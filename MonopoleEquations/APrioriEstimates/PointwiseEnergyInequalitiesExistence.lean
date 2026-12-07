import MonopoleEquations.APrioriEstimates.SelfDualFieldStrengthBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

set_option maxHeartbeats 1000000 in
theorem exists_pointwiseEnergyInequalities [Fact NormSqDivCovariantDerivLowerBound] [Fact DivCovariantDerivCurvatureEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact UnitaryGaugeNormComparison] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SelfDualCurrentIdentities]
    [Fact ScalarIdentities] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] [Fact FieldStrengthIdentities]
    [Fact UniformContDiffBoundComp] : ∃ k, 1 ≤ k ∧ ∃ δ₁ > 0, δ₁ ≤ 1 ∧ ∀ K : ℝ, ∃ c, 1 ≤ c ∧
    ∀ e U f lam a φ δ, IsUnitaryGaugeSolution e U f lam a φ → FrameBoundedOn e U 4 K → IteratedFDerivBoundedOn f U 4 K → 0 ≤ δ → δ ≤ δ₁ →
    (∀ y ∈ U, lam y ≤ K ∧ ‖φ y‖ ≤ δ) → ∃ (τ t h : RealFourSpace → ℝ) (Ju Ja Jc : RealFourSpace → RealFourSpace),
    ContDiffOn ℝ ∞ τ U ∧ ContDiffOn ℝ ∞ Ju U ∧ ContDiffOn ℝ ∞ Ja U ∧ ContDiffOn ℝ ∞ Jc U ∧
    (∀ y, τ y = t y ^ 2) ∧ ∀ y ∈ U, PointwiseEnergyInequalities k c δ (t y) (h y) ‖antiSelfDualFieldStrength e (fun z => seedPotential e f z + a z) y‖
      ‖Ju y‖ (divergence e (0 : Connection ℝ) Ju y) ‖Ja y‖ (divergence e (0 : Connection ℝ) Ja y) ‖Jc y‖
      (divergence e (0 : Connection ℝ) Jc y) ‖covariantDeriv e (0 : Connection ℝ) τ y‖ := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hSc : ScalarIdentities := Fact.out
  obtain ⟨δp, δp0, m, m0, Kp, Kp0, hp⟩ := (Fact.out : NormSqDivCovariantDerivLowerBound)
  obtain ⟨Kw, Kw0, hw⟩ := (Fact.out : DivCovariantDerivCurvatureEstimate)
  obtain ⟨δu, δu0, Ku, Ku0, hu⟩ := (Fact.out : UnitaryGaugeNormComparison)
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ, 0 ≤ ρ ∧ ∀ ξ, ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ‖ ≤ ρ * ‖ξ‖ :=
    ⟨_, norm_nonneg _, bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm⟩
  obtain ⟨β, β0, hβ⟩ : ∃ β, 0 ≤ β ∧ ∀ ξ η : RankTwoGaugeAlgebra, ‖InfinitesimalGaugeAlgebra.bracket ξ η‖ ≤ β * ‖ξ‖ * ‖η‖ :=
    ⟨_, norm_nonneg _, (InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)).le_opNorm₂⟩
  obtain ⟨κ, κ1, κu, κu', κρ, κβ, κN, κm⟩ : ∃ κ : ℝ, 1 ≤ κ ∧ Ku ≤ κ ∧ Ku * (Ku + 1) ≤ κ ∧ ρ ≤ κ ∧ β ≤ κ ∧
      ‖firstRepBasePointAtOne‖ + 1 ≤ κ ∧ 1 / m ≤ κ := by
    have : 0 ≤ Ku * Ku := by positivity
    have : 0 ≤ 1 / m := by positivity
    have := norm_nonneg firstRepBasePointAtOne
    refine ⟨Ku * (Ku + 1) + ρ + β + (‖firstRepBasePointAtOne‖ + 1) + 1 / m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hβ' : ∀ ξ η : RankTwoGaugeAlgebra, ‖InfinitesimalGaugeAlgebra.bracket ξ η‖ ≤ κ * ‖ξ‖ * ‖η‖ := fun ξ η => (hβ ξ η).trans (by gcongr)
  refine ⟨20 * κ ^ 6, by nlinarith [one_le_pow₀ κ1 (n := 6)], min 1 (min δp δu), by positivity,
    min_le_left _ _, fun K => ?_⟩
  obtain ⟨c₀, c01, hgeo⟩ := exists_geometricBoundAt_of_boundedOn K
  obtain ⟨cF, cF0, hfP⟩ := exists_norm_selfDualFieldStrength_le K c₀
  obtain ⟨c, c1, d0, d1, d2, d3, d4, d5⟩ : ∃ c : ℝ, 1 ≤ c ∧ c₀ ≤ c ∧ cF ≤ c ∧ κ * cF + c₀ ≤ c ∧
      3 * Kp * c₀ ^ 2 ≤ c ∧ 4 * (κ * cF * κ + c₀ * κ) ≤ c ∧ Kw * (c₀ + c₀) ≤ c := by
    have : 0 ≤ κ * cF := by positivity
    have : 0 ≤ 3 * Kp * c₀ ^ 2 := by positivity
    have : 0 ≤ 4 * (κ * cF * κ + c₀ * κ) := by positivity
    have : 0 ≤ Kw * (c₀ + c₀) := by positivity
    refine ⟨cF + (κ * cF + c₀) + 3 * Kp * c₀ ^ 2 + 4 * (κ * cF * κ + c₀ * κ) + Kw * (c₀ + c₀),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨40 * κ ^ 6 * c ^ 2, by nlinarith [one_le_pow₀ κ1 (n := 6), one_le_pow₀ c1 (n := 2)],
    fun e U f lam a φ δ hs hF hf δ0 hδ hb => ?_⟩
  have he := hs.isUnitaryGauge.frame_isSmoothOn
  obtain ⟨sθ, -, -, sA0, -, hUG, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f he hs.isUnitaryGauge.contDiffOn_f
  let A : GaugePotential 2 2 := fun z => seedPotential e f z + a z
  let Ψ : RealFourSpace → RepresentationSpace := fun z => firstRepBasePointAtOne + φ z
  have sA : ContDiffOn ℝ ∞ A U := sA0.add hs.isUnitaryGauge.contDiffOn_potential
  have sΨ : ContDiffOn ℝ ∞ Ψ U := contDiffOn_const.add hs.isUnitaryGauge.contDiffOn_spinor
  have mA : (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)).IsMetricOn U := ((Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature hV he sA sθ).1
  have m0' : (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (quarterComplexGradient e f)).IsMetricOn U :=
    ((Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature hV he sA0 sθ).1
  have sq' : ContDiffOn ℝ ∞ (spinConnection e f) U := by
    have := ((Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature (A := fun _ => 0) hV he contDiffOn_const sθ).1.contDiffOn
    refine this.congr fun x _ => ?_
    funext i; simp [spinConnection, QuaternionicRepresentation.twistedConnection]
  have sT : ContDiffOn ℝ ∞ (twistedCovariantDeriv e f A Ψ) U := contDiffOn_covariantDeriv he mA.contDiffOn sΨ
  obtain ⟨Ja, sa, ha⟩ := exists_field_sq_secondCovariantDeriv_le_divergence he mA sΨ
  obtain ⟨Jc, sc, hc⟩ := exists_field_sq_antiSelfDualFieldStrength_le (b := fun y => -a y) he sA hs.isUnitaryGauge.contDiffOn_potential.neg (by linarith) hβ'
  have eA : A + (fun y => -a y) = seedPotential e f := by funext y; simp [A]
  rw [eA] at hc
  refine ⟨fun y => ‖twistedCovariantDeriv e f A Ψ y‖ ^ 2, fun y => ‖twistedCovariantDeriv e f A Ψ y‖,
    fun y => ‖iteratedCovariantDerivTwo e (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)) Ψ y‖, covariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2), Ja, Jc,
    sT.norm_sq ℝ, contDiffOn_covariantDeriv he contDiffOn_const (hs.isUnitaryGauge.contDiffOn_spinor.norm_sq ℝ), sa, sc, fun _ => rfl,
    fun y hy => ?_⟩
  have G := hgeo e U f he hs.isUnitaryGauge.contDiffOn_f hF hf y hy
  have φδ := (hb y hy).2
  have φ1 : ‖φ y‖ ≤ 1 := φδ.trans (hδ.trans (min_le_left _ _))
  have φp : ‖φ y‖ ≤ δp := φδ.trans (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have φu : ‖φ y‖ ≤ δu := φδ.trans (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have nP : ‖selfDualFieldStrength e A y‖ ≤ cF := hfP e U f lam a φ hs y hy (hb y hy).1 φ1 G.norm_quarterTwistSelfDualCurvature_le
  have nΨ : ‖Ψ y‖ ≤ κ := (norm_add_le _ _).trans (by linarith)
  obtain ⟨u1, u2, u3⟩ := hu (a y) (φ y) (seedCovariantDeriv e f φ y) (twistedCovariantDeriv e f A Ψ y) (hs.isUnitaryGauge.mem_normalSlice y hy) φu
    (hUG a φ hs.isUnitaryGauge y hy).1 (hUG a φ hs.isUnitaryGauge y hy).2
  have u4 := u3 (hs.principalSymbol_eq_zero y hy)
  have t0 := norm_nonneg (twistedCovariantDeriv e f A Ψ y)
  have b0 := norm_nonneg (seedCovariantDeriv e f φ y)
  have α0 := norm_nonneg (a y)
  have p0 := norm_nonneg (antiSelfDualFieldStrength e A y)
  have kt := mul_le_mul_of_nonneg_right κu t0
  have hR : ∀ i j, ‖curvature e (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)) y i j‖ ≤ κ * ‖antiSelfDualFieldStrength e A y‖ + c := fun i j => by
    rw [curvature_twistedConnection_eq hV he sA sq' hy]
    have h1 : ‖fieldStrength e A y i j‖ ≤ cF + ‖antiSelfDualFieldStrength e A y‖ :=
      ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i)).trans
        ((norm_fieldStrength_le_add he sA y).trans (by linarith))
    have h2 : ρ * ‖fieldStrength e A y i j‖ ≤ κ * (cF + ‖antiSelfDualFieldStrength e A y‖) := by gcongr
    refine (norm_add_le _ _).trans ?_
    linarith [hρ (fieldStrength e A y i j), G.norm_curvature_spinConnection_le i j]
  obtain ⟨a2, a1⟩ := ha y hy c _ (by linarith) (by positivity) (fun i j => (G.abs_contractedCurvature_le i j).trans d0) hR
  obtain ⟨c2, c1'⟩ := hc y hy
  simp only [norm_neg] at c2 c1'
  refine pointwiseEnergyInequalities_of_le (b := ‖seedCovariantDeriv e f φ y‖) κ1 c1 δ0 t0 (norm_nonneg _) p0 b0 α0 (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (by linarith) ?_ (by linarith) nΨ ?_ (nP.trans d1) (G.norm_fieldStrength_seedPotential_le.trans d0)
    ?_ ?_ ?_ a2 a1 c2 c1'
  · nlinarith [mul_le_mul_of_nonneg_left u4 Ku0.le, mul_le_mul_of_nonneg_right κu' b0]
  · have h1 := hw 2 2 RepresentationSpace bifundamentalDoubletFirstRep e U A (quarterComplexGradient e f) Ψ hV he sA sθ sΨ
      (fun x hx => by rw [firstOrderOperator_eq_principalSymbol]; exact hs.principalSymbol_eq_zero x hx) y hy
    have h2 : ‖∑ b, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b) (bifundamentalDoubletFirstRep.infinitesimalAction (selfDualFieldStrength e A y b) (Ψ y) +
        e.twistSelfDualCurvature (quarterComplexGradient e f) y b • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (Ψ y))‖ ≤ 4 * (κ * cF * κ + c₀ * κ) := by
      have n1 : ∀ b, ‖imaginaryUnits b‖ = 1 := fun b => by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
          ← QuaternionicConnectionTensor.imCoords_eq_inner]
        fin_cases b <;> simp [imCoords, imaginaryUnits]
      have : ∀ b, ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b) (bifundamentalDoubletFirstRep.infinitesimalAction (selfDualFieldStrength e A y b) (Ψ y) +
          e.twistSelfDualCurvature (quarterComplexGradient e f) y b • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (Ψ y))‖ ≤ κ * cF * κ + c₀ * κ := fun b => by
        rw [hV.norm_quaternionMul, n1, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hρ _).trans ?_) nΨ
          gcongr
          exact (PiLp.norm_apply_le _ b).trans nP
        · rw [norm_smul, hV.norm_quaternionMul, n1, one_mul]
          gcongr
          exact (PiLp.norm_apply_le _ b).trans G.norm_quarterTwistSelfDualCurvature_le
      have z : 0 ≤ κ * cF * κ + c₀ * κ := by positivity
      refine (norm_sum_le _ _).trans ?_
      rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]
    have h3 : Kw * (‖quarterComplexGradient e f y‖ + ‖e.connectionFormJKPart y‖) * ‖twistedCovariantDeriv e f A Ψ y‖ ≤ c * ‖twistedCovariantDeriv e f A Ψ y‖ := by
      gcongr
      refine le_trans ?_ d5
      gcongr
      exacts [G.norm_quarterComplexGradient_le, G.norm_connectionFormJKPart_le]
    have h4 := norm_le_norm_add_norm_sub' (divCovariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)) Ψ y)
      (∑ b, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b) (bifundamentalDoubletFirstRep.infinitesimalAction (selfDualFieldStrength e A y b) (Ψ y) + e.twistSelfDualCurvature (quarterComplexGradient e f) y b • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (Ψ y)))
    have h5 := h1.trans h3
    linarith
  · have h1 := hp e U f lam a φ hs y hy φp
    have h2 : Kp * (‖quarterComplexGradient e f y‖ ^ 2 + ‖e.connectionFormJKPart y‖ ^ 2 + ‖quarterTwistSelfDualCurvature e f y‖) * ‖φ y‖ ^ 2 ≤
        Kp * (c₀ ^ 2 + c₀ ^ 2 + c₀ ^ 2) * 1 ^ 2 := by
      gcongr
      exacts [G.norm_quarterComplexGradient_le, G.norm_connectionFormJKPart_le, G.norm_quarterTwistSelfDualCurvature_le.trans (by nlinarith)]
    have h3 : 0 ≤ m * lam y ^ 2 * ‖φ y‖ ^ 2 := by positivity
    have h4 : m * ‖seedCovariantDeriv e f φ y‖ ^ 2 ≤ divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) y + c := by linarith
    have h5 : 1 ≤ κ * m := (div_le_iff₀ m0).1 κm
    have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ κ)
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖seedCovariantDeriv e f φ y‖)
    show _ ≤ κ * (divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) y + c)
    linarith
  · refine (hSc.norm_covariantDeriv_normSq_le m0' y hy (he.differentiableAt hs.isUnitaryGauge.contDiffOn_spinor hy)).trans ?_
    show _ * ‖seedCovariantDeriv e f φ y‖ ≤ _
    gcongr
  · exact hSc.norm_covariantDeriv_normSq_le (mA.cotangentTensor he) y hy (he.differentiableAt sT hy)

end CutoffDivergenceEnergyBound
end MonopoleEquations
