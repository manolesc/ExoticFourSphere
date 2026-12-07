import MonopoleEquations.APrioriEstimates.SymbolPairingDivergenceLowerBound
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace SymbolPairingCurrent
open PerturbedCurrentDivergence

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem neg_eight_mul_divergence_symbolPairingCurrent_eq (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) {a : GaugePotential 2 2}
    {φ : RealFourSpace → RepresentationSpace} (hug : IsUnitaryGauge e U f a φ) (hx : x ∈ U) :
    -8 * divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x =
      (8 * ⟪seedCovariantDeriv e f φ x, infinitesimalActionTensor (a x) firstRepBasePointAtOne⟫ -
        8 * ⟪principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x), principalSymbol bifundamentalDoubletFirstRep.symbol (infinitesimalActionTensor (a x) firstRepBasePointAtOne)⟫) +
      (4 * ⟪selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 0, bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne (φ x) + bifundamentalDoubletFirstRep.polarizedMomentMap 0 (φ x) firstRepBasePointAtOne⟫ +
        4 * ⟪selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 1, bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne (φ x) + bifundamentalDoubletFirstRep.polarizedMomentMap 1 (φ x) firstRepBasePointAtOne⟫ +
        4 * ⟪selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 2, bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne (φ x) + bifundamentalDoubletFirstRep.polarizedMomentMap 2 (φ x) firstRepBasePointAtOne⟫) +
      (4:ℝ) • (currentDivergenceErrorBilinearSum (e.connectionFormJKPart x) (infinitesimalActionTensor (a x) firstRepBasePointAtOne) (φ x) + currentDivergenceErrorBilinearSum (e.connectionFormJKPart x) (infinitesimalActionTensor (a x) (φ x)) firstRepBasePointAtOne) +
      2 * ⟪complexStructure (quarterComplexGradient e f x), (4:ℝ) • (selfDualCurrentBilinearSumOneTwo (infinitesimalActionTensor (a x) firstRepBasePointAtOne) (φ x) + selfDualCurrentBilinearSumOneTwo (infinitesimalActionTensor (a x) (φ x)) firstRepBasePointAtOne)⟫ := by
  have he := hug.frame_isSmoothOn
  obtain ⟨hth, -, -, hsA, -, -, -, -⟩ := hSB e U f he hug.contDiffOn_f
  have hAs : ∀ s : ℝ, ContDiffOn ℝ ∞ (perturbedPotential e f a s) U := fun s => hsA.add (hug.contDiffOn_potential.const_smul s)
  have hPs : ∀ t : ℝ, ContDiffOn ℝ ∞ (perturbedField φ t) U := fun t => contDiffOn_const.add (hug.contDiffOn_spinor.const_smul t)
  have hcov : ∀ s t, ContDiffOn ℝ ∞ (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t)) U :=
    fun s t => contDiffOn_covariantDeriv he (hW.twistedConnection_isMetricOn_and_curvature hV he (hAs s) hth).1.contDiffOn (hPs t)
  have hJ : ∀ s t, DifferentiableAt ℝ (perturbedCurrentSum e f a φ s t) x := fun s t =>
    he.differentiableAt (contDiffOn_selfDualCurrentSum (hcov s t) (hPs t)) hx
  have hA0 : ∀ j, DifferentiableAt ℝ (fun y => seedPotential e f y j) x := fun j =>
    he.differentiableAt (contDiffOn_piLp_iff.mp hsA j) hx
  have ha : ∀ j, DifferentiableAt ℝ (fun y => a y j) x := fun j =>
    he.differentiableAt (contDiffOn_piLp_iff.mp hug.contDiffOn_potential j) hx
  have hG : ∀ s t, divergence e (0 : Connection ℝ) (perturbedCurrentSum e f a φ s t) x =
      (‖t • seedCovariantDeriv e f φ x + s • infinitesimalActionTensor (a x) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a x) (φ x)‖ ^ 2 -
        ‖principalSymbol bifundamentalDoubletFirstRep.symbol (t • seedCovariantDeriv e f φ x + s • infinitesimalActionTensor (a x) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a x) (φ x))‖ ^ 2) +
      (⟪selfDualFieldStrength e (seedPotential e f) x 0 + s • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 0 + s ^ 2 • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 0,
          bifundamentalDoubletFirstRep.polarizedMomentMap 0 (firstRepBasePointAtOne + t • φ x) (firstRepBasePointAtOne + t • φ x)⟫ +
        ⟪selfDualFieldStrength e (seedPotential e f) x 1 + s • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 1 + s ^ 2 • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 1,
          bifundamentalDoubletFirstRep.polarizedMomentMap 1 (firstRepBasePointAtOne + t • φ x) (firstRepBasePointAtOne + t • φ x)⟫ +
        ⟪selfDualFieldStrength e (seedPotential e f) x 2 + s • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 2 + s ^ 2 • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 2,
          bifundamentalDoubletFirstRep.polarizedMomentMap 2 (firstRepBasePointAtOne + t • φ x) (firstRepBasePointAtOne + t • φ x)⟫) -
      e.twistSelfDualCurvature (quarterComplexGradient e f) x 0 * ‖firstRepBasePointAtOne + t • φ x‖ ^ 2 +
      currentDivergenceErrorBilinearSum (e.connectionFormJKPart x) (t • seedCovariantDeriv e f φ x + s • infinitesimalActionTensor (a x) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a x) (φ x)) (firstRepBasePointAtOne + t • φ x) +
      2 * ⟪complexStructure (quarterComplexGradient e f x),
        selfDualCurrentBilinearSumOneTwo (t • seedCovariantDeriv e f φ x + s • infinitesimalActionTensor (a x) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a x) (φ x)) (firstRepBasePointAtOne + t • φ x)⟫ := by
    intro s t
    have k2 := hW.divergence_selfDualCurrent_eq (P := bifundamentalDoubletFirstRep) (e := e) (U := U) (A := perturbedPotential e f a s) (θ := quarterComplexGradient e f) (Ψ := perturbedField φ t)
      hV he (hAs s) hth (hPs t) x hx
    have d0 : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.selfDualCurrent 0
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y)) x :=
      he.differentiableAt (contDiffOn_selfDualCurrent (hcov s t) (hPs t) 0) hx
    have d12 : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.selfDualCurrent 1
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y) + bifundamentalDoubletFirstRep.selfDualCurrent 2
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y)) x :=
      he.differentiableAt ((contDiffOn_selfDualCurrent (hcov s t) (hPs t) 1).add (contDiffOn_selfDualCurrent (hcov s t) (hPs t) 2)) hx
    have hsplit := divergence_add (e := e) d0 d12
    beta_reduce at hsplit
    rw [show perturbedCurrentSum e f a φ s t = fun y => bifundamentalDoubletFirstRep.selfDualCurrent 0
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y) + (bifundamentalDoubletFirstRep.selfDualCurrent 1
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y) + bifundamentalDoubletFirstRep.selfDualCurrent 2
        (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y)) from rfl,
      hsplit, k2.1, k2.2, covariantDeriv_perturbedField_eq hSB hug hx s t]
    have hF : selfDualFieldStrength e (perturbedPotential e f a s) x = selfDualFieldStrength e (seedPotential e f) x + s • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) +
        s ^ 2 • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) := selfDualFieldStrength_add_smul hA0 ha s
    rw [hF, show perturbedField φ t x = firstRepBasePointAtOne + t • φ x from rfl]
    set B := t • seedCovariantDeriv e f φ x + s • infinitesimalActionTensor (a x) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a x) (φ x)
    have alg := (hW.algebraic_identities B (firstRepBasePointAtOne + t • φ x) hV).1
    rw [Fin.sum_univ_three] at alg
    simp only [PiLp.add_apply, PiLp.smul_apply, QuaternionicRepresentation.momentMap, currentDivergenceErrorBilinearSum, selfDualCurrentBilinearSumOneTwo, currentDivergenceErrorBilinear, selfDualCurrentBilinear, LinearMap.add_apply,
      LinearMap.mk₂_apply]
    linarith
  have hloc : (fun y => mixedSignCombination fun s t => perturbedCurrentSum e f a φ s t y) =ᶠ[𝓝 x]
      fun y => (-8 : ℝ) • symbolPairingCurrent (a y) (φ y) := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy
    have hJy : ∀ s t, perturbedCurrentSum e f a φ s t y = selfDualCurrentBilinearSum (t • seedCovariantDeriv e f φ y + s • infinitesimalActionTensor (a y) firstRepBasePointAtOne +
        (s * t) • infinitesimalActionTensor (a y) (φ y)) (firstRepBasePointAtOne + t • φ y) := by
      intro s t
      show selfDualCurrentSum _ _ = _
      rw [covariantDeriv_perturbedField_eq hSB hug hy s t]; rfl
    simp only [hJy]
    rw [mixedSignCombination_bilinear_eq, ← selfDualCurrentSum_eq_selfDualCurrentBilinearSum, ← selfDualCurrentSum_eq_selfDualCurrentBilinearSum, selfDualCurrentSum_infinitesimalActionTensor_swap hV, selfDualCurrentSum_basePoint_eq_neg_symbolPairingCurrent hW hV _ (hug.mem_normalSlice y hy)]
    module
  have hL : mixedSignCombination (fun s t => divergence e (0 : Connection ℝ) (perturbedCurrentSum e f a φ s t) x) =
      -8 * divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x := by
    rw [← divergence_mixedSignCombination hJ, (divergence_congr hloc).eq_of_nhds, divergence_smul]
  rw [← hL]
  simp only [mixedSignCombination, hG]
  have hQ := mixedSignCombination_norm_sq_sub_norm_sq_principalSymbol (seedCovariantDeriv e f φ x) (infinitesimalActionTensor (a x) firstRepBasePointAtOne) (infinitesimalActionTensor (a x) (φ x))
  have hF0 := mixedSignCombination_inner_quadratic (selfDualFieldStrength e (seedPotential e f) x 0) (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 0)
    (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 0) (bifundamentalDoubletFirstRep.polarizedMomentMap 0) firstRepBasePointAtOne (φ x)
  have hF1 := mixedSignCombination_inner_quadratic (selfDualFieldStrength e (seedPotential e f) x 1) (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 1)
    (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 1) (bifundamentalDoubletFirstRep.polarizedMomentMap 1) firstRepBasePointAtOne (φ x)
  have hF2 := mixedSignCombination_inner_quadratic (selfDualFieldStrength e (seedPotential e f) x 2) (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) 2)
    (selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) 2) (bifundamentalDoubletFirstRep.polarizedMomentMap 2) firstRepBasePointAtOne (φ x)
  have hE := mixedSignCombination_bilinear_eq (currentDivergenceErrorBilinearSum (e.connectionFormJKPart x)) (seedCovariantDeriv e f φ x) (infinitesimalActionTensor (a x) firstRepBasePointAtOne) (infinitesimalActionTensor (a x) (φ x)) firstRepBasePointAtOne (φ x)
  have hJ12 := mixedSignCombination_bilinear_eq selfDualCurrentBilinearSumOneTwo (seedCovariantDeriv e f φ x) (infinitesimalActionTensor (a x) firstRepBasePointAtOne) (infinitesimalActionTensor (a x) (φ x)) firstRepBasePointAtOne (φ x)
  have hJu := congrArg (fun z => ⟪complexStructure (quarterComplexGradient e f x), z⟫) hJ12
  simp only [mixedSignCombination] at hQ hF0 hF1 hF2 hE hJu
  rw [inner_add_right, inner_sub_right, inner_sub_right] at hJu
  simp only [smul_eq_mul] at hE ⊢
  linear_combination hQ + hF0 + hF1 + hF2 + hE + 2 * hJu

theorem codiffSelfDualOperator_snd_eq_selfDualPart {a : GaugePotential 2 2} (ha : DifferentiableAt ℝ a x) :
    (codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd = selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e (seedPotential e f) a x) := by
  rw [(TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual e (adjointConnection (seedPotential e f)) a x).2.1]
  congr 1
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have hi := Frame.directionalDeriv_piLp_apply (e := e) ha i j
  have hj := Frame.directionalDeriv_piLp_apply (e := e) ha j i
  have hc : ∀ k, e.structureCoeff i j k x = e.connectionCoeff i j k x - e.connectionCoeff j i k x := fun k => (Frame.connectionCoeff_sub_swap e i j k x).symm
  simp only [antisymmetrize, cotangentTensorEntry, fieldStrengthLinearPart, covariantDeriv, covariantDerivAlong, Connection.cotangentTensor, adjointConnection, piLpCLM_apply, piLpProj_apply, PiLp.toLp_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply, hi, hj, hc, sub_smul,
    Finset.sum_sub_distrib]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (a x i) (seedPotential e f x j)]
  abel

end SymbolPairingCurrent
end MonopoleEquations
