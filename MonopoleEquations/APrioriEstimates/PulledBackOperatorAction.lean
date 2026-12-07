import MonopoleEquations.APrioriEstimates.PulledBackCurvatureAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul SelfDualCurrentCovariance

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}

theorem perturbedOperator_positiveAction_eq_negativeAction [Fact LocalIsometryNaturality] [Fact PrincipalSymbolEquivariance] [Fact ConnectionTransitionCovariance] {f f' ρ ρ' : RealFourSpace → ℝ}
    (hT : IsTransition e U e' U' ψ k) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace}
    (hx : x ∈ U) (hρ : ρ x = ρ' (ψ x))
    (hcase : (∃ U₁, x ∈ U₁ ∧ IsTransition e U₁ e' U' ψ k ∧ ∀ z ∈ U₁, NormalizesImagI (k z).1) ∨ ρ' (ψ x) = 0) (v : RepresentationSpace) :
    chiralEquationRhs e f ρ (x, bifundamentalDoubletFirstRep.positiveAction (k x) v) = bifundamentalDoubletFirstRep.negativeAction (k x) (chiralEquationRhs e' f' ρ' (ψ x, v)) := by
  simp only [chiralEquationRhs, map_add, map_smul]
  rw [sum_directionalDeriv_symbol_eq_negativeAction hT hf' hfe hx v, hρ]
  congr 1
  rcases hcase with ⟨U₁, hx₁, hT₁, hN⟩ | h0
  · rw [sum_symbol_connectionFormJKPart_eq_negativeAction hT₁ hN hx₁ v]
  · simp [h0]

theorem norm_leftRightMulCLM_apply_of_norm_eq_one [Fact LeftRightMulIsDoubleCover] {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w : RealFourSpace) :
    ‖leftRightMulCLM a b w‖ = ‖w‖ := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 a b ha hb).1 w

theorem norm_twistTerm_eq_of_isTransition [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact SeedAndUnitaryGaugeReduction] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k)
    (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x)) {x : RealFourSpace} (hx : x ∈ U) :
    ‖quarterComplexGradient e f x‖ = ‖quarterComplexGradient e' f' (ψ x)‖ := by
  have hf : ContDiffOn ℝ ∞ f U :=
    (hf'.comp hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo).congr fun y hy => hfe y hy
  have s1 := ((Fact.out : SeedAndUnitaryGaugeReduction) e U f hT.isLocalIsometry.source_smoothOn hf).2.2.2.2.1 x hx
  have s2 := ((Fact.out : SeedAndUnitaryGaugeReduction) e' U' f' hT.isLocalIsometry.target_smoothOn hf').2.2.2.2.1 (ψ x) (hT.isLocalIsometry.mapsTo hx)
  obtain ⟨hp, hq, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  rw [s1.2.2.2, s2.2.2.2, covariantDeriv_zero_of_isTransition hT hf' hfe hx]
  show ‖pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) 1 _‖ / 4 = _
  rw [cotangentTensorMap_leftRightMulCLM_star_one, norm_leftRightMulCLM_apply_of_norm_eq_one hp hq]

theorem conjImMatrix_smul_selfDualTensorMap_unitSelfDualI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) :
    conjImMatrix p 0 0 • selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) unitSelfDualI = unitSelfDualI := by
  obtain ⟨h01, h02, h00, h10, h20⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
  refine PiLp.ext fun a => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, selfDualTensorMap_one_apply_eq_sum_conjImMatrix]
  fin_cases a <;> simp [Fin.sum_univ_three, unitSelfDualI, h01, h02, h10, h20] <;> nlinarith [h00]

theorem norm_quarterTwistSelfDualCurvature_sub_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] [Fact FieldEquationTransitionCovariance] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) : ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ = ‖quarterTwistSelfDualCurvature e' f' (ψ x) - unitSelfDualI‖ := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  obtain ⟨-, -, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI (hN x hx) hp
  have h1 : |conjImMatrix (k x).1 0 0| = 1 := by
    nlinarith [abs_nonneg (conjImMatrix (k x).1 0 0), sq_abs (conjImMatrix (k x).1 0 0)]
  conv_lhs => rw [quarterTwistSelfDualCurvature_eq_of_isTransition hT hN hf' hfe hx, ← conjImMatrix_smul_selfDualTensorMap_unitSelfDualI (hN x hx) hp, ← smul_sub, ← map_sub]
  rw [norm_smul, Real.norm_eq_abs, h1, one_mul]
  exact ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (k x).1 1 (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).2.2.2 hp (fun v => by simp) _

end MonopoleEquations.QuasiChartPullback
