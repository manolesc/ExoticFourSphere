import MonopoleEquations.APrioriEstimates.SeedPotentialFieldStrength
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace SeedPotentialFieldStrength

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem seedCovariantDeriv_apply (φ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) (i : Fin 4) : seedCovariantDeriv e f φ x i =
    e.directionalDeriv i φ x + (e.connectionFormICoeff x i + quarterComplexGradient e f x i) • (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (φ x) + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (φ x)) := by
  simp [seedCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.twistedConnection, seedPotential, smul_add]

theorem seedCovariantDeriv_mem_normalSlice {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {A : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η A m) {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (hug : IsUnitaryGauge e U f a φ) (hx : x ∈ U) (i : Fin 4) :
    seedCovariantDeriv e f φ x i ∈ normalSlice := by
  rw [seedCovariantDeriv_apply]
  exact add_mem_normalSlice (directionalDeriv_mem_normalSlice hug.frame_isSmoothOn hug.contDiffOn_spinor hug.mem_normalSlice hx i)
    (smul_mem_normalSlice _ (hS.reducedConnection_mem_normalSlice _ (hug.mem_normalSlice x hx)))

theorem twistedCovariantDeriv_seed_add_eq {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {A : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η A m) (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) (i : Fin 4) :
    twistedCovariantDeriv e f (fun y => seedPotential e f y + a y) (fun y => firstRepBasePointAtOne + φ y) x i =
      seedCovariantDeriv e f φ x i + bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (firstRepBasePointAtOne + φ x) := by
  have hd : e.directionalDeriv i (fun y => firstRepBasePointAtOne + φ y) x = e.directionalDeriv i φ x := by
    simp only [Frame.directionalDeriv, fderiv_const_add]
  have hk : bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = -bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne := eq_neg_of_add_eq_zero_right hS.reducedConnection_seed_eq_zero
  rw [seedCovariantDeriv_apply]
  simp only [twistedCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.twistedConnection, seedPotential, PiLp.toLp_apply, PiLp.add_apply, hd,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, hk]
  module

theorem principalSymbol_twistedCovariantDeriv (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) :
    principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A Ψ x) = bifundamentalDoubletFirstRep.chiralOperator e A Ψ x - chiralEquationRhs e f (fun _ => 1) (x, Ψ x) := by
  rw [twistedCovariantDeriv, ← firstOrderOperator_eq_principalSymbol, (hW.firstOrderOperator_twistedConnection_eq e A Ψ x hV).1 (quarterComplexGradient e f)]
  have h2 := (hW.firstOrderOperator_twistedConnection_eq e A Ψ x hV).2 (1 / 4) f
  simp only [map_sub, ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
  rw [show quarterComplexGradient e f = e.scaledComplexGradient (1 / 4) f from rfl, h2]
  simp only [chiralEquationRhs, one_smul]
  module

end SeedPotentialFieldStrength
open SeedPotentialFieldStrength

theorem seedAndUnitaryGaugeReduction_holds [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FirstRepBasePointMomentProperties] : SeedAndUnitaryGaugeReduction := by
  obtain ⟨η, Am, m, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hW : SelfDualCurrentIdentities := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hM : FirstRepBasePointMomentProperties := Fact.out
  intro e U f he hf
  refine ⟨contDiffOn_quarterComplexGradient he hf, contDiffOn_quarterTwistSelfDualCurvature he hf, contDiffOn_connectionFormJKPart he, contDiffOn_seedPotential he hf,
    fun x hx => ⟨fun b => selfDualFieldStrength_antiSelfDualFieldStrength_seedPotential he hf hx b, seedCovariantDeriv_const_eq_zero hS x, scaledMomentMap_basePoint_eq hM, norm_quarterComplexGradient x⟩,
    fun a φ hug x hx => ⟨seedCovariantDeriv_mem_normalSlice hS hug hx, twistedCovariantDeriv_seed_add_eq hS a φ x⟩,
    fun A Ψ x => principalSymbol_twistedCovariantDeriv hW hV A Ψ x, ?_⟩
  intro δ₀ n ρ lam a φ hT hug hpt hpin
  refine ⟨hug, fun x hx => (hpt x hx).2.2, fun x hx => ?_, fun x hx b => ?_⟩
  · rw [principalSymbol_twistedCovariantDeriv hW hV, hpin.chiralOperator_eq x hx]
    simp [chiralEquationRhs, (hpt x hx).2.1]
  · have hF := hpin.curvatureResidual_eq b x hx
    have hn : n (firstRepBasePointAtOne + φ x) = diagonalImagUnit := (hT.apply_seed_add_of_mem_normalSlice (φ x) (hug.mem_normalSlice x hx) (hpt x hx).1).1
    simp only [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, PiLp.sub_apply, curvatureEquationRhs, hn, (hpt x hx).2.1, one_mul] at hF
    rw [sub_eq_iff_eq_add] at hF
    rw [hF]
    module

instance instFactSeedProperties
    [Fact ExistsSeedCoordinates] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FirstRepBasePointMomentProperties] : Fact SeedAndUnitaryGaugeReduction :=
  ⟨seedAndUnitaryGaugeReduction_holds⟩

end MonopoleEquations
