import MonopoleEquations.APrioriEstimates.CutoffFieldStrengthExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace CutoffSolutionResidualBounds

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem smul_mem_normalSlice (c : ℝ) {v : RepresentationSpace} (hv : v ∈ normalSlice) : c • v ∈ normalSlice := by
  intro ξ; rw [inner_smul_right, hv ξ, mul_zero]

theorem isUnitaryGauge_smul {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} {χ : RealFourSpace → ℝ} (hug : IsUnitaryGauge e U f a φ) (hχ : ContDiffOn ℝ ∞ χ U) :
    IsUnitaryGauge e U f (fun y => χ y • a y) (fun y => χ y • φ y) :=
  ⟨hug.frame_isSmoothOn, hug.contDiffOn_f, hχ.smul hug.contDiffOn_potential, hχ.smul hug.contDiffOn_spinor, fun y hy => smul_mem_normalSlice _ (hug.mem_normalSlice y hy)⟩

theorem principalSymbol_symbol_apply (B : CotangentTensor RepresentationSpace) : principalSymbol bifundamentalDoubletFirstRep.symbol B = ∑ i, bifundamentalDoubletFirstRep.symbol i (B i) := by
  simp [principalSymbol, ContinuousLinearMap.sum_apply]

theorem principalSymbol_twistedCovariantDeriv_seed_add_smul [Fact SeedAndUnitaryGaugeReduction] {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} {χ : RealFourSpace → ℝ}
    (hsol : IsUnitaryGaugeSolution e U f (fun _ => 1) a φ) (hχ : ContDiffOn ℝ ∞ χ U) (hx : x ∈ U) :
    principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f (fun y => seedPotential e f y + χ y • a y) (fun y => firstRepBasePointAtOne + χ y • φ y) x) =
      ∑ i, bifundamentalDoubletFirstRep.symbol i (covariantDeriv e (0 : Connection ℝ) χ x i • φ x + (χ x * (χ x - 1)) • bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (φ x)) := by
  have hug := hsol.isUnitaryGauge
  obtain ⟨-, -, -, -, -, hUG, -, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f hug.frame_isSmoothOn hug.contDiffOn_f
  have h1 := (hUG _ _ (isUnitaryGauge_smul hug hχ) x hx).2
  have h2 := (hUG a φ hug x hx).2
  have h3 := hsol.principalSymbol_eq_zero x hx
  have dχ := hug.frame_isSmoothOn.differentiableAt hχ hx
  have dφ := hug.frame_isSmoothOn.differentiableAt hug.contDiffOn_spinor hx
  rw [← sub_zero (principalSymbol bifundamentalDoubletFirstRep.symbol _), ← smul_zero (χ x), ← h3, ← map_smul, ← map_sub, principalSymbol_symbol_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [PiLp.sub_apply, PiLp.smul_apply, h1 i, h2 i, seedCovariantDeriv_smul dχ dφ, covariantDeriv_zero_apply]
  simp only [PiLp.smul_apply, map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
  module

theorem curvatureResidual_seed_add_smul [Fact SeedAndUnitaryGaugeReduction] {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} {χ : RealFourSpace → ℝ}
    (hsol : IsUnitaryGaugeSolution e U f (fun _ => 1) a φ) (hχ : ContDiffOn ℝ ∞ χ U) (hx : x ∈ U) :
    bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (fun y => seedPotential e f y + χ y • a y) (fun y => firstRepBasePointAtOne + χ y • φ y) x =
      WithLp.toLp 2 (fun b => (quarterTwistSelfDualCurvature e f x b - unitSelfDualI b) • diagonalImagUnit) + (χ x - χ x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (φ x) (φ x) +
        selfDualComponents _ (covectorWedge (covariantDeriv e (0 : Connection ℝ) χ x) (a x)) + (χ x ^ 2 - χ x) • selfDualComponents _ (bracketWedge (a x)) := by
  have hug := hsol.isUnitaryGauge
  obtain ⟨-, -, -, hA0, hpt, -, -, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f hug.frame_isSmoothOn hug.contDiffOn_f
  have hP0 := fun b => ((hpt x hx).1 b).1
  have hT0 := (hpt x hx).2.2.1
  have hP1 := hsol.selfDualFieldStrength_eq x hx
  have dχ := hug.frame_isSmoothOn.differentiableAt hχ hx
  have da := hug.frame_isSmoothOn.differentiableAt hug.contDiffOn_potential hx
  have dA0 := hug.frame_isSmoothOn.differentiableAt hA0 hx
  simp only [selfDualFieldStrength] at hP0 hP1
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_add_cutoff_smul dA0 da dχ, map_add, map_smul]
  refine PiLp.ext fun b => ?_
  have h0 := hP0 b
  have h1 := hP1 b
  have ht := hT0 b
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, one_pow, one_smul] at h1 ht
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, h0, h1]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at h1 ⊢
  rw [ht] at h1 ⊢
  module

end CutoffSolutionResidualBounds
end MonopoleEquations
