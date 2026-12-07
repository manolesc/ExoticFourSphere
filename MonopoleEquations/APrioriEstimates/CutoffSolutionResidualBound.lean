import MonopoleEquations.APrioriEstimates.CutoffSolutionResidual
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace CutoffSolutionResidualBounds

theorem norm_toLp_sub_smul_le (w w' : SelfDualTensor ℝ) (ξ : RankTwoGaugeAlgebra) :
    ‖(WithLp.toLp 2 fun b => (w b - w' b) • ξ : SelfDualTensor RankTwoGaugeAlgebra)‖ ≤ 3 * ‖ξ‖ * ‖w - w'‖ := by
  refine (norm_piLp_two_le_sum_norm _).trans ?_
  have h : ∀ b : Fin 3, ‖(WithLp.toLp 2 fun b => (w b - w' b) • ξ : SelfDualTensor RankTwoGaugeAlgebra) b‖ ≤ ‖ξ‖ * ‖w - w'‖ := by
    intro b
    have hb := PiLp.norm_apply_le (w - w') b
    rw [PiLp.sub_apply] at hb
    simp only [PiLp.toLp_apply, norm_smul]
    rw [mul_comm]; gcongr
  calc _ ≤ ∑ _b : Fin 3, ‖ξ‖ * ‖w - w'‖ := Finset.sum_le_sum fun b _ => h b
    _ = 3 * ‖ξ‖ * ‖w - w'‖ := by simp; ring

def momentMapNormConst : ℝ := ∑ b : Fin 3, ‖(InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖ * ‖(bifundamentalDoubletFirstRep.polarizedMomentMap b : RepresentationSpace →L[ℝ] RepresentationSpace →L[ℝ] RankTwoGaugeAlgebra)‖

theorem momentMapNormConst_nonneg : 0 ≤ momentMapNormConst := by unfold momentMapNormConst; positivity

theorem norm_scaledMomentMap_le (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v‖ ≤ momentMapNormConst * ‖v‖ ^ 2 := by
  refine (norm_piLp_two_le_sum_norm _).trans ?_
  unfold momentMapNormConst; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
  calc _ ≤ ‖(InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b v v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖ * (‖(bifundamentalDoubletFirstRep.polarizedMomentMap b : RepresentationSpace →L[ℝ] RepresentationSpace →L[ℝ] RankTwoGaugeAlgebra)‖ * ‖v‖ * ‖v‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
    _ = _ := by ring

theorem norm_covectorWedge_le (c : RealFourSpace) (a : CotangentTensor RankTwoGaugeAlgebra) : ‖covectorWedge c a‖ ≤ 32 * ‖c‖ * ‖a‖ := by
  have h : ∀ i j, ‖covectorWedge c a i j‖ ≤ 2 * (‖c‖ * ‖a‖) := by
    intro i j
    simp only [covectorWedge, PiLp.toLp_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_apply_le_norm c i; have := abs_apply_le_norm c j
    have := norm_piLp_two_apply_le a i; have := norm_piLp_two_apply_le a j
    have := norm_nonneg a
    have : |c i| * ‖a j‖ ≤ ‖c‖ * ‖a‖ := by gcongr
    have : |c j| * ‖a i‖ ≤ ‖c‖ * ‖a‖ := by gcongr
    linarith
  calc ‖covectorWedge c a‖ ≤ ∑ i, ‖covectorWedge c a i‖ := norm_piLp_two_le_sum_norm _
    _ ≤ ∑ i, ∑ j, ‖covectorWedge c a i j‖ := Finset.sum_le_sum fun i _ => norm_piLp_two_le_sum_norm _
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 2 * (‖c‖ * ‖a‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 32 * ‖c‖ * ‖a‖ := by simp; ring

theorem norm_bracketWedge_le (a : CotangentTensor RankTwoGaugeAlgebra) : ‖bracketWedge a‖ ≤ 16 * ‖(InfinitesimalGaugeAlgebra.bracket : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖ * ‖a‖ ^ 2 := by
  set R := ‖(InfinitesimalGaugeAlgebra.bracket : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖
  have h : ∀ i j, ‖bracketWedge a i j‖ ≤ R * ‖a‖ ^ 2 := by
    intro i j
    simp only [bracketWedge, PiLp.toLp_apply]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have := norm_piLp_two_apply_le a i; have := norm_piLp_two_apply_le a j
    rw [sq, ← mul_assoc]; gcongr
  calc ‖bracketWedge a‖ ≤ ∑ i, ‖bracketWedge a i‖ := norm_piLp_two_le_sum_norm _
    _ ≤ ∑ i, ∑ j, ‖bracketWedge a i j‖ := Finset.sum_le_sum fun i _ => norm_piLp_two_le_sum_norm _
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, R * ‖a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 16 * R * ‖a‖ ^ 2 := by simp; ring

def curvatureBoundConst : ℝ := 3 * ‖diagonalImagUnit‖ + momentMapNormConst + 32 * ‖selfDualComponents RankTwoGaugeAlgebra‖ + 16 * ‖selfDualComponents RankTwoGaugeAlgebra‖ * ‖(InfinitesimalGaugeAlgebra.bracket : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖

theorem curvatureBoundConst_nonneg : 0 ≤ curvatureBoundConst := by unfold curvatureBoundConst; have := momentMapNormConst_nonneg; positivity

theorem norm_selfDualResidual_le (w w' : SelfDualTensor ℝ) (s : ℝ) (hs : |s| ≤ 1) (c : RealFourSpace) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    ‖(WithLp.toLp 2 fun b => (w b - w' b) • diagonalImagUnit : SelfDualTensor RankTwoGaugeAlgebra) + s • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v + selfDualComponents _ (covectorWedge c a) +
      (-s) • selfDualComponents _ (bracketWedge a)‖ ≤ curvatureBoundConst * (‖w - w'‖ + ‖c‖ * ‖a‖ + ‖a‖ ^ 2 + ‖v‖ ^ 2) := by
  set S := ‖selfDualComponents RankTwoGaugeAlgebra‖
  set R := ‖(InfinitesimalGaugeAlgebra.bracket : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)‖
  have hS : 0 ≤ S := norm_nonneg _
  have hR : 0 ≤ R := norm_nonneg _
  have h1 := norm_toLp_sub_smul_le w w' diagonalImagUnit
  have h2 : ‖s • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v‖ ≤ momentMapNormConst * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * (momentMapNormConst * ‖v‖ ^ 2) := by
          gcongr
          exact norm_scaledMomentMap_le v
      _ = _ := one_mul _
  have h3 : ‖selfDualComponents _ (covectorWedge c a)‖ ≤ 32 * S * (‖c‖ * ‖a‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := norm_covectorWedge_le c a
    calc S * ‖covectorWedge c a‖ ≤ S * (32 * ‖c‖ * ‖a‖) := by gcongr
      _ = _ := by ring
  have h4 : ‖(-s) • selfDualComponents _ (bracketWedge a)‖ ≤ 16 * S * R * ‖a‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have := norm_bracketWedge_le a
    have h5 : ‖selfDualComponents _ (bracketWedge a)‖ ≤ S * (16 * R * ‖a‖ ^ 2) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    calc _ ≤ 1 * (S * (16 * R * ‖a‖ ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hCm := momentMapNormConst_nonneg
  have n1 := norm_nonneg (w - w'); have n2 := mul_nonneg (norm_nonneg c) (norm_nonneg a)
  have n3 := sq_nonneg ‖a‖; have n4 := sq_nonneg ‖v‖; have n0 := norm_nonneg diagonalImagUnit
  calc _ ≤ ‖(WithLp.toLp 2 fun b => (w b - w' b) • diagonalImagUnit : SelfDualTensor RankTwoGaugeAlgebra)‖ + ‖s • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v‖ +
        ‖selfDualComponents _ (covectorWedge c a)‖ + ‖(-s) • selfDualComponents _ (bracketWedge a)‖ := norm_add₄_le
    _ ≤ 3 * ‖diagonalImagUnit‖ * ‖w - w'‖ + momentMapNormConst * ‖v‖ ^ 2 + 32 * S * (‖c‖ * ‖a‖) + 16 * S * R * ‖a‖ ^ 2 := by
        gcongr
    _ ≤ curvatureBoundConst * (‖w - w'‖ + ‖c‖ * ‖a‖ + ‖a‖ ^ 2 + ‖v‖ ^ 2) := by
        unfold curvatureBoundConst
        nlinarith [mul_nonneg (mul_nonneg n0 n1) n0, mul_nonneg hCm n1, mul_nonneg hCm n2, mul_nonneg hCm n3,
          mul_nonneg n0 n2, mul_nonneg n0 n3, mul_nonneg n0 n4, mul_nonneg hS n1, mul_nonneg hS n3,
          mul_nonneg hS n4, mul_nonneg hS n2, mul_nonneg (mul_nonneg hS hR) n1, mul_nonneg (mul_nonneg hS hR) n2,
          mul_nonneg (mul_nonneg hS hR) n4, mul_nonneg hCm n4]

end CutoffSolutionResidualBounds
open CutoffSolutionResidualBounds

theorem cutoffInterpolationResidualBound_holds [Fact SeedAndUnitaryGaugeReduction] : CutoffInterpolationResidualBound := by
  refine ⟨1, one_pos, symbolActionBoundConst + curvatureBoundConst + 1, by have := symbolActionBoundConst_nonneg; have := curvatureBoundConst_nonneg; linarith, ?_⟩
  intro e U f a φ χ hsol hχ x hx _ h0 h1
  dsimp only
  have hs : |χ x * (χ x - 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hs' : |χ x - χ x ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hKD := symbolActionBoundConst_nonneg; have hKF := curvatureBoundConst_nonneg
  constructor
  · rw [principalSymbol_twistedCovariantDeriv_seed_add_smul hsol hχ hx]
    refine (norm_sum_symbol_le _ _ _ _ hs).trans ?_
    have : 0 ≤ (‖covariantDeriv e (0 : Connection ℝ) χ x‖ + ‖a x‖) * ‖φ x‖ := by positivity
    nlinarith
  · rw [curvatureResidual_seed_add_smul hsol hχ hx, show χ x ^ 2 - χ x = -(χ x - χ x ^ 2) by ring]
    refine (norm_selfDualResidual_le _ _ _ hs' _ _ _).trans ?_
    have : 0 ≤ ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ + ‖covariantDeriv e (0 : Connection ℝ) χ x‖ * ‖a x‖ + ‖a x‖ ^ 2 + ‖φ x‖ ^ 2 := by
      positivity
    nlinarith

instance instFactLocalResidualBound [Fact SeedAndUnitaryGaugeReduction] : Fact CutoffInterpolationResidualBound := ⟨cutoffInterpolationResidualBound_holds⟩

end MonopoleEquations
