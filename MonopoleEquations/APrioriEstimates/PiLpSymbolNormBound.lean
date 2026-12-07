import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace CutoffSolutionResidualBounds

theorem norm_piLp_two_le_sum_norm {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : PiLp 2 (fun _ : ι => W)) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem norm_piLp_two_apply_le {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : PiLp 2 (fun _ : ι => W)) (i : ι) : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

theorem abs_apply_le_norm (c : RealFourSpace) (i : Fin 4) : |c i| ≤ ‖c‖ := by
  have := PiLp.norm_apply_le c i
  simpa [Real.norm_eq_abs] using this

def symbolActionBoundConst : ℝ := (∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * (1 + ‖(bifundamentalDoubletFirstRep.infinitesimalAction : RankTwoGaugeAlgebra →L[ℝ] RepresentationSpace →L[ℝ] RepresentationSpace)‖)

theorem symbolActionBoundConst_nonneg : 0 ≤ symbolActionBoundConst := by
  unfold symbolActionBoundConst; positivity

theorem norm_sum_symbol_le (c : RealFourSpace) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (s : ℝ) (hs : |s| ≤ 1) :
    ‖∑ i, bifundamentalDoubletFirstRep.symbol i (c i • v + s • bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)‖ ≤ symbolActionBoundConst * (‖c‖ + ‖a‖) * ‖v‖ := by
  set R := ‖(bifundamentalDoubletFirstRep.infinitesimalAction : RankTwoGaugeAlgebra →L[ℝ] RepresentationSpace →L[ℝ] RepresentationSpace)‖
  have hR : 0 ≤ R := norm_nonneg _
  have h1 : ∀ i, ‖bifundamentalDoubletFirstRep.symbol i (c i • v + s • bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)‖ ≤
      ‖bifundamentalDoubletFirstRep.symbol i‖ * ((1 + R) * (‖c‖ + ‖a‖) * ‖v‖) := by
    intro i
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hc := abs_apply_le_norm c i
    have ha := norm_piLp_two_apply_le a i
    have hρ : ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ R * ‖a i‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    calc ‖c i • v + s • bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ ≤ ‖c i • v‖ + ‖s • bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ := norm_add_le _ _
      _ = |c i| * ‖v‖ + |s| * ‖bifundamentalDoubletFirstRep.infinitesimalAction (a i) v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖c‖ * ‖v‖ + 1 * (R * ‖a‖ * ‖v‖) := by
          gcongr
          · exact hρ.trans (by gcongr)
      _ ≤ (1 + R) * (‖c‖ + ‖a‖) * ‖v‖ := by
          have := norm_nonneg c; have := norm_nonneg a; have := norm_nonneg v
          nlinarith [mul_nonneg hR (mul_nonneg (norm_nonneg c) (norm_nonneg v))]
  calc _ ≤ ∑ i, ‖bifundamentalDoubletFirstRep.symbol i (c i • v + s • bifundamentalDoubletFirstRep.infinitesimalAction (a i) v)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖ * ((1 + R) * (‖c‖ + ‖a‖) * ‖v‖) := Finset.sum_le_sum fun i _ => h1 i
    _ = symbolActionBoundConst * (‖c‖ + ‖a‖) * ‖v‖ := by rw [← Finset.sum_mul]; unfold symbolActionBoundConst; ring

end CutoffSolutionResidualBounds
end MonopoleEquations
