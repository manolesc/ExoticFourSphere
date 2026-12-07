import MonopoleEquations.APrioriEstimates.PulledBackOperatorTermTransition
import MonopoleEquations.APrioriEstimates.SelfDualCurvatureTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul SelfDualCurrentCovariance

theorem selfDualTensorMap_one_apply_eq_sum_conjImMatrix (p : ℍ) (w : SelfDualTensor ℝ) (a : Fin 3) :
    selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) w a = ∑ b, conjImMatrix p a b * w b := by
  simp [selfDualTensorMap, piLpCLM_apply, smul_eq_mul]

theorem tubeFunction_positiveAction_eq_adjointAction {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hn : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    [Fact FieldEquationTransitionCovariance] (hN : NormalizesImagI k.1) (v : RepresentationSpace) :
    n (bifundamentalDoubletFirstRep.positiveAction k v) = conjImMatrix k.1 0 0 • InfinitesimalGaugeAlgebra.adjointAction k.2.2 (n v) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨-, -, -, hp, -, hg, -⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hV hk
  rw [positiveAction_apply_eq_quaternionMul_act, hn.apply_quaternionMul _ hp hN, hn.apply_groupAction _ hg]

theorem perturbedCurvature_positiveAction_eq_selfDualTensorMap [Fact FieldEquationTransitionCovariance] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hn : OrbitTubularNeighborhood δ₀ n) {e e' : Frame}
    {f f' ρ ρ' lam lam' : RealFourSpace → ℝ} {x y : RealFourSpace} {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (hρ : ρ x = ρ' y) (hl : lam x = lam' y)
    (hcase : (NormalizesImagI k.1 ∧ quarterTwistSelfDualCurvature e f x = conjImMatrix k.1 0 0 • selfDualTensorMap k.1 (1 : ℝ →L[ℝ] ℝ) (quarterTwistSelfDualCurvature e' f' y)) ∨
      (ρ' y = 0 ∧ lam' y = 1)) (v : RepresentationSpace) (a : Fin 3) :
    curvatureEquationRhs n e f ρ lam a (x, bifundamentalDoubletFirstRep.positiveAction k v) =
      selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (WithLp.toLp 2 fun b => curvatureEquationRhs n e' f' ρ' lam' b (y, v)) a := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨-, -, -, hp, -, hg, -, htm⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hV hk
  rw [selfDualTensorMap_apply]
  simp only [curvatureEquationRhs, hρ, hl]
  rcases hcase with ⟨hN, hph⟩ | ⟨h0, h1⟩
  · obtain ⟨h01, h02, h00, h10, h20⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
    rw [tubeFunction_positiveAction_eq_adjointAction hn hk hN, htm, selfDualTensorMap_apply]
    simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    congr 1
    · rw [Finset.smul_sum]; simp only [smul_smul, mul_comm]
    · rw [← Finset.sum_smul]
      congr 1
      have hpa := congrArg (fun w : SelfDualTensor ℝ => w a) hph
      simp only [PiLp.smul_apply, smul_eq_mul, selfDualTensorMap_one_apply_eq_sum_conjImMatrix] at hpa
      rw [hpa]
      fin_cases a <;> simp [Fin.sum_univ_three, unitSelfDualI, h01, h02, h10, h20]
      · linear_combination (ρ' y) * conjImMatrix k.1 0 0 * quarterTwistSelfDualCurvature e' f' y 0 * h00
      · linear_combination (ρ' y) * (conjImMatrix k.1 1 1 * quarterTwistSelfDualCurvature e' f' y 1 + conjImMatrix k.1 1 2 * quarterTwistSelfDualCurvature e' f' y 2) * h00
      · linear_combination (ρ' y) * (conjImMatrix k.1 2 1 * quarterTwistSelfDualCurvature e' f' y 1 + conjImMatrix k.1 2 2 * quarterTwistSelfDualCurvature e' f' y 2) * h00
  · simp [h0, h1]
