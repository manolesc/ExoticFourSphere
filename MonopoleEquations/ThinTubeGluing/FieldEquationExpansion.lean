import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionSmoothness
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldEquationExpansion
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bracket_anticomm (a b : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket a b = -InfinitesimalGaugeAlgebra.bracket b a := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [← map_neg, neg_sub]

theorem norm_deformationOperator_sq (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    ‖deformationOperator e N c v x‖ ^ 2 = ‖balancedGaugeCondition e c v x‖ ^ 2 + ‖periodicLinearizedEquations e N c v x‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (deformationOperator e N c v x)
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (deformationOperator e N c v x).fst
  have h3 := WithLp.prod_norm_sq_eq_of_L2 (periodicLinearizedEquations e N c v x)
  rw [h1, h2, h3, ← add_assoc]
  rfl

theorem linearizedEquations_eq_sub_fderiv (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    periodicLinearizedEquations e N c v x = periodicLinearizedEquations e 0 c v x - fderiv ℝ (N x) (c x).snd (v x).snd := by
  simp [periodicLinearizedEquations]

theorem selfDualPart_antisymmetrize_bracket (a : CotangentTensor GaugeAlgebra) :
    (1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j))) =
      selfDualComponents _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j) : CotangentTensor (CotangentTensor GaugeAlgebra)) := by
  have : antisymmetrize GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j)) =
      (2 : ℝ) • (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j) : CotangentTensor (CotangentTensor GaugeAlgebra)) := by
    ext i j : 2
    simp only [antisymmetrize, piLpCLM_apply, ContinuousLinearMap.sub_apply, cotangentTensorEntry, ContinuousLinearMap.coe_comp',
      Function.comp_apply, piLpProj_apply, PiLp.smul_apply]
    rw [bracket_anticomm (a j) (a i)]; simp [two_smul]
  rw [this, map_smul, smul_smul]; norm_num

theorem toLp_fst_snd (u : FieldSpace) : (WithLp.toLp 2 (u.fst, u.snd) : FieldSpace) = u := rfl

theorem fieldEquations_add [Fact DeformationExpansion] (e : Frame) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) (hc : DifferentiableAt ℝ c x)
    (hv : DifferentiableAt ℝ v x) :
    periodicFieldEquations e (c + v) x = periodicFieldEquations e c x + periodicLinearizedEquations e 0 c v x + bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) := by
  have dA : ∀ w : RealFourSpace → FieldSpace, DifferentiableAt ℝ w x → DifferentiableAt ℝ (potentialPart w) x := fun w hw =>
    (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp x hw
  have dΦ : ∀ w : RealFourSpace → FieldSpace, DifferentiableAt ℝ w x → DifferentiableAt ℝ (spinorPart w) x := fun w hw =>
    (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp x hw
  have Q := (Fact.out : DeformationExpansion).equations_add_eq_linear_add_quadratic (P := bifundamentalDoubletFirstRep) firstRepCouplings (e := e) (x := x) MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
    (dA c hc) (dA v hv) (dΦ c hc) (dΦ v hv)
  have hA : potentialPart (c + v) = potentialPart c + potentialPart v := rfl
  have hΦ : spinorPart (c + v) = spinorPart c + spinorPart v := rfl
  have hv' : (fun y => (WithLp.toLp 2 (potentialPart v y, spinorPart v y) : FieldSpace)) = v := rfl
  rw [hv'] at Q
  obtain ⟨Q1, Q2⟩ := Q
  have h0 : fderiv ℝ (0 : MatterSpace → EquationSpace) = 0 := fderiv_const 0
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (potentialPart (c + v)) (spinorPart (c + v)) x = _
    rw [hA, hΦ, Q1]
    simp only [periodicLinearizedEquations, QuaternionicRepresentation.equationQuadraticPart, selfDualPart_antisymmetrize_bracket, Pi.zero_apply, periodicFieldEquations, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
    simp only [h0, Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]
    rfl
  · show bifundamentalDoubletFirstRep.chiralOperator e (potentialPart (c + v)) (spinorPart (c + v)) x = _
    rw [hA, hΦ, Q2]
    simp only [periodicLinearizedEquations, QuaternionicRepresentation.equationQuadraticPart, selfDualPart_antisymmetrize_bracket, Pi.zero_apply, periodicFieldEquations, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
    simp only [h0, Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]
    rfl

end FieldEquationExpansion
end MonopoleEquations
