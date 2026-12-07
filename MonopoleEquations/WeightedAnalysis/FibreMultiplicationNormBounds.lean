import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem norm_le_norm_fst_add_norm_snd (x : OrthogonalSum W W') : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have h1 := norm_nonneg x.fst
  have h2 := norm_nonneg x.snd
  have h3 := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - ‖x.fst‖ - ‖x.snd‖)]
theorem norm_fst_le_norm_sum (x : OrthogonalSum W W') : ‖x.fst‖ ≤ ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have h1 := norm_nonneg x.fst
  have h3 := norm_nonneg x
  nlinarith [sq_nonneg ‖x.snd‖]
theorem norm_snd_le_norm (x : OrthogonalSum W W') : ‖x.snd‖ ≤ ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have h1 := norm_nonneg x.snd
  have h3 := norm_nonneg x
  nlinarith [sq_nonneg ‖x.fst‖]
theorem norm_piLpFinFour_le_two_mul (x : PiLp 2 (fun _ : Fin 4 => W)) (B : ℝ) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ 2 * B := by
  have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => W) x
  rw [Fin.sum_univ_four] at hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have n0 := norm_nonneg (x 0)
  have n1 := norm_nonneg (x 1)
  have n2 := norm_nonneg (x 2)
  have n3 := norm_nonneg (x 3)
  have hx := norm_nonneg x
  have hB : 0 ≤ B := n0.trans h0
  nlinarith [mul_le_mul h0 h0 n0 hB, mul_le_mul h1 h1 n1 hB, mul_le_mul h2 h2 n2 hB, mul_le_mul h3 h3 n3 hB]
end

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
def mulCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).1.choose
theorem mulBilinear_apply (w w' : ModelFibreAlgebra) : mulCLM w w' = w.mul w' := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).1.choose_spec w w'
def positivePartCLM : ModelFibreAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.1.choose
theorem positivePartLinear_apply (w : ModelFibreAlgebra) : positivePartCLM w = w.positivePart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.1.choose_spec w
def infinitesimalToFibreAlgebraCLM : GaugeAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose
theorem infinitesimalToFibreAlgebraLinear_apply (ξ : GaugeAlgebra) : infinitesimalToFibreAlgebraCLM ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose_spec ξ

theorem exists_norm_rightMulField_le (a : GaugeFactor 2 2 → ℝ) : ∃ C, 0 ≤ C ∧ ∀ (w : ModelFibreAlgebra) (x : FieldSpace),
    ‖(WithLp.toLp 2 (WithLp.toLp 2 fun i => w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))), -w.positivePart x.snd) : FibreTensorSpace)‖ ≤
      C * (‖w‖ * ‖x‖) := by
  refine ⟨2 * (‖mulCLM‖ * (‖infinitesimalToFibreAlgebraCLM‖ * ‖InfinitesimalGaugeAlgebra.couplingScale a‖)) + ‖positivePartCLM‖, by positivity, fun w x => ?_⟩
  refine (norm_le_norm_fst_add_norm_snd _).trans ?_
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
  have hx1 : ‖x.fst‖ ≤ ‖x‖ := norm_fst_le_norm_sum x
  have hx2 : ‖x.snd‖ ≤ ‖x‖ := norm_snd_le_norm x
  have hw := norm_nonneg w
  have hxn := norm_nonneg x
  have h1 : ‖(WithLp.toLp 2 fun i => w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))) : CotangentTensor ModelFibreAlgebra)‖ ≤
      2 * ((‖mulCLM‖ * (‖infinitesimalToFibreAlgebraCLM‖ * ‖InfinitesimalGaugeAlgebra.couplingScale a‖)) * (‖w‖ * ‖x‖)) := by
    refine norm_piLpFinFour_le_two_mul _ _ fun i => ?_
    rw [PiLp.toLp_apply, ← mulBilinear_apply, ← infinitesimalToFibreAlgebraLinear_apply]
    have e1 := mulCLM.le_opNorm₂ w (infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i)))
    have e2 := infinitesimalToFibreAlgebraCLM.le_opNorm (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))
    have e3 := (InfinitesimalGaugeAlgebra.couplingScale a).le_opNorm (x.fst i)
    have e4 : ‖x.fst i‖ ≤ ‖x‖ := (PiLp.norm_apply_le _ i).trans hx1
    calc _ ≤ ‖mulCLM‖ * ‖w‖ * ‖infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))‖ := e1
      _ ≤ ‖mulCLM‖ * ‖w‖ * (‖infinitesimalToFibreAlgebraCLM‖ * (‖InfinitesimalGaugeAlgebra.couplingScale a‖ * ‖x‖)) := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left (e3.trans (mul_le_mul_of_nonneg_left e4 (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by ring
  have h2 : ‖w.positivePart x.snd‖ ≤ ‖positivePartCLM‖ * (‖w‖ * ‖x‖) := by
    rw [← positivePartLinear_apply]
    calc _ ≤ ‖positivePartCLM‖ * ‖w‖ * ‖x.snd‖ := positivePartCLM.le_opNorm₂ w x.snd
      _ ≤ ‖positivePartCLM‖ * ‖w‖ * ‖x‖ := by gcongr
      _ = _ := by ring
  nlinarith

theorem exists_norm_leftMulField_le (a : GaugeFactor 2 2 → ℝ) : ∃ C, 0 ≤ C ∧ ∀ (w : ModelFibreAlgebra) (x : FieldSpace) (c : ℝ),
    ‖(WithLp.toLp 2 (WithLp.toLp 2 fun i => (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))).mul w, -(c • x.snd)) : FibreTensorSpace)‖ ≤
      C * (‖w‖ * ‖x‖) + |c| * ‖x‖ := by
  refine ⟨2 * (‖mulCLM‖ * (‖infinitesimalToFibreAlgebraCLM‖ * ‖InfinitesimalGaugeAlgebra.couplingScale a‖)), by positivity, fun w x c => ?_⟩
  refine (norm_le_norm_fst_add_norm_snd _).trans ?_
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_smul, Real.norm_eq_abs]
  have hx1 : ‖x.fst‖ ≤ ‖x‖ := norm_fst_le_norm_sum x
  have hx2 : ‖x.snd‖ ≤ ‖x‖ := norm_snd_le_norm x
  have h1 : ‖(WithLp.toLp 2 fun i => (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))).mul w : CotangentTensor ModelFibreAlgebra)‖ ≤
      2 * ((‖mulCLM‖ * (‖infinitesimalToFibreAlgebraCLM‖ * ‖InfinitesimalGaugeAlgebra.couplingScale a‖)) * (‖w‖ * ‖x‖)) := by
    refine norm_piLpFinFour_le_two_mul _ _ fun i => ?_
    rw [PiLp.toLp_apply, ← mulBilinear_apply, ← infinitesimalToFibreAlgebraLinear_apply]
    have e1 := mulCLM.le_opNorm₂ (infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))) w
    have e2 := infinitesimalToFibreAlgebraCLM.le_opNorm (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))
    have e3 := (InfinitesimalGaugeAlgebra.couplingScale a).le_opNorm (x.fst i)
    have e4 : ‖x.fst i‖ ≤ ‖x‖ := (PiLp.norm_apply_le _ i).trans hx1
    calc _ ≤ ‖mulCLM‖ * ‖infinitesimalToFibreAlgebraCLM (InfinitesimalGaugeAlgebra.couplingScale a (x.fst i))‖ * ‖w‖ := e1
      _ ≤ ‖mulCLM‖ * (‖infinitesimalToFibreAlgebraCLM‖ * (‖InfinitesimalGaugeAlgebra.couplingScale a‖ * ‖x‖)) * ‖w‖ := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left (e3.trans (mul_le_mul_of_nonneg_left e4 (norm_nonneg _))) (norm_nonneg _))
      _ = _ := by ring
  have h2 : |c| * ‖x.snd‖ ≤ |c| * ‖x‖ := mul_le_mul_of_nonneg_left hx2 (abs_nonneg c)
  linarith

end MonopoleEquations.GaugeGroupL2Bounds
