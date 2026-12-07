import MonopoleEquations.WeightedAnalysis.HolonomyCentralizerLimitSubspace
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.RadialAndCylinderGauges.FrameChangeAction
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace HolonomyCentralizer
open PlanarFieldEquations ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

def mulBilinearCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := Classical.choose (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1
theorem mulBilinearCLM_apply (w w' : ModelFibreAlgebra) : mulBilinearCLM w w' = w.mul w' := Classical.choose_spec (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1 w w'

theorem modelFibreAlgebra_mul_assoc (a b c : ModelFibreAlgebra) : (a.mul b).mul c = a.mul (b.mul c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  simp only [FibreAlgebra.mul, hmk, mul_assoc]

theorem modelFibreAlgebra_one_mul (w : ModelFibreAlgebra) : (FibreAlgebra.mk 1 1 1 1 : ModelFibreAlgebra).mul w = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, heta, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  simp only [FibreAlgebra.mul, hmk, one_mul, heta]

theorem modelFibreAlgebra_mul_one (w : ModelFibreAlgebra) : w.mul (FibreAlgebra.mk 1 1 1 1 : ModelFibreAlgebra) = w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, heta, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  simp only [FibreAlgebra.mul, hmk, mul_one, heta]

theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> ext <;> simp [torusExp, quaternionExpJ]
  · fin_cases b <;> simp [torusExp]

theorem adjointAction_torusExp_torusVector (y : Fin 4 → ℝ) (θ : ℝ) : InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) (torusVector y) = torusVector y := by
  refine gaugeAlgebra_ext (fun a k => ?_) (fun b => adjointAction_apply_inr_of_norm_snd_eq_one (norm_torusExp_snd y θ) _ b)
  obtain ⟨h0, h1, h2⟩ := adjointAction_apply_inl_of_fst_eq_quaternionExpJ (torusExp_fst y θ) (torusVector y) a
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [h0]; simp [torusVector_apply_inl]
  · exact h1
  · rw [h2]; simp [torusVector_apply_inl]

theorem gaugeToFibreAlgebra_torusExp_commute_of_commute (y : Fin 4 → ℝ) (w : ModelFibreAlgebra)
    (hw : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector y)).mul w = w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector y))) (θ : ℝ) :
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)).mul w = w.mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  obtain ⟨h1, hmul, -, -, -, -, -, hjA⟩ := fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulBilinearCLM mulBilinearCLM_apply
  obtain ⟨-, -, -, -, -, -, -, -, -, htu, hadd, -, hder, -⟩ := frameChangeActionProperties_holds
  set J := bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector y)
  set U : ℝ → ModelFibreAlgebra := fun θ => bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ) with hUdef
  have hU : ∀ θ, HasDerivAt U (J.mul (U θ)) θ := by
    intro θ
    have h1 : HasFDerivAt bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)) (torusExp y θ) :=
      ((hsm.differentiable (by simp)).differentiableAt).hasFDerivAt
    have := h1.comp_hasDerivAt θ (hder y θ)
    rwa [(hjA (torusExp y θ) (htu y θ) (torusVector y)).2 1] at this
  have hV : ∀ θ, HasDerivAt (fun θ => U (-θ)) ((-1 : ℝ) • J.mul (U (-θ))) θ :=
    fun θ => (hU (-θ)).scomp θ (hasDerivAt_neg θ)
  have hJU : ∀ θ, (U θ).mul J = J.mul (U θ) := by
    intro θ; rw [(hjA _ (htu y θ) (torusVector y)).1, adjointAction_torusExp_torusVector]
  have hF : ∀ θ, HasDerivAt (fun θ => mulBilinearCLM (mulBilinearCLM (U θ) w) (U (-θ))) 0 θ := by
    intro θ
    have hw' : HasDerivAt (fun θ => mulBilinearCLM (U θ) w) (mulBilinearCLM (U θ) 0 + mulBilinearCLM (J.mul (U θ)) w) θ :=
      mulBilinearCLM.hasDerivAt_of_bilinear (fun _ => hU θ) (fun _ => hasDerivAt_const θ w)
    have := mulBilinearCLM.hasDerivAt_of_bilinear (fun _ => hw') (fun _ => hV θ)
    convert this using 1
    have e : ((U θ).mul w).mul (J.mul (U (-θ))) = ((J.mul (U θ)).mul w).mul (U (-θ)) := by
      rw [modelFibreAlgebra_mul_assoc, ← modelFibreAlgebra_mul_assoc w J, ← hw, modelFibreAlgebra_mul_assoc J w, ← modelFibreAlgebra_mul_assoc (U θ) J, hJU, modelFibreAlgebra_mul_assoc, ← modelFibreAlgebra_mul_assoc (U θ) w, ← modelFibreAlgebra_mul_assoc, ← modelFibreAlgebra_mul_assoc]
    simp only [map_zero, zero_add, map_smul, mulBilinearCLM_apply, e]
    rw [neg_one_smul, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun θ => (hF θ).differentiableAt) (fun θ => (hF θ).deriv) θ 0
  simp only [neg_zero, mulBilinearCLM_apply, hUdef, torusExp_zero, h1, modelFibreAlgebra_one_mul, modelFibreAlgebra_mul_one] at hc
  have hVU : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y (-θ))).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)) = FibreAlgebra.mk 1 1 1 1 := by
    rw [← hmul, ← hadd, neg_add_cancel, torusExp_zero, h1]
  calc (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)).mul w
      = ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)).mul w).mul ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y (-θ))).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ))) := by
        rw [hVU, modelFibreAlgebra_mul_one]
    _ = w.mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)) := by rw [← modelFibreAlgebra_mul_assoc, hc]

end HolonomyCentralizer
end MonopoleEquations
