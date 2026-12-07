import MonopoleEquations.WeightedAnalysis.TorusPathConjugationPeriodicity
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] (D : CouplingPath)

theorem isScaledDerivBounded_fibreAlgebraAngularTransport [Fact ScaleFunctionsProperties] {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport w) :=
  isScaledDerivBounded_zero_comp_arg (periodic_torusPathConj_of_mem D hw) (contDiff_torusPathConj_apply D w)
theorem isScaledDerivBounded_gaugeAlgebraAngularTransport [Fact ScaleFunctionsProperties] {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) : IsScaledDerivBounded 0 (D.gaugeAlgebraAngularTransport ξ) :=
  isScaledDerivBounded_zero_comp_arg (periodic_adjointAction_torusExp_of_mem D hξ) (contDiff_adjointAction_torusExp_apply D ξ)
theorem fibreAlgebraAngularTransport_eq_negationSymmetry {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) : D.fibreAlgebraAngularTransport w z = fibreNegationSymmetry (D.fibreAlgebraAngularTransport w (-z)) := by
  have h := comp_arg_neg (F := fun θ => torusPathConj D.path.exponentsStart θ w) (periodic_torusPathConj_of_mem D hw) (z := z) hz
  show torusPathConj D.path.exponentsStart (Complex.arg z) w = fibreNegationSymmetry (torusPathConj D.path.exponentsStart (Complex.arg (-z)) w)
  rw [h, torusPathConj_add, fibreNegationSymmetry_torusPathConj, ((mem_fibreAlgebraLimitSubspace_iff D w).1 hw).1]
theorem gaugeAlgebraAngularTransport_eq_negationSymmetry {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) : D.gaugeAlgebraAngularTransport ξ z = gaugeNegationSymmetry (D.gaugeAlgebraAngularTransport ξ (-z)) := by
  have h := comp_arg_neg (F := fun θ => InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ) (periodic_adjointAction_torusExp_of_mem D hξ) (z := z) hz
  show InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart (Complex.arg z)) ξ = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart (Complex.arg (-z))) ξ)
  rw [h, torusExp_add, adjointAction_mul_apply, adjointAction_torusExp_pi_of_mem D hξ, gaugeNegationSymmetry_eq_adjointAction (InfinitesimalGaugeAlgebra.adjointAction _ _), ← adjointAction_mul_apply, ← torusExp_mul_imaginaryUnitGauge, adjointAction_mul_apply, ← gaugeNegationSymmetry_eq_adjointAction, gaugeNegationSymmetry_gaugeNegationSymmetry]
theorem fderiv_fibreAlgebraAngularTransport_self_eq_zero {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) : fderiv ℝ (D.fibreAlgebraAngularTransport w) z z = 0 :=
  fderiv_comp_arg_apply_self (periodic_torusPathConj_of_mem D hw) (contDiff_torusPathConj_apply D w) hz
theorem fderiv_gaugeAlgebraAngularTransport_self_eq_zero {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) : fderiv ℝ (D.gaugeAlgebraAngularTransport ξ) z z = 0 :=
  fderiv_comp_arg_apply_self (periodic_adjointAction_torusExp_of_mem D hξ) (contDiff_adjointAction_torusExp_apply D ξ) hz
theorem fibreAlgebraAngularTransport_polar_eq_fibreConj {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (r θ : ℝ) (hr : 0 < r) :
    D.fibreAlgebraAngularTransport w (r * Complex.exp (θ * Complex.I)) = fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart θ)) w :=
  comp_arg_ofReal_mul_exp_mul_I (periodic_torusPathConj_of_mem D hw) hr θ
theorem gaugeAlgebraAngularTransport_polar_eq_adjointAction {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) (r θ : ℝ) (hr : 0 < r) :
    D.gaugeAlgebraAngularTransport ξ (r * Complex.exp (θ * Complex.I)) = InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ :=
  comp_arg_ofReal_mul_exp_mul_I (periodic_adjointAction_torusExp_of_mem D hξ) hr θ
theorem fderiv_fibreAlgebraAngularTransport_I_mul_eq_commutator [Fact HolonomyCentraliserProperties] (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) (s : ℝ) :
    fderiv ℝ (D.fibreAlgebraAngularTransport w) z (Complex.I * z) = fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))) (D.fibreAlgebraAngularTransport w z) := by
  have hc : ∀ θ, torusPathConj (D.path.exponentsAt s) θ w = torusPathConj D.path.exponentsStart θ w := fun θ => ((Fact.out : HolonomyCentraliserProperties) D hD s).2.2.2.2.2 w hw θ
  have h := hasDerivAt_torusPathConj (D.path.exponentsAt s) (Complex.arg z) w
  simp only [hc] at h
  exact fderiv_comp_arg_apply_I_mul (periodic_torusPathConj_of_mem D hw) (contDiff_torusPathConj_apply D w) hz h
theorem fderiv_gaugeAlgebraAngularTransport_I_mul_eq_bracket [Fact HolonomyCentraliserProperties] (hD : D.IsAdmissible) {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) (s : ℝ) :
    fderiv ℝ (D.gaugeAlgebraAngularTransport ξ) z (Complex.I * z) = InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)) (D.gaugeAlgebraAngularTransport ξ z) := by
  have hc : ∀ θ, InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) θ) ξ = InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ :=
    fun θ => ((Fact.out : HolonomyCentraliserProperties) D hD s).2.2.2.2.1 ξ hξ θ
  have h := hasDerivAt_adjointAction_torusExp (D.path.exponentsAt s) (Complex.arg z) ξ
  simp only [hc] at h
  exact fderiv_comp_arg_apply_I_mul (periodic_adjointAction_torusExp_of_mem D hξ) (contDiff_adjointAction_torusExp_apply D ξ) hz h

theorem fibreAlgebraAngularTransport_mul (w w' : ModelFibreAlgebra) (z : ℂ) : D.fibreAlgebraAngularTransport (w.mul w') z = (D.fibreAlgebraAngularTransport w z).mul (D.fibreAlgebraAngularTransport w' z) := torusPathConj_mul _ _ _ _
theorem fibreAlgebraAngularTransport_star (w : ModelFibreAlgebra) (z : ℂ) : D.fibreAlgebraAngularTransport w.star z = (D.fibreAlgebraAngularTransport w z).star := torusPathConj_star _ _ _
theorem fibreAlgebraAngularTransport_fibreOne (z : ℂ) : D.fibreAlgebraAngularTransport fibreOne z = fibreOne := torusPathConj_fibreOne _ _
theorem fibreAlgebraAngularTransport_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) (z : ℂ) : D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (D.gaugeAlgebraAngularTransport ξ z) := torusPathConj_infinitesimalToFibreAlgebra _ _ _
theorem gaugeAlgebraAngularTransport_ofGaugeAlgebra_gaugePart (w : ModelFibreAlgebra) (z : ℂ) : D.gaugeAlgebraAngularTransport (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (D.fibreAlgebraAngularTransport w z).gaugePart := by
  show InfinitesimalGaugeAlgebra.adjointAction _ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (torusPathConj D.path.exponentsStart (Complex.arg z) w).gaugePart
  rw [gaugePart_torusPathConj, ofGaugeAlgebra_mul_mul_star]
theorem gaugeAlgebraAngularTransport_adjointPart (w : ModelFibreAlgebra) (ξ : GaugeAlgebra) (z : ℂ) : D.gaugeAlgebraAngularTransport (w.adjointPart ξ) z = (D.fibreAlgebraAngularTransport w z).adjointPart (D.gaugeAlgebraAngularTransport ξ z) := by
  show InfinitesimalGaugeAlgebra.adjointAction _ (w.adjointPart ξ) = (torusPathConj D.path.exponentsStart (Complex.arg z) w).adjointPart (InfinitesimalGaugeAlgebra.adjointAction _ ξ)
  rw [adjointPart_torusPathConj]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← adjointAction_mul_apply (star _), Unitary.star_mul_self_of_mem (torusExp_mem_unitary _ _), InfinitesimalGaugeAlgebra.adjointAction_one]
  rfl
theorem norm_gaugeAlgebraAngularTransport (ξ : GaugeAlgebra) (z : ℂ) : ‖D.gaugeAlgebraAngularTransport ξ z‖ = ‖ξ‖ := InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (torusExp_mem_unitary _ _) ξ
theorem exists_norm_fibreAlgebraAngularTransport_le_and_le : ∃ C, ∀ w z, ‖D.fibreAlgebraAngularTransport w z‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖D.fibreAlgebraAngularTransport w z‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    (continuous_torusPathConj D.path.exponentsStart).continuousOn
  refine ⟨max M 0, fun w z => ?_⟩
  have hθ : Complex.arg z ∈ Set.Icc (-Real.pi) Real.pi := ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hθ' : -Complex.arg z ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  constructor
  · show ‖torusPathConj D.path.exponentsStart (Complex.arg z) w‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM _ hθ).trans (le_max_left _ _)) (norm_nonneg _))
  · have e : w = torusPathConj D.path.exponentsStart (-Complex.arg z) (torusPathConj D.path.exponentsStart (Complex.arg z) w) := by
      rw [← torusPathConj_add, neg_add_cancel, torusPathConj_zero]
    show ‖w‖ ≤ max M 0 * ‖torusPathConj D.path.exponentsStart (Complex.arg z) w‖
    conv_lhs => rw [e]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM _ hθ').trans (le_max_left _ _)) (norm_nonneg _))
end
end TorusPathConjugation
end MonopoleEquations
