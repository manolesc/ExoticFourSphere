import MonopoleEquations.WeightedAnalysis.FibreAlgebraLinearMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable [Fact FieldComponentProperties] [Fact FrameChangeActionProperties]
theorem fibreConj_apply (k w : ModelFibreAlgebra) : fibreConj k w = (k.mul w).mul k.star := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k w).1
theorem fibreCommutator_apply (k w : ModelFibreAlgebra) : fibreCommutator k w = k.mul w - w.mul k := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k w).2
theorem contDiff_fibreConj : ContDiff ℝ ∞ fibreConj := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fibreNegationSymmetry_mul (w w' : ModelFibreAlgebra) : fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w w').1
theorem fibreNegationSymmetry_star (w : ModelFibreAlgebra) : fibreNegationSymmetry w.star = (fibreNegationSymmetry w).star := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w w).2.1
theorem fibreNegationSymmetry_fibreNegationSymmetry (w : ModelFibreAlgebra) : fibreNegationSymmetry (fibreNegationSymmetry w) = w := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w w).2.2
theorem fibreNegationSymmetry_fibreOne : fibreNegationSymmetry fibreOne = fibreOne := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fibreNegationSymmetry_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : fibreNegationSymmetry (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (imaginaryUnitGauge * g * star imaginaryUnitGauge) := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g
theorem fibreNegationSymmetry_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ) := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ξ
theorem gaugePart_fibreNegationSymmetry (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).gaugePart = imaginaryUnitGauge * w.gaugePart * star imaginaryUnitGauge := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w).1
theorem ofGaugeAlgebra_gaugePart_fibreNegationSymmetry (w : ModelFibreAlgebra) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fibreNegationSymmetry w).gaugePart = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w).2.1
theorem adjointPart_fibreNegationSymmetry_apply (w : ModelFibreAlgebra) (ξ : GaugeAlgebra) : (fibreNegationSymmetry w).adjointPart (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (w.adjointPart ξ) := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w).2.2.2.2.1 ξ

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.1
theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.1 y θ
theorem torusExp_add (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.1 y θ θ'
theorem torusExp_mul_imaginaryUnitGauge (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ * imaginaryUnitGauge = imaginaryUnitGauge * torusExp y θ := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.1 y θ
theorem hasDerivAt_torusExp (y : Fin 4 → ℝ) (θ : ℝ) : HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.1 y θ
theorem continuous_torusExp (y : Fin 4 → ℝ) : Continuous (torusExp y) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_torusExp y θ).continuousAt
theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  have h := torusExp_add y 0 0
  rw [add_zero] at h
  have u := Unitary.star_mul_self_of_mem (torusExp_mem_unitary y 0)
  calc torusExp y 0 = (star (torusExp y 0) * torusExp y 0) * torusExp y 0 := by rw [u, one_mul]
    _ = star (torusExp y 0) * (torusExp y 0 * torusExp y 0) := mul_assoc _ _ _
    _ = 1 := by rw [← h, u]

theorem gaugeToFibreAlgebra_one : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (1 : GaugeAmbientAlgebra 2 2) = (fibreOne : ModelFibreAlgebra) := (fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).1
theorem gaugeToFibreAlgebra_mul (g h : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g * h) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra h) := (fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).2.1 g h
theorem gaugeToFibreAlgebra_star (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (star g) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).star := (fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).2.2.1 g
theorem gaugeToFibreAlgebra_mul_star_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).star = fibreOne ∧ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).star.mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) = fibreOne :=
  (fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).2.2.2.1 g hg
theorem gaugeToFibreAlgebra_mul_infinitesimalToFibreAlgebra {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) :=
  ((fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).2.2.2.2.2.2.2 g hg ξ).1
theorem fderiv_gaugeToFibreAlgebra {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    fderiv ℝ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra : GaugeAmbientAlgebra 2 2 → ModelFibreAlgebra) g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) :=
  ((fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulCLM mulCLM_apply).2.2.2.2.2.2.2 g hg ξ).2 0

def torusPathElement (y : Fin 4 → ℝ) (θ : ℝ) : ModelFibreAlgebra := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)
def torusPathConj (y : Fin 4 → ℝ) (θ : ℝ) : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := fibreConj (torusPathElement y θ)
theorem torusPathConj_apply (y : Fin 4 → ℝ) (θ : ℝ) (w : ModelFibreAlgebra) : torusPathConj y θ w = ((torusPathElement y θ).mul w).mul (torusPathElement y θ).star := fibreConj_apply _ _
theorem torusPathElement_add (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusPathElement y (θ + θ') = (torusPathElement y θ).mul (torusPathElement y θ') := by
  rw [torusPathElement, torusExp_add, gaugeToFibreAlgebra_mul]; rfl
theorem torusPathElement_zero (y : Fin 4 → ℝ) : torusPathElement y 0 = fibreOne := by rw [torusPathElement, torusExp_zero, gaugeToFibreAlgebra_one]
theorem torusPathElement_mul_star (y : Fin 4 → ℝ) (θ : ℝ) : (torusPathElement y θ).mul (torusPathElement y θ).star = fibreOne := (gaugeToFibreAlgebra_mul_star_of_mem_unitary (torusExp_mem_unitary y θ)).1
theorem star_mul_torusPathElement (y : Fin 4 → ℝ) (θ : ℝ) : (torusPathElement y θ).star.mul (torusPathElement y θ) = fibreOne := (gaugeToFibreAlgebra_mul_star_of_mem_unitary (torusExp_mem_unitary y θ)).2
theorem torusPathConj_add (y : Fin 4 → ℝ) (θ θ' : ℝ) (w : ModelFibreAlgebra) : torusPathConj y (θ + θ') w = torusPathConj y θ (torusPathConj y θ' w) := by
  simp only [torusPathConj_apply, torusPathElement_add, fibreAlgebra_star_mul, fibreAlgebra_mul_assoc]
theorem torusPathConj_zero (y : Fin 4 → ℝ) (w : ModelFibreAlgebra) : torusPathConj y 0 w = w := by
  rw [torusPathConj_apply, torusPathElement_zero, star_fibreOne, fibreOne_mul, mul_fibreOne]
theorem torusPathConj_mul (y : Fin 4 → ℝ) (θ : ℝ) (a b : ModelFibreAlgebra) : torusPathConj y θ (a.mul b) = (torusPathConj y θ a).mul (torusPathConj y θ b) := by
  simp only [torusPathConj_apply, fibreAlgebra_mul_assoc]
  rw [← fibreAlgebra_mul_assoc (torusPathElement y θ).star (torusPathElement y θ), star_mul_torusPathElement, fibreOne_mul]
theorem torusPathConj_star (y : Fin 4 → ℝ) (θ : ℝ) (a : ModelFibreAlgebra) : torusPathConj y θ a.star = (torusPathConj y θ a).star := by
  simp only [torusPathConj_apply, fibreAlgebra_star_mul, fibreAlgebra_star_star, fibreAlgebra_mul_assoc]
theorem torusPathConj_fibreOne (y : Fin 4 → ℝ) (θ : ℝ) : torusPathConj y θ fibreOne = fibreOne := by
  rw [torusPathConj_apply, mul_fibreOne, torusPathElement_mul_star]
theorem torusPathConj_infinitesimalToFibreAlgebra (y : Fin 4 → ℝ) (θ : ℝ) (ξ : GaugeAlgebra) : torusPathConj y θ (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) ξ) := by
  rw [torusPathConj_apply, torusPathElement, gaugeToFibreAlgebra_mul_infinitesimalToFibreAlgebra (torusExp_mem_unitary y θ), fibreAlgebra_mul_assoc, ← torusPathElement, torusPathElement_mul_star, mul_fibreOne]
theorem gaugePart_torusPathConj (y : Fin 4 → ℝ) (θ : ℝ) (w : ModelFibreAlgebra) : (torusPathConj y θ w).gaugePart = torusExp y θ * w.gaugePart * star (torusExp y θ) := by
  rw [torusPathConj_apply, gaugePart_mul, gaugePart_mul, gaugePart_star, torusPathElement, gaugePart_gaugeToFibreAlgebra]
theorem adjointPart_torusPathConj (y : Fin 4 → ℝ) (θ : ℝ) (w : ModelFibreAlgebra) :
    (torusPathConj y θ w).adjointPart = InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) * w.adjointPart * InfinitesimalGaugeAlgebra.adjointAction (star (torusExp y θ)) := by
  rw [torusPathConj_apply, adjointPart_mul, adjointPart_mul, torusPathElement, ← gaugeToFibreAlgebra_star, adjointPart_gaugeToFibreAlgebra, adjointPart_gaugeToFibreAlgebra]
theorem fibreNegationSymmetry_torusPathElement (y : Fin 4 → ℝ) (θ : ℝ) : fibreNegationSymmetry (torusPathElement y θ) = torusPathElement y θ := by
  rw [torusPathElement, fibreNegationSymmetry_gaugeToFibreAlgebra, ← torusExp_mul_imaginaryUnitGauge, mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]
theorem fibreNegationSymmetry_torusPathConj (y : Fin 4 → ℝ) (θ : ℝ) (w : ModelFibreAlgebra) : fibreNegationSymmetry (torusPathConj y θ w) = torusPathConj y θ (fibreNegationSymmetry w) := by
  rw [torusPathConj_apply, torusPathConj_apply, fibreNegationSymmetry_mul, fibreNegationSymmetry_mul, fibreNegationSymmetry_star, fibreNegationSymmetry_torusPathElement]
theorem gaugeNegationSymmetry_gaugeNegationSymmetry (ξ : GaugeAlgebra) : gaugeNegationSymmetry (gaugeNegationSymmetry ξ) = ξ := by
  have h := congrArg (fun w : ModelFibreAlgebra => InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) (fibreNegationSymmetry_fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ))
  simp only [ofGaugeAlgebra_gaugePart_fibreNegationSymmetry, gaugePart_infinitesimalToFibreAlgebra, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra] at h
  exact h

theorem hasDerivAt_torusPathElement (y : Fin 4 → ℝ) (θ : ℝ) :
    HasDerivAt (torusPathElement y) ((bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector y) : ModelFibreAlgebra).mul (torusPathElement y θ)) θ := by
  have h1 : HasFDerivAt (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra : GaugeAmbientAlgebra 2 2 → ModelFibreAlgebra) (fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp y θ)) (torusExp y θ) :=
    (contDiff_gaugeToFibreAlgebra.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt θ (hasDerivAt_torusExp y θ)
  rw [fderiv_gaugeToFibreAlgebra (torusExp_mem_unitary y θ)] at h2
  exact h2
theorem hasDerivAt_torusPathConj (y : Fin 4 → ℝ) (θ : ℝ) (w : ModelFibreAlgebra) :
    HasDerivAt (fun θ => torusPathConj y θ w) (fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector y)) (torusPathConj y θ w)) θ := by
  have hK := hasDerivAt_torusPathElement y θ
  have hA := (mulCLM.hasFDerivAt.comp_hasDerivAt θ hK).clm_apply (hasDerivAt_const θ w)
  have hB := starCLM.hasFDerivAt.comp_hasDerivAt θ hK
  have hF := (mulCLM.hasFDerivAt.comp_hasDerivAt θ hA).clm_apply hB
  have e : (fun θ => torusPathConj y θ w) = fun θ => mulCLM (mulCLM (torusPathElement y θ) w) (starCLM (torusPathElement y θ)) := by
    funext θ; rw [torusPathConj_apply, mulCLM_apply, mulCLM_apply, starCLM_apply]
  rw [e]
  refine hF.congr_deriv ?_
  simp only [Function.comp_apply, map_zero, add_zero, mulCLM_apply, starCLM_apply, fibreCommutator_apply, torusPathConj_apply, fibreAlgebra_star_mul, star_infinitesimalToFibreAlgebra,
    fibreAlgebra_mul_neg, fibreAlgebra_mul_assoc]
  abel
theorem hasDerivAt_adjointAction_torusExp (y : Fin 4 → ℝ) (θ : ℝ) (ξ : GaugeAlgebra) :
    HasDerivAt (fun θ => InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) ξ) (InfinitesimalGaugeAlgebra.bracket (torusVector y) (InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) ξ)) θ := by
  have h1 : HasFDerivAt (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra 2 2 → GaugeAlgebra →L[ℝ] GaugeAlgebra) (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ)) (torusExp y θ) :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.comp_hasDerivAt θ (hasDerivAt_torusExp y θ)).clm_apply (hasDerivAt_const θ ξ)
  rw [InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul] at h2
  simpa using h2
theorem continuous_torusPathConj (y : Fin 4 → ℝ) : Continuous (torusPathConj y) :=
  contDiff_fibreConj.continuous.comp (contDiff_gaugeToFibreAlgebra.continuous.comp (continuous_torusExp y))
end
end TorusPathConjugation
end MonopoleEquations
