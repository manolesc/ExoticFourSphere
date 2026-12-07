import MonopoleEquations.RadialAndCylinderGauges.InfinitesimalGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

def potentialFrameComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := (PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i).comp (orthogonalSumFst _ _)
theorem potentialFrameComponent_apply (i : Fin 4) (v : FieldSpace) : potentialFrameComponent i v = v.fst i := rfl
theorem orthogonalSumSnd_apply (v : FieldSpace) : orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace v = v.snd := rfl

section
variable {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace}
theorem contDiffOn_firstFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (firstFiberPotential c) U :=
  (potentialFrameComponent 1).contDiff.comp_contDiffOn hc
theorem contDiffOn_secondFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (secondFiberPotential c) U :=
  (potentialFrameComponent 3).contDiff.comp_contDiffOn hc
theorem contDiffOn_spinorField (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
theorem contDiffOn_potentialRe (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialRe m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul ((potentialFrameComponent 0).contDiff.comp_contDiffOn hc)
theorem contDiffOn_potentialIm (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialIm m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul ((potentialFrameComponent 2).contDiff.comp_contDiffOn hc)
end

theorem contDiffOn_bracket {A B : ℂ → GaugeAlgebra} (hA : ContDiffOn ℝ ∞ A puncturedPlane) (hB : ContDiffOn ℝ ∞ B puncturedPlane) :
    ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.bracket (A z) (B z)) puncturedPlane :=
  (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hA).clm_apply hB

theorem contDiffOn_infinitesimalGaugeAction {m : WarpedMetric} (hm : m.IsSmoothPositiveOn puncturedPlane) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra} (hc : ContDiffOn ℝ ∞ c puncturedPlane)
    (hξ : ContDiffOn ℝ ∞ ξ puncturedPlane) : ContDiffOn ℝ ∞ (infinitesimalGaugeAction m c ξ) puncturedPlane := by
  have hDt : ContDiffOn ℝ ∞ (adjointCovDerivRe m c ξ) puncturedPlane := (contDiffOn_derivAlongReal hξ).add (contDiffOn_bracket (contDiffOn_potentialRe hm hc) hξ)
  have hDh : ContDiffOn ℝ ∞ (adjointCovDerivIm m c ξ) puncturedPlane := (contDiffOn_derivAlongImag hξ).add (contDiffOn_bracket (contDiffOn_potentialIm hm hc) hξ)
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp (-m.logConformalFactor z)) puncturedPlane :=
    (Real.contDiff_exp.comp contDiff_neg).comp_contDiffOn hm.contDiffOn_logConformalFactor
  refine (((he.smul ((insertTComponent.contDiff.comp_contDiffOn hDt.neg).add (insertHComponent.contDiff.comp_contDiffOn hDh.neg))).add
    (insertFirstFiberComponent.contDiff.comp_contDiffOn (contDiffOn_bracket (contDiffOn_firstFiberPotential hc) hξ).neg)).add
    (insertSecondFiberComponent.contDiff.comp_contDiffOn (contDiffOn_bracket (contDiffOn_secondFiberPotential hc) hξ).neg)).add
    (insertSpinorComponent.contDiff.comp_contDiffOn ((infinitesimalRepresentation.contDiff.comp_contDiffOn hξ).clm_apply (contDiffOn_spinorField hc)))

theorem weightedVariation_congr [Fact WeightedVariationCharacterization] [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {v w : ℂ → FieldSpace} (hv : WeightedVariation τ v) (h : ∀ z ∈ puncturedPlane, v z = w z) : WeightedVariation τ w := by
  rw [weightedVariation_iff hτ] at hv ⊢
  obtain ⟨hsm, heq, ⟨ρ, hρ, h0, h2, h1, h3, hp⟩, hfar⟩ := hv
  have hp' : ∀ z ∈ puncturedDisc (2 * ρ), z ∈ puncturedPlane := fun z hz => hz.2
  refine ⟨hsm.congr fun z hz => (h z hz).symm, fun z hz => ?_, ⟨ρ, hρ, ?_, ?_, ?_, ?_, ?_⟩,
    allDerivsWeightedL2AwayFromOrigin_congr hsm hfar h⟩
  · rw [← h z hz, ← h _ (neg_mem_puncturedPlane hz)]; exact heq z hz
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc hρ h0 fun z hz => by simp only [potentialRe]; rw [h z (hp' z hz)]
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc hρ h2 fun z hz => by simp only [potentialIm]; rw [h z (hp' z hz)]
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc hρ h1 fun z hz => by simp only [firstFiberPotential]; rw [h z (hp' z hz)]
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc hρ h3 fun z hz => by simp only [secondFiberPotential]; rw [h z (hp' z hz)]
  · exact scaledDerivBigONearOrigin_congr_puncturedDisc hρ hp fun z hz => by simp only [spinorField]; rw [h z (hp' z hz)]

theorem infinitesimalGaugeAction_eq_fieldSymmetryAction_neg [Fact FrameChangeActionProperties] (τ : ℝ) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra} (hξsm : ContDiffOn ℝ ∞ ξ puncturedPlane)
    (hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (hξeq : ∀ z ∈ puncturedPlane, ξ z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (ξ (-z))) {z : ℂ}
    (hz : z ∈ puncturedPlane) : infinitesimalGaugeAction (warpedMetric τ) c ξ z = fieldSymmetryAction negationLift (infinitesimalGaugeAction (warpedMetric τ) c ξ (-z)) := by
  obtain ⟨r0, r2, r1, r3, r4⟩ := components_of_eq_fieldSymmetryAction_neg τ (hceq z hz)
  obtain ⟨d0, d2⟩ := derivAlong_eq_neg_map_neg_of_eq_map_neg (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) hξsm (fun z hz => hξeq z hz) hz
  obtain ⟨c0, c2, c1, c3, c4⟩ := components_fieldSymmetryAction_comp_neg τ (infinitesimalGaugeAction (warpedMetric τ) c ξ) z
  have hx := hξeq z hz
  refine apply_eq_of_potentials_eq_of_spinorField_eq (warpedMetric τ) (infinitesimalGaugeAction (warpedMetric τ) c ξ) (fun z => fieldSymmetryAction negationLift (infinitesimalGaugeAction (warpedMetric τ) c ξ (-z))) z ?_ ?_ ?_ ?_ ?_
  · rw [c0, potentialRe_infinitesimalGaugeAction, potentialRe_infinitesimalGaugeAction]
    simp only [adjointCovDerivRe, d0, r0, hx, map_neg, map_add, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary, ContinuousLinearMap.neg_apply, neg_neg]
    abel
  · rw [c2, potentialIm_infinitesimalGaugeAction, potentialIm_infinitesimalGaugeAction]
    simp only [adjointCovDerivIm, d2, r2, hx, map_neg, map_add, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary, ContinuousLinearMap.neg_apply, neg_neg]
    abel
  · rw [c1, firstFiberPotential_infinitesimalGaugeAction, firstFiberPotential_infinitesimalGaugeAction, r1, hx, map_neg, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary]
  · rw [c3, secondFiberPotential_infinitesimalGaugeAction, secondFiberPotential_infinitesimalGaugeAction, r3, hx, map_neg, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary]
  · rw [c4, spinorField_infinitesimalGaugeAction, spinorField_infinitesimalGaugeAction, r4, hx, gaugeAction_adjointAction_positiveAction]

end FieldGaugeAction
end MonopoleEquations
