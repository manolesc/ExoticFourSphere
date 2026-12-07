import MonopoleEquations.WeightedAnalysis.GaugeEquivarianceCongruence
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem negativePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).negativePart = bifundamentalDoubletFirstRep.groupAction g :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ |>.2.2.2

section
variable (hF : FieldComponentProperties) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
include hF hg
theorem fieldSymmetryAction_apply_fst (u : FieldSpace) (i : Fin 4) : (fieldSymmetryAction (1, 1, g) u).fst i = InfinitesimalGaugeAlgebra.adjointAction g (u.fst i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hρX, -, htup⟩ := hF
  rw [← (htup g hg).1 u, hρX, mkField_fst, adjointPart_gaugeToFibreAlgebra]
theorem fieldSymmetryAction_apply_snd (u : FieldSpace) : (fieldSymmetryAction (1, 1, g) u).snd = bifundamentalDoubletFirstRep.groupAction g u.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hρX, -, htup⟩ := hF
  rw [← (htup g hg).1 u, hρX, mkField_snd, positivePart_gaugeToFibreAlgebra]
theorem equationSymmetryAction_apply_fst (y : EquationSpace) (k : Fin 3) : (equationSymmetryAction (1, 1, g) y).fst k = InfinitesimalGaugeAlgebra.adjointAction g (y.fst k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hρY, htup⟩ := hF
  rw [← (htup g hg).2 y, (hρY _ y).1, adjointPart_gaugeToFibreAlgebra]
theorem equationSymmetryAction_apply_snd (y : EquationSpace) : (equationSymmetryAction (1, 1, g) y).snd = bifundamentalDoubletFirstRep.groupAction g y.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hρY, htup⟩ := hF
  rw [← (htup g hg).2 y, (hρY _ y).2, negativePart_gaugeToFibreAlgebra]
theorem actOnEquation_gaugeToFibreAlgebra (y : EquationSpace) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y = equationSymmetryAction (1, 1, g) y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, htup⟩ := hF
  exact (htup g hg).2 y

theorem equationNormalization_equationSymmetryAction (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) :
    D.equationNormalization s z (equationSymmetryAction (1, 1, g) y) = equationSymmetryAction (1, 1, g) (D.equationNormalization s z y) := by
  refine equationSpace_ext (fun k => ?_) ?_
  · rw [equationSymmetryAction_apply_fst hF hg]
    fin_cases k <;>
      simp [CouplingPath.equationNormalization, equationDiagonal, equationCouplingScale, equationSymmetryAction_apply_fst hF hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  · rw [equationSymmetryAction_apply_snd hF hg]
    simp [CouplingPath.equationNormalization, equationDiagonal, equationCouplingScale, equationSymmetryAction_apply_snd hF hg]
end

theorem gaugeNormalization_adjointAction (D : CouplingPath) (s : ℝ) (z : ℂ) (g : GaugeAmbientAlgebra 2 2) (ξ : GaugeAlgebra) :
    D.gaugeNormalization s z (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction g (D.gaugeNormalization s z ξ) := by
  simp [CouplingPath.gaugeNormalization, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

end MonopoleEquations.FieldEquationGaugeEquivariance

namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
variable {m : WarpedMetric} {U : Set ℂ}

theorem fderiv_adjointAction_comp {G : ℂ → GaugeAmbientAlgebra 2 2} {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (hGu : G z ∈ unitary (GaugeAmbientAlgebra 2 2)) (hξ : DifferentiableAt ℝ ξ z) (v : ℂ)
    (hX : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z))) = fderiv ℝ G z v * star (G z)) :
    fderiv ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y) (ξ y)) z v =
      InfinitesimalGaugeAlgebra.adjointAction (G z) (fderiv ℝ ξ z v) + InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z))) (InfinitesimalGaugeAlgebra.adjointAction (G z) (ξ z)) := by
  have hAd : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y)) z :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (G z)).comp z hG
  rw [fderiv_clm_apply hAd hξ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  congr 1
  have hc : fderiv ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y)) z = (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (G z)).comp (fderiv ℝ G z) :=
    fderiv_comp (g := InfinitesimalGaugeAlgebra.adjointAction) z (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (G z)) hG
  have hv : fderiv ℝ G z v = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z))) * G z := by
    rw [hX, mul_assoc, Unitary.star_mul_self_of_mem hGu, mul_one]
  set X := InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ G z v * star (G z)) with hXd
  rw [hc, ContinuousLinearMap.comp_apply, hv, InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul]
  rfl

theorem infinitesimalGaugeAction_gaugeAction (hG : GaugeActionCoordFormulas) (hL : LinearizationCoordFormulas) (hF : FieldComponentProperties) (hm : m.IsSmoothPositiveOn U) {G : ℂ → GaugeAmbientAlgebra 2 2}
    (hGU : IsSmoothUnitaryGauge U G) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ U)
    (hξ : DifferentiableAt ℝ ξ z) :
    planarInfinitesimalGaugeAction m (planarGaugeAction m G c) (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y) (ξ y)) z = fieldSymmetryAction (1, 1, G z) (planarInfinitesimalGaugeAction m c ξ z) := by
  have hU : IsOpen U := hm.isOpen
  obtain ⟨hsm, -, -, h⟩ := hG m U hm G hGU c hc
  obtain ⟨hAt, hAh, h1, h3, hph, -, hXt, hXh, -⟩ := h z hz
  have hGz : DifferentiableAt ℝ G z := differentiableAt_of_contDiffOn_of_isOpen hU hGU.contDiffOn hz
  have hGu : G z ∈ unitary (GaugeAmbientAlgebra 2 2) := hGU.mem_unitary z hz
  have hcz : DifferentiableAt ℝ c z := differentiableAt_of_contDiffOn_of_isOpen hU hc hz
  have hc'z : DifferentiableAt ℝ (planarGaugeAction m G c) z := differentiableAt_of_contDiffOn_of_isOpen hU hsm hz
  have hAξ : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y) (ξ y)) z :=
    ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (G z)).comp z hGz).clm_apply hξ
  have kt : derivAlongReal (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y) (ξ y)) z =
      InfinitesimalGaugeAlgebra.adjointAction (G z) (derivAlongReal ξ z) + InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal G z * star (G z))) (InfinitesimalGaugeAlgebra.adjointAction (G z) (ξ z)) :=
    fderiv_adjointAction_comp hGz hGu hξ 1 hXt
  have kh : derivAlongImag (fun y => InfinitesimalGaugeAlgebra.adjointAction (G y) (ξ y)) z =
      InfinitesimalGaugeAlgebra.adjointAction (G z) (derivAlongImag ξ z) + InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag G z * star (G z))) (InfinitesimalGaugeAlgebra.adjointAction (G z) (ξ z)) :=
    fderiv_adjointAction_comp hGz hGu hξ Complex.I hXh
  rw [(hL m U hm (fun _ => 1) (planarGaugeAction m G c) 0 z hz hc'z (differentiableAt_const 0)).2.2.2.2.2.2.2 _ hAξ,
    (hL m U hm (fun _ => 1) c 0 z hz hcz (differentiableAt_const 0)).2.2.2.2.2.2.2 ξ hξ]
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [fieldSymmetryAction_apply_fst hF hGu]
    fin_cases i
    · simp only [adjointCovDerivRe, kt, hAt, map_sub, ContinuousLinearMap.sub_apply', map_add, map_neg, map_smul,
        InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
      simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
    · simp only [h1, map_neg, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
      simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
    · simp only [adjointCovDerivIm, kh, hAh, map_sub, ContinuousLinearMap.sub_apply', map_add, map_neg, map_smul,
        InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
      simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
    · simp only [h3, map_neg, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
      simp [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hGu]
  · rw [fieldSymmetryAction_apply_snd hF hGu]
    simp only [hph]
    have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T (spinorField c z)) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hGu (ξ z))
    simp only [ContinuousLinearMap.mul_apply] at this
    simpa using this.symm

theorem isEquivariant_zero : (0 : BoundedPolynomialMap).IsEquivariant := by
  intro g _
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

end MonopoleEquations.FieldEquationGaugeEquivariance
