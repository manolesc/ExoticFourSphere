import MonopoleEquations.WeightedAnalysis.DirectionalDerivativeSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalGaugeActionComponents
open PlanarFieldEquations ModelDeformationComplex

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem exp_mul_exp_neg (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

section
variable [Fact LinearizationCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra}
  (hc : ContDiffOn ℝ ∞ c U) (hξ : ContDiffOn ℝ ∞ ξ U)
include hm hc hξ

theorem infinitesimalGaugeAction_eq {y : ℂ} (hy : y ∈ U) : planarInfinitesimalGaugeAction m c ξ y = WithLp.toLp 2 (WithLp.toLp 2
    ![-(Real.exp (-m.logConformalFactor y) • adjointCovDerivRe m c ξ y), -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c y) (ξ y), -(Real.exp (-m.logConformalFactor y) • adjointCovDerivIm m c ξ y),
      -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c y) (ξ y)], infinitesimalRepresentation (ξ y) (spinorField c y)) :=
  ((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c c y hy (differentiableAt_of_contDiffOn hm.isOpen hc hy) (differentiableAt_of_contDiffOn hm.isOpen hc hy)).2.2.2.2.2.2.2 ξ
    (differentiableAt_of_contDiffOn hm.isOpen hξ hy)

theorem potentialRe_infinitesimalGaugeAction {y : ℂ} (hy : y ∈ U) : potentialRe m (planarInfinitesimalGaugeAction m c ξ) y = -adjointCovDerivRe m c ξ y := by
  rw [potentialRe, infinitesimalGaugeAction_eq hm hc hξ hy]
  simp [smul_smul, exp_mul_exp_neg]

theorem potentialIm_infinitesimalGaugeAction {y : ℂ} (hy : y ∈ U) : potentialIm m (planarInfinitesimalGaugeAction m c ξ) y = -adjointCovDerivIm m c ξ y := by
  rw [potentialIm, infinitesimalGaugeAction_eq hm hc hξ hy]
  simp [smul_smul, exp_mul_exp_neg]

theorem firstFiberPotential_infinitesimalGaugeAction {y : ℂ} (hy : y ∈ U) : firstFiberPotential (planarInfinitesimalGaugeAction m c ξ) y = -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c y) (ξ y) := by
  rw [firstFiberPotential, infinitesimalGaugeAction_eq hm hc hξ hy]; simp

theorem secondFiberPotential_infinitesimalGaugeAction {y : ℂ} (hy : y ∈ U) : secondFiberPotential (planarInfinitesimalGaugeAction m c ξ) y = -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c y) (ξ y) := by
  rw [secondFiberPotential, infinitesimalGaugeAction_eq hm hc hξ hy]; simp

theorem spinorField_infinitesimalGaugeAction {y : ℂ} (hy : y ∈ U) : spinorField (planarInfinitesimalGaugeAction m c ξ) y = infinitesimalRepresentation (ξ y) (spinorField c y) := by
  rw [spinorField, infinitesimalGaugeAction_eq hm hc hξ hy]; simp

theorem contDiffOn_adjointCovDerivRe : ContDiffOn ℝ ∞ (adjointCovDerivRe m c ξ) U :=
  (contDiffOn_derivAlongReal hm.isOpen hξ).add (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_potentialRe hm hc) hξ)

theorem contDiffOn_adjointCovDerivIm : ContDiffOn ℝ ∞ (adjointCovDerivIm m c ξ) U :=
  (contDiffOn_derivAlongImag hm.isOpen hξ).add (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_potentialIm hm hc) hξ)

theorem contDiffOn_infinitesimalGaugeAction : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction m c ξ) U := by
  have h : ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 (WithLp.toLp 2
      ![-(Real.exp (-m.logConformalFactor y) • adjointCovDerivRe m c ξ y), -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c y) (ξ y), -(Real.exp (-m.logConformalFactor y) • adjointCovDerivIm m c ξ y),
        -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c y) (ξ y)], infinitesimalRepresentation (ξ y) (spinorField c y)) : FieldSpace)) U := by
    refine (WithLp.contDiff_toLp (p := 2)).comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
    · refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (contDiffOn_pi.2 fun j => ?_)
      fin_cases j
      · exact (hm.contDiffOn_logConformalFactor.neg.exp.smul (contDiffOn_adjointCovDerivRe hm hc hξ)).neg
      · exact (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_firstFiberPotential hm hc) hξ).neg
      · exact (hm.contDiffOn_logConformalFactor.neg.exp.smul (contDiffOn_adjointCovDerivIm hm hc hξ)).neg
      · exact (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_secondFiberPotential hm hc) hξ).neg
    · exact contDiffOn_bilinear_apply infinitesimalRepresentation hξ (contDiffOn_spinorField hm hc)
  exact h.congr fun y hy => infinitesimalGaugeAction_eq hm hc hξ hy

variable {z : ℂ} (hz : z ∈ U)
include hz

theorem eventually_mem_open : ∀ᶠ y in 𝓝 z, y ∈ U := hm.isOpen.mem_nhds hz

theorem derivAlongReal_firstFiberPotential_gaugeAction : derivAlongReal (firstFiberPotential (planarInfinitesimalGaugeAction m c ξ)) z = -(InfinitesimalGaugeAlgebra.bracket (derivAlongReal (firstFiberPotential c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (derivAlongReal ξ z)) := by
  rw [derivAlongReal_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => firstFiberPotential_infinitesimalGaugeAction hm hc hξ hy), derivAlongReal_neg,
    derivAlongReal_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_firstFiberPotential hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongImag_firstFiberPotential_gaugeAction : derivAlongImag (firstFiberPotential (planarInfinitesimalGaugeAction m c ξ)) z = -(InfinitesimalGaugeAlgebra.bracket (derivAlongImag (firstFiberPotential c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (derivAlongImag ξ z)) := by
  rw [derivAlongImag_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => firstFiberPotential_infinitesimalGaugeAction hm hc hξ hy), derivAlongImag_neg,
    derivAlongImag_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_firstFiberPotential hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongReal_secondFiberPotential_gaugeAction : derivAlongReal (secondFiberPotential (planarInfinitesimalGaugeAction m c ξ)) z = -(InfinitesimalGaugeAlgebra.bracket (derivAlongReal (secondFiberPotential c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (derivAlongReal ξ z)) := by
  rw [derivAlongReal_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => secondFiberPotential_infinitesimalGaugeAction hm hc hξ hy), derivAlongReal_neg,
    derivAlongReal_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_secondFiberPotential hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongImag_secondFiberPotential_gaugeAction : derivAlongImag (secondFiberPotential (planarInfinitesimalGaugeAction m c ξ)) z = -(InfinitesimalGaugeAlgebra.bracket (derivAlongImag (secondFiberPotential c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (derivAlongImag ξ z)) := by
  rw [derivAlongImag_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => secondFiberPotential_infinitesimalGaugeAction hm hc hξ hy), derivAlongImag_neg,
    derivAlongImag_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_secondFiberPotential hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongImag_potentialRe_gaugeAction : derivAlongImag (potentialRe m (planarInfinitesimalGaugeAction m c ξ)) z =
    -(derivAlongImag (derivAlongReal ξ) z + (InfinitesimalGaugeAlgebra.bracket (derivAlongImag (potentialRe m c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (derivAlongImag ξ z))) := by
  rw [derivAlongImag_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => potentialRe_infinitesimalGaugeAction hm hc hξ hy), derivAlongImag_neg]
  show -derivAlongImag (fun y => derivAlongReal ξ y + InfinitesimalGaugeAlgebra.bracket (potentialRe m c y) (ξ y)) z = _
  rw [derivAlongImag_add (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_derivAlongReal hm.isOpen hξ) hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_potentialRe hm hc) hξ) hz),
    derivAlongImag_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_potentialRe hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongReal_potentialIm_gaugeAction : derivAlongReal (potentialIm m (planarInfinitesimalGaugeAction m c ξ)) z =
    -(derivAlongReal (derivAlongImag ξ) z + (InfinitesimalGaugeAlgebra.bracket (derivAlongReal (potentialIm m c) z) (ξ z) + InfinitesimalGaugeAlgebra.bracket (potentialIm m c z) (derivAlongReal ξ z))) := by
  rw [derivAlongReal_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => potentialIm_infinitesimalGaugeAction hm hc hξ hy), derivAlongReal_neg]
  show -derivAlongReal (fun y => derivAlongImag ξ y + InfinitesimalGaugeAlgebra.bracket (potentialIm m c y) (ξ y)) z = _
  rw [derivAlongReal_add (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_derivAlongImag hm.isOpen hξ) hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_bilinear_apply InfinitesimalGaugeAlgebra.bracket (contDiffOn_potentialIm hm hc) hξ) hz),
    derivAlongReal_bilinear InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_potentialIm hm hc) hz) (differentiableAt_of_contDiffOn hm.isOpen hξ hz)]

theorem derivAlongReal_spinorField_gaugeAction : derivAlongReal (spinorField (planarInfinitesimalGaugeAction m c ξ)) z = infinitesimalRepresentation (derivAlongReal ξ z) (spinorField c z) + infinitesimalRepresentation (ξ z) (derivAlongReal (spinorField c) z) := by
  rw [derivAlongReal_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => spinorField_infinitesimalGaugeAction hm hc hξ hy),
    derivAlongReal_bilinear infinitesimalRepresentation (differentiableAt_of_contDiffOn hm.isOpen hξ hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_spinorField hm hc) hz)]

theorem derivAlongImag_spinorField_gaugeAction : derivAlongImag (spinorField (planarInfinitesimalGaugeAction m c ξ)) z = infinitesimalRepresentation (derivAlongImag ξ z) (spinorField c z) + infinitesimalRepresentation (ξ z) (derivAlongImag (spinorField c) z) := by
  rw [derivAlongImag_congr ((eventually_mem_open hm hc hξ hz).mono fun y hy => spinorField_infinitesimalGaugeAction hm hc hξ hy),
    derivAlongImag_bilinear infinitesimalRepresentation (differentiableAt_of_contDiffOn hm.isOpen hξ hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_spinorField hm hc) hz)]

theorem derivAlongReal_derivAlongImag_gaugeParameter : derivAlongReal (derivAlongImag ξ) z = derivAlongImag (derivAlongReal ξ) z := derivAlongReal_derivAlongImag (hξ.contDiffAt (hm.isOpen.mem_nhds hz))

end

end InfinitesimalGaugeActionComponents
end MonopoleEquations
