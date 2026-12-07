import MonopoleEquations.RadialAndCylinderGauges.CouplingWeightedInner
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorCurrentSumOfSquares
open PlanarFieldEquations

section
variable {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace}

theorem contDiffOn_fst_apply (hc : ContDiffOn ℝ ∞ c U) (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => (c z).fst j) U :=
  (piLpProj GaugeAlgebra j ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem contDiffOn_spinorField (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem contDiffOn_potentialRe (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialRe m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply hc 0)

theorem contDiffOn_potentialIm (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialIm m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply hc 2)

theorem contDiffOn_weightedFirstFiberPotential (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (weightedFirstFiberPotential m c) U :=
  hm.contDiffOn_firstFiberWarp.smul (contDiffOn_fst_apply hc 1)

theorem contDiffOn_weightedSecondFiberPotential (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (weightedSecondFiberPotential m c) U :=
  hm.contDiffOn_secondFiberWarp.smul (contDiffOn_fst_apply hc 3)

theorem contDiffOn_bracket {f g : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.bracket (f z) (g z)) U :=
  (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hf).clm_apply hg

theorem contDiffOn_adjointCovDerivRe (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) {f : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (adjointCovDerivRe m c f) U :=
  (contDiffOn_fderiv_apply hf hm.isOpen 1).add (contDiffOn_bracket (contDiffOn_potentialRe hm hc) hf)

theorem contDiffOn_adjointCovDerivIm (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) {f : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (adjointCovDerivIm m c f) U :=
  (contDiffOn_fderiv_apply hf hm.isOpen Complex.I).add (contDiffOn_bracket (contDiffOn_potentialIm hm hc) hf)

theorem contDiffOn_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => couplingWeightedInner t (f z) (g z)) U := by
  have : (fun z => couplingWeightedInner t (f z) (g z)) = fun z => scaledInnerBilin t (f z) (g z) :=
    funext fun z => (scaledInnerBilin_apply t _ _).symm
  rw [this]; exact ((scaledInnerBilin t).contDiff.comp_contDiffOn hf).clm_apply hg
end

theorem fderiv_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) (B : GaugeAlgebra) :
    fderiv ℝ (fun y => couplingWeightedInner t (f y) (g y)) z v =
      couplingWeightedInner t (fderiv ℝ f z v + InfinitesimalGaugeAlgebra.bracket B (f z)) (g z) + couplingWeightedInner t (f z) (fderiv ℝ g z v + InfinitesimalGaugeAlgebra.bracket B (g z)) := by
  have : (fun y => couplingWeightedInner t (f y) (g y)) = fun y => scaledInnerBilin t (f y) (g y) :=
    funext fun y => (scaledInnerBilin_apply t _ _).symm
  rw [this, fderiv_bilinear_apply (scaledInnerBilin t) hf hg v]
  simp only [scaledInnerBilin_apply]
  rw [couplingWeightedInner_add_left, couplingWeightedInner_add_right, couplingWeightedInner_bracket_left]; ring

theorem bracket_bracket_apply (a b y : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.bracket a b) y = InfinitesimalGaugeAlgebra.bracket a (InfinitesimalGaugeAlgebra.bracket b y) - InfinitesimalGaugeAlgebra.bracket b (InfinitesimalGaugeAlgebra.bracket a y) := by
  rw [InfinitesimalGaugeAlgebra.bracket_bracket]; rfl

theorem adjointCovDeriv_commutator_eq_bracket {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U)
    {Y : ℂ → GaugeAlgebra} (hY : ContDiffOn ℝ ∞ Y U) {z : ℂ} (hz : z ∈ U) :
    adjointCovDerivRe m c (adjointCovDerivIm m c Y) z - adjointCovDerivIm m c (adjointCovDerivRe m c Y) z = InfinitesimalGaugeAlgebra.bracket (curvatureReIm m c z) (Y z) := by
  have ho := hm.isOpen
  have hAt := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_potentialRe hm hc) ho hz
  have hAh := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_potentialIm hm hc) ho hz
  have hY' := differentiableAt_of_contDiffOn_of_isOpen hY ho hz
  have h1 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fderiv_apply hY ho 1) ho hz
  have hI := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fderiv_apply hY ho Complex.I) ho hz
  have hb1 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_bracket (contDiffOn_potentialRe hm hc) hY) ho hz
  have hbI := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_bracket (contDiffOn_potentialIm hm hc) hY) ho hz
  show fderiv ℝ (fun y => fderiv ℝ Y y Complex.I + InfinitesimalGaugeAlgebra.bracket (potentialIm m c y) (Y y)) z 1 +
      InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (fderiv ℝ Y z Complex.I + InfinitesimalGaugeAlgebra.bracket (potentialIm m c z) (Y z)) -
      (fderiv ℝ (fun y => fderiv ℝ Y y 1 + InfinitesimalGaugeAlgebra.bracket (potentialRe m c y) (Y y)) z Complex.I +
      InfinitesimalGaugeAlgebra.bracket (potentialIm m c z) (fderiv ℝ Y z 1 + InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (Y z))) =
      InfinitesimalGaugeAlgebra.bracket (fderiv ℝ (potentialIm m c) z 1 - fderiv ℝ (potentialRe m c) z Complex.I + InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (potentialIm m c z)) (Y z)
  rw [fderiv_add_apply hI hbI, fderiv_add_apply h1 hb1, fderiv_bilinear_apply InfinitesimalGaugeAlgebra.bracket hAh hY', fderiv_bilinear_apply InfinitesimalGaugeAlgebra.bracket hAt hY',
    fderiv_fderiv_apply_comm hY ho hz 1 Complex.I]
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    bracket_bracket_apply]
  abel

theorem derivAlongReal_add_derivAlongImag_inner_fiberPotentials (t : GaugeFactor 2 2 → ℝ) {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U)
    (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    derivAlongReal (fun y => 4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) y)) z +
      derivAlongImag (fun y => -4 * couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) y)) z =
    4 * (couplingWeightedInner t (adjointCovDerivRe m c (weightedFirstFiberPotential m c) z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) - couplingWeightedInner t (adjointCovDerivIm m c (weightedFirstFiberPotential m c) z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) +
      couplingWeightedInner t (curvatureReIm m c z) (InfinitesimalGaugeAlgebra.bracket (weightedSecondFiberPotential m c z) (weightedFirstFiberPotential m c z))) := by
  have ho := hm.isOpen
  have hδ := contDiffOn_weightedFirstFiberPotential hm hc
  have hμ := contDiffOn_weightedSecondFiberPotential hm hc
  have e1 : fderiv ℝ (fun y => couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) y)) z 1 =
      couplingWeightedInner t (adjointCovDerivRe m c (weightedFirstFiberPotential m c) z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) + couplingWeightedInner t (weightedFirstFiberPotential m c z) (adjointCovDerivRe m c (adjointCovDerivIm m c (weightedSecondFiberPotential m c)) z) :=
    fderiv_couplingWeightedInner t (differentiableAt_of_contDiffOn_of_isOpen hδ ho hz) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_adjointCovDerivIm hm hc hμ) ho hz) 1 (potentialRe m c z)
  have e2 : fderiv ℝ (fun y => couplingWeightedInner t (weightedFirstFiberPotential m c y) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) y)) z Complex.I =
      couplingWeightedInner t (adjointCovDerivIm m c (weightedFirstFiberPotential m c) z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) + couplingWeightedInner t (weightedFirstFiberPotential m c z) (adjointCovDerivIm m c (adjointCovDerivRe m c (weightedSecondFiberPotential m c)) z) :=
    fderiv_couplingWeightedInner t (differentiableAt_of_contDiffOn_of_isOpen hδ ho hz) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_adjointCovDerivRe hm hc hμ) ho hz) Complex.I (potentialIm m c z)
  have hcm := adjointCovDeriv_commutator_eq_bracket hm hc hμ hz
  have hcm' : adjointCovDerivRe m c (adjointCovDerivIm m c (weightedSecondFiberPotential m c)) z = adjointCovDerivIm m c (adjointCovDerivRe m c (weightedSecondFiberPotential m c)) z + InfinitesimalGaugeAlgebra.bracket (curvatureReIm m c z) (weightedSecondFiberPotential m c z) := by
    rw [← hcm]; abel
  simp only [derivAlongReal, derivAlongImag]
  rw [fderiv_const_mul_apply (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_couplingWeightedInner t hδ (contDiffOn_adjointCovDerivIm hm hc hμ)) ho hz),
    fderiv_const_mul_apply (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_couplingWeightedInner t hδ (contDiffOn_adjointCovDerivRe hm hc hμ)) ho hz), e1, e2, hcm', couplingWeightedInner_add_right, couplingWeightedInner_bracket_cyclic]
  ring
end SpinorCurrentSumOfSquares
end MonopoleEquations
