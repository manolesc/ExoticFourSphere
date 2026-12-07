import MonopoleEquations.WeightedAnalysis.ReferenceConfigurationSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace FieldEquationSmoothness

def equationOfComponents : (Fin 3 → GaugeAlgebra) × MatterSpace →L[ℝ] EquationSpace :=
  orthogonalSumProd (piLpCLM fun k => ContinuousLinearMap.proj k ∘L ContinuousLinearMap.fst ℝ (Fin 3 → GaugeAlgebra) MatterSpace)
    (ContinuousLinearMap.snd ℝ (Fin 3 → GaugeAlgebra) MatterSpace)
theorem equationOfComponents_fst_snd (y : EquationSpace) : equationOfComponents (fun k => y.fst k, y.snd) = y := rfl

section
variable [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact WeightProperties] [Fact FieldEquationsCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible)
include hD

theorem fieldEquations_components_eq (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).snd = scaledChiralOperator (D.warpedMetricAt s) (D.referenceConfigurationAt s) (spinorField (D.referenceConfigurationAt s)) z ∧
    Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 0 = curvatureReFirstFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z + curvatureImSecondFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z -
      Real.exp ((D.warpedMetricAt s).logConformalFactor z) • scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 0 ∧
    Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) • (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 1 = curvatureReIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z +
      Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (firstFiberPotential (D.referenceConfigurationAt s) z) - scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 1) ∧
    Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 2 = curvatureReSecondFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z - curvatureImFirstFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z -
      Real.exp ((D.warpedMetricAt s).logConformalFactor z) • scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 2 :=
  let h := (Fact.out : FieldEquationsCoordFormulas) (D.warpedMetricAt s) originComplement ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s)).1 D.couplings (D.referenceConfigurationAt s) z hz
    (((contDiffOn_referenceConfigurationAt hD s).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp))
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem jointlySmooth_scaledPolarizedMomentMap (k : Fin 3) : JointlySmooth (fun s z => scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) k) :=
  JointlySmooth.continuousLinearMap_apply (InfinitesimalGaugeAlgebra.couplingScale D.couplings) (JointlySmooth.bilinear_apply (bifundamentalDoubletFirstRep.polarizedMomentMap k) (jointlySmooth_spinorField hD) (jointlySmooth_spinorField hD))

theorem jointlySmooth_fieldEquations_snd : JointlySmooth (fun s z => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).snd) := by
  have hf := jointlySmooth_spinorField hD
  have h : JointlySmooth (fun s z => Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • scaledChiralOperator (D.warpedMetricAt s) (D.referenceConfigurationAt s) (spinorField (D.referenceConfigurationAt s)) z) :=
    (jointlySmooth_logConformalFactor hD).neg.exp.smul ((((((hf.spatialFderiv_apply 1).add (JointlySmooth.bilinear_apply infinitesimalRepresentation (jointlySmooth_potentialRe hD) hf)).sub
      (JointlySmooth.continuousLinearMap_apply (imaginaryUnitAction 1) ((hf.spatialFderiv_apply Complex.I).add (JointlySmooth.bilinear_apply infinitesimalRepresentation (jointlySmooth_potentialIm hD) hf)))).add
      ((JointlySmooth.const (1 / 2 : ℝ)).smul ((((jointlySmooth_logConformalWarpProduct hD).spatialFderiv_apply 1).smul hf).sub
        (((jointlySmooth_logConformalWarpProduct hD).spatialFderiv_apply Complex.I).smul (JointlySmooth.continuousLinearMap_apply (imaginaryUnitAction 1) hf))))).sub
      ((jointlySmooth_logConformalFactor hD).exp.smul ((JointlySmooth.continuousLinearMap_apply (imaginaryUnitAction 0) (JointlySmooth.bilinear_apply infinitesimalRepresentation (jointlySmooth_firstFiberPotential hD) hf)).add
        (JointlySmooth.continuousLinearMap_apply (imaginaryUnitAction 2) (JointlySmooth.bilinear_apply infinitesimalRepresentation (jointlySmooth_secondFiberPotential hD) hf))))))
  exact h.congr_on_domain fun s z hz => eq_exp_neg_smul_of_exp_smul_eq _ (fieldEquations_components_eq hD s hz).1

theorem jointlySmooth_fieldEquations_fst_zero : JointlySmooth (fun s z => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 0) := by
  have h : JointlySmooth (fun s z => Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • (curvatureReFirstFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z + curvatureImSecondFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z -
      Real.exp ((D.warpedMetricAt s).logConformalFactor z) • scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 0)) :=
    have e01 := (((jointlySmooth_firstFiberPotential hD).spatialFderiv_apply 1).add (JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_potentialRe hD) (jointlySmooth_firstFiberPotential hD))).add
      (((jointlySmooth_logFirstFiberWarp hD).spatialFderiv_apply 1).smul (jointlySmooth_firstFiberPotential hD))
    have e23 := (((jointlySmooth_secondFiberPotential hD).spatialFderiv_apply Complex.I).add (JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_potentialIm hD) (jointlySmooth_secondFiberPotential hD))).add
      (((jointlySmooth_logSecondFiberWarp hD).spatialFderiv_apply Complex.I).smul (jointlySmooth_secondFiberPotential hD))
    (jointlySmooth_logConformalFactor hD).neg.exp.smul ((e01.add e23).sub ((jointlySmooth_logConformalFactor hD).exp.smul (jointlySmooth_scaledPolarizedMomentMap hD 0)))
  exact h.congr_on_domain fun s z hz => eq_exp_neg_smul_of_exp_smul_eq _ (fieldEquations_components_eq hD s hz).2.1

theorem jointlySmooth_fieldEquations_fst_one : JointlySmooth (fun s z => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 1) := by
  have h2 : JointlySmooth (fun s z => 2 * (D.warpedMetricAt s).logConformalFactor z) := (JointlySmooth.const (2 : ℝ)).mul (jointlySmooth_logConformalFactor hD)
  have h : JointlySmooth (fun s z => Real.exp (-(2 * (D.warpedMetricAt s).logConformalFactor z)) • (curvatureReIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z +
      Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (firstFiberPotential (D.referenceConfigurationAt s) z) -
        scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 1))) :=
    h2.neg.exp.smul (((((jointlySmooth_potentialIm hD).spatialFderiv_apply 1).sub ((jointlySmooth_potentialRe hD).spatialFderiv_apply Complex.I)).add
      (JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_potentialRe hD) (jointlySmooth_potentialIm hD))).add
      (h2.exp.smul ((JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_secondFiberPotential hD) (jointlySmooth_firstFiberPotential hD)).sub (jointlySmooth_scaledPolarizedMomentMap hD 1))))
  exact h.congr_on_domain fun s z hz => eq_exp_neg_smul_of_exp_smul_eq _ (fieldEquations_components_eq hD s hz).2.2.1

theorem jointlySmooth_fieldEquations_fst_two : JointlySmooth (fun s z => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst 2) := by
  have h : JointlySmooth (fun s z => Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • (curvatureReSecondFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z - curvatureImFirstFiber (D.warpedMetricAt s) (D.referenceConfigurationAt s) z -
      Real.exp ((D.warpedMetricAt s).logConformalFactor z) • scaledPolarizedMomentMap D.couplings (spinorField (D.referenceConfigurationAt s) z) (spinorField (D.referenceConfigurationAt s) z) 2)) :=
    have e03 := (((jointlySmooth_secondFiberPotential hD).spatialFderiv_apply 1).add (JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_potentialRe hD) (jointlySmooth_secondFiberPotential hD))).add
      (((jointlySmooth_logSecondFiberWarp hD).spatialFderiv_apply 1).smul (jointlySmooth_secondFiberPotential hD))
    have e21 := (((jointlySmooth_firstFiberPotential hD).spatialFderiv_apply Complex.I).add (JointlySmooth.bilinear_apply InfinitesimalGaugeAlgebra.bracket (jointlySmooth_potentialIm hD) (jointlySmooth_firstFiberPotential hD))).add
      (((jointlySmooth_logFirstFiberWarp hD).spatialFderiv_apply Complex.I).smul (jointlySmooth_firstFiberPotential hD))
    (jointlySmooth_logConformalFactor hD).neg.exp.smul ((e03.sub e21).sub ((jointlySmooth_logConformalFactor hD).exp.smul (jointlySmooth_scaledPolarizedMomentMap hD 2)))
  exact h.congr_on_domain fun s z hz => eq_exp_neg_smul_of_exp_smul_eq _ (fieldEquations_components_eq hD s hz).2.2.2

theorem jointlySmooth_fieldEquations : JointlySmooth (fun s z => fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) := by
  have hk : ∀ k : Fin 3, JointlySmooth (fun s z => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst k) := by
    intro k; fin_cases k
    exacts [jointlySmooth_fieldEquations_fst_zero hD, jointlySmooth_fieldEquations_fst_one hD, jointlySmooth_fieldEquations_fst_two hD]
  have h : JointlySmooth (fun s z => equationOfComponents (fun k => (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).fst k, (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z).snd)) :=
    JointlySmooth.continuousLinearMap_apply equationOfComponents (ContDiffOn.prodMk (contDiffOn_pi.2 fun k => hk k) (jointlySmooth_fieldEquations_snd hD))
  exact h.congr_on_domain fun s z _ => (equationOfComponents_fst_snd _).symm

theorem jointlySmooth_equationNormalization_apply [Fact FieldComponentProperties] {E : ℝ → ℂ → EquationSpace} (hE : JointlySmooth E) : JointlySmooth (fun s z => D.equationNormalization s z (E s z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨L, hL⟩, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, hna, hnh, hnf, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have h : JointlySmooth (fun s z => L (D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z) (equationCouplingScale D.invSqrtTwiceCoupling (E s z))) :=
    (L.contDiff.comp_contDiffOn (hna.contDiffOn.prodMk (hnh.contDiffOn.prodMk hnf.contDiffOn))).clm_apply (JointlySmooth.continuousLinearMap_apply (equationCouplingScale D.invSqrtTwiceCoupling) hE)
  exact h.congr_on_domain fun s z _ => by rw [hL]; rfl

end
end FieldEquationSmoothness
end MonopoleEquations
