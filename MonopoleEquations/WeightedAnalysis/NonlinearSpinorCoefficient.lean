import MonopoleEquations.WeightedAnalysis.ConstantFieldProfile
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

private theorem continuousSMul_real : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace continuousSMul_real

theorem fderiv_eval_zero (x : MatterSpace) : fderiv ℝ (0 : BoundedPolynomialMap).eval x = 0 := by
  have h : (0 : BoundedPolynomialMap).eval = fun _ => 0 := funext zero_eval
  rw [h]; simp

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem contDiff_fderiv_eval [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => fderiv ℝ p.1.eval p.2) := by
  have hF : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) := contDiff_eval_uncurry
  have key : (fun p : BoundedPolynomialMap × MatterSpace => fderiv ℝ p.1.eval p.2) =
      fun p => (fderiv ℝ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) p).comp (ContinuousLinearMap.inr ℝ BoundedPolynomialMap MatterSpace) := by
    funext p
    obtain ⟨e0, x0⟩ := p
    have hd : DifferentiableAt ℝ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) (e0, x0) :=
      (hF.differentiable (by simp)) _
    have hc := hd.hasFDerivAt.comp x0 (hasFDerivAt_prodMk_right e0 x0)
    have e1 : ((fun q : BoundedPolynomialMap × MatterSpace => q.1.eval q.2) ∘ fun y => (e0, y)) = e0.eval := rfl
    rw [e1] at hc
    show fderiv ℝ e0.eval x0 = _
    exact hc.fderiv
  rw [key]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2)) := hF.fderiv_right (m := ∞) (by simp)
  exact h2.clm_comp contDiff_const

def nonlinearSpinorCoeff (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : FieldSpace →L[ℝ] EquationSpace :=
  (D.equationNormalization s z).comp ((fderiv ℝ (e z).eval (D.configuration s u z).snd).comp (D.spinorWeight s z • spinorComponent))

theorem nonlinearSpinorCoeff_apply (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) (w : FieldSpace) :
    nonlinearSpinorCoeff D e s u z w = D.equationNormalization s z (fderiv ℝ (e z).eval (D.configuration s u z).snd (D.spinorWeight s z • w.snd)) := rfl

section
variable [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact RealizationFieldEquationFormulas] [Fact ScaledDerivBoundedCalculus] [Fact StandardScaleOperatorBounds]

theorem cutoff_neg (z : ℂ) : diskCutoff (-z) = diskCutoff z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.1

theorem configuration_snd_neg (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) (z : ℂ) :
    (D.configuration s u.1 (-z)).snd = bifundamentalDoubletFirstRep.positiveAction negationLift (D.configuration s u.1 z).snd := by
  have hu : u.1 (-z) = fieldNegationSymmetry (u.1 z) := by simpa using u.2.2.2 (-z)
  rw [configuration_snd, configuration_snd, hu, cutoff_neg, spinorWeight_neg D hD, fieldNegationSymmetry_snd, map_add, map_smul, map_smul, positiveAction_negationLift_basePointSpinor]

theorem nonlinearSpinorCoeff_comp_fieldNegationSymmetry (D : CouplingPath) (hD : D.IsAdmissible) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (s : ℝ)
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) (z : ℂ) : nonlinearSpinorCoeff D e s u.1 z ∘L fieldNegationSymmetry = equationNegationSymmetry ∘L nonlinearSpinorCoeff D e s u.1 (-z) := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, nonlinearSpinorCoeff_apply]
  rw [equationNormalization_neg D hD, spinorWeight_neg D hD, admissiblePerturbation_apply_neg he z, configuration_snd_neg D hD, equationNegationSymmetry_equationNormalization, fieldNegationSymmetry_snd, map_smul]
  conv_rhs => rw [← positiveAction_negationLift_positiveAction_negationLift (D.spinorWeight s z • w.snd), fderiv_eval_conjugate_negationLift, equationNegationSymmetry_equationNegationSymmetry]
  simp only [map_smul]

set_option maxHeartbeats 800000 in
theorem contDiffOn_nonlinearSpinorCoeff (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) {R₁ R₂ α : ℝ} {e : ℂ → BoundedPolynomialMap}
    (he : AdmissiblePerturbation R₁ R₂ α e) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : ContDiffOn ℝ ∞ (nonlinearSpinorCoeff D e s u.1) originComplement := by
  have hc : ContDiffOn ℝ ∞ (D.configuration s u.1) originComplement := ((Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 s u).1
  have hx : ContDiffOn ℝ ∞ (fun z => (D.configuration s u.1 z).snd) originComplement := spinorComponent.contDiff.comp_contDiffOn hc
  have hG : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (e z).eval (D.configuration s u.1 z).snd) originComplement :=
    contDiff_fderiv_eval.comp_contDiffOn (he.contDiff.contDiffOn.prodMk hx)
  have hw : ContDiffOn ℝ ∞ (fun z => D.spinorWeight s z • spinorComponent) originComplement := (contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.1 s).smul contDiffOn_const
  exact (contDiffOn_equationNormalization D hD s).clm_comp (hG.clm_comp hw)

theorem nonlinearSpinorCoeff_eq_zero_of_lt_slowWeight {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (hR : 1 ≤ R₁) (D : CouplingPath) (s : ℝ)
    (u : ℂ → FieldSpace) {z : ℂ} (hr : 1 + R₂ < slowWeight z) : nonlinearSpinorCoeff D e s u z = 0 := by
  ext w
  rw [nonlinearSpinorCoeff_apply, (perturbation_eq_zero_and_neg_of_lt_slowWeight he hR hr).1, fderiv_eval_zero]
  simp

theorem exists_linearizedOperator (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (hR : 2 ≤ R₁)
    (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) : ∃ DN : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry,
      ∀ s u v, ∀ z ∈ originComplement, (DN s u v).1 z =
        D.equationNormalization s z (fderiv ℝ (e z).eval (D.configuration s u.1 z).snd (D.variation s v.1 z).snd) := by
  have hR1 : (1 : ℝ) ≤ R₁ := by linarith
  have hK : ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), ∃ K : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, RepresentsMultiplication K (nonlinearSpinorCoeff D e s u.1) := by
    intro s u
    have hrap : IsRapidlyDecaying (nonlinearSpinorCoeff D e s u.1) := ((Fact.out : ScaledDerivBoundedCalculus) (FieldSpace →L[ℝ] EquationSpace) (FieldSpace →L[ℝ] EquationSpace) (FieldSpace →L[ℝ] EquationSpace)).2.2.2.2.2.2.2.1
      (nonlinearSpinorCoeff D e s u.1) (1 + R₂) (contDiffOn_nonlinearSpinorCoeff D hD 𝒮 h𝒮 he s u) (fun z _ hr => nonlinearSpinorCoeff_eq_zero_of_lt_slowWeight he hR1 D s u.1 hr)
    exact ((Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale h𝒮.configScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard).2.2.1 0 (nonlinearSpinorCoeff D e s u.1) (hrap 0)
      (fun z _ => nonlinearSpinorCoeff_comp_fieldNegationSymmetry D hD he s u z)
  choose K hK using hK
  exact ⟨K, fun s u v z hz => hK s u v z hz⟩
end
end PolynomialPerturbation
end MonopoleEquations
