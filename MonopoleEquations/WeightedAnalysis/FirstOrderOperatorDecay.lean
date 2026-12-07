import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorAdjointFormula
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimates
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem isScaledDerivBounded_firstOrderOperator [Fact ScaledDerivBoundedCalculus] (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) (p : ℝ)
    (hf : IsScaledDerivBounded p f) (hB : IsScaledDerivBounded 0 B) : IsScaledDerivBounded p (firstOrderOperator γ B f) := by
  have TC1 := (Fact.out : ScaledDerivBoundedCalculus) W (ℂ →L[ℝ] W) W
  have TC2 := (Fact.out : ScaledDerivBoundedCalculus) (ℂ →L[ℝ] W) W' W'
  have TC3 := (Fact.out : ScaledDerivBoundedCalculus) (W →L[ℝ] W') W W'
  have hg : IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z) := (TC1.2.2.2.1 p f hf).2.2.1
  let Lf : Fin 2 → (ℂ →L[ℝ] W) →L[ℝ] W' := fun i => (γ i).comp (ContinuousLinearMap.apply ℝ W (coordDirection i))
  have h0 : IsScaledDerivBounded p (fun z => Lf 0 (lengthScale z • fderiv ℝ f z)) := TC2.2.2.2.2.1 (Lf 0) p _ hg
  have h1 : IsScaledDerivBounded p (fun z => Lf 1 (lengthScale z • fderiv ℝ f z)) := TC2.2.2.2.2.1 (Lf 1) p _ hg
  have h2 : IsScaledDerivBounded (0 + p) (fun z => ContinuousLinearMap.id ℝ (W →L[ℝ] W') (B z) (f z)) :=
    TC3.2.2.2.2.2.1 (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) 0 p B f hB hf
  rw [zero_add] at h2
  have hs := (h0.add h1).add h2
  convert hs using 1
  funext z
  simp only [firstOrderOperator, Fin.sum_univ_two, Pi.add_apply, Lf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
    map_smul, smul_add]

theorem isRapidlyDecaying_firstOrderOperator [Fact ScaledDerivBoundedCalculus] (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W)
    (hf : IsRapidlyDecaying f) (hB : IsScaledDerivBounded 0 B) : IsRapidlyDecaying (firstOrderOperator γ B f) := fun p => isScaledDerivBounded_firstOrderOperator γ B f p (hf p) hB

theorem weightedNormIntegrand_zero_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : ℂ → A) :
    weightedNormIntegrand 0 0 g = fun z => ‖g z‖ ^ 2 / lengthScale z ^ 2 := by
  funext z
  simp [weightedNormIntegrand, scaledJetNormSq]

theorem integrable_norm_sq_div_lengthScale_sq [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : ℂ → A)
    (hg : IsRapidlyDecaying g) : Integrable (fun z => ‖g z‖ ^ 2 / lengthScale z ^ 2) := by
  have TC := (Fact.out : ScaledDerivBoundedCalculus) A A A
  rw [← weightedNormIntegrand_zero_zero]
  exact (TC.2.2.2.1 (-2) g (hg (-2))).2.2.2.2 0 0 (by norm_num)

end FirstOrderOperatorEstimates
end MonopoleEquations
