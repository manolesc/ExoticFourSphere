import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderEstimates
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq; exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem scaledJetNormSq_mono {i k : ℕ} (h : i ≤ k) (f : ℂ → A) (z : ℂ) : scaledJetNormSq i f z ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h)) fun j _ _ => sq_nonneg _

theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem one_le_slowWeight (hW : ScaleFunctionsProperties) (z : ℂ) : 1 ≤ slowWeight z := (hW.2.2.1 z).2.2.1

theorem slowWeight_pos (hW : ScaleFunctionsProperties) (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight hW z)

theorem weightedNormIntegrand_nonneg (hW : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z := by
  unfold weightedNormIntegrand
  have := Real.rpow_nonneg (slowWeight_pos hW z).le (2 * p)
  have := scaledJetNormSq_nonneg k f z
  positivity

theorem weightedNormSq_nonneg (hW : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) : 0 ≤ weightedNormSq p k f :=
  integral_nonneg fun z => weightedNormIntegrand_nonneg hW p k f z

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  show {0}ᶜ ∈ ae (volume : Measure ℂ)
  exact compl_mem_ae_iff.2 (measure_singleton 0)

theorem weightedNormSq_mono (hW : ScaleFunctionsProperties) {p : ℝ} {i k : ℕ} (h : i ≤ k) {f : ℂ → A} (hi : Integrable (weightedNormIntegrand p k f)) :
    weightedNormSq p i f ≤ weightedNormSq p k f := by
  unfold weightedNormSq
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW p i f z) hi
    (Eventually.of_forall fun z => ?_)
  unfold weightedNormIntegrand
  have := Real.rpow_nonneg (slowWeight_pos hW z).le (2 * p)
  have := scaledJetNormSq_mono h f z
  have : 0 ≤ lengthScale z ^ 2 := sq_nonneg _
  gcongr

theorem integrable_weightedNormIntegrand (hT : ScaledDerivBoundedCalculus) {f : ℂ → A} (hf : IsRapidlyDecaying f) (q : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand q k f) :=
  ((hT A A A).2.2.2.1 (-2 - q) f (hf _)).2.2.2.2 q k (by linarith)

theorem contDiffOn_of_isRapidlyDecaying {f : ℂ → A} (hf : IsRapidlyDecaying f) : ContDiffOn ℝ ∞ f originComplement := (hf 0).contDiffOn
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def directionalSymbol (γ : Fin 2 → W →L[ℝ] W') : (ℂ →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, (γ i).comp (ContinuousLinearMap.apply ℝ W (coordDirection i))

theorem firstOrderOperator_eq (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) (z : ℂ) :
    firstOrderOperator γ B f z = directionalSymbol γ (lengthScale z • fderiv ℝ f z) + ContinuousLinearMap.id ℝ (W →L[ℝ] W') (B z) (f z) := by
  simp [firstOrderOperator, directionalSymbol]

theorem isScaledDerivBounded_firstOrderOperator (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B)
    {f : ℂ → W} {q : ℝ} (hf : IsScaledDerivBounded q f) : IsScaledDerivBounded q (firstOrderOperator γ B f) := by
  have h1 : IsScaledDerivBounded q (fun z => lengthScale z • fderiv ℝ f z) := ((hT W W W).2.2.2.1 q f hf).2.2.1
  have h2 : IsScaledDerivBounded q (fun z => directionalSymbol γ (lengthScale z • fderiv ℝ f z)) :=
    (hT (ℂ →L[ℝ] W) W' W').2.2.2.2.1 (directionalSymbol γ) q _ h1
  have h3 : IsScaledDerivBounded (0 + q) (fun z => ContinuousLinearMap.id ℝ (W →L[ℝ] W') (B z) (f z)) :=
    (hT (W →L[ℝ] W') W W').2.2.2.2.2.1 (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) 0 q B f hB hf
  rw [zero_add] at h3
  have h4 := h2.add h3
  exact (hT W' W' W').2.2.1 q _ _ h4 (fun z _ => (firstOrderOperator_eq γ B f z).symm)

theorem isRapidlyDecaying_firstOrderOperator (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B)
    {f : ℂ → W} (hf : IsRapidlyDecaying f) : IsRapidlyDecaying (firstOrderOperator γ B f) := fun q => isScaledDerivBounded_firstOrderOperator hT γ hB (hf q)
end
end WeightedFirstOrderEstimates
end MonopoleEquations
