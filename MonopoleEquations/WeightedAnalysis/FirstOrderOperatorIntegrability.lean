import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderCoercivity
open WeightedPuncturedPlane

theorem slowWeight_le_five (w : ℂ) (h1 : 1 / 4 ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) : slowWeight w ≤ 5 := by
  have hx : 0 < ‖w‖ := by linarith
  have hc0 : 0 ≤ diskCutoff w := Real.smoothTransition.nonneg _
  have hc1 : diskCutoff w ≤ 1 := Real.smoothTransition.le_one _
  have hl0 : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h2
  have hl1 : 1 - ‖w‖⁻¹ ≤ Real.log ‖w‖ := Real.one_sub_inv_le_log_of_pos hx
  have hi : ‖w‖⁻¹ ≤ 4 := by
    have := mul_inv_cancel₀ hx.ne'
    have : 0 < ‖w‖⁻¹ := inv_pos.mpr hx
    nlinarith
  have hs : √(1 + ‖w‖ ^ 2) ≤ 2 := by
    calc √(1 + ‖w‖ ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hm := mul_nonneg (sub_nonneg.mpr hc1) (neg_nonneg.mpr hl0)
  unfold slowWeight
  nlinarith

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem weightedNormIntegrand_zero_zero (g : ℂ → W) (z : ℂ) : weightedNormIntegrand 0 0 g z = ‖g z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq]

theorem scaledJetNormSq_nonneg (k : ℕ) (g : ℂ → W) (z : ℂ) : 0 ≤ scaledJetNormSq k g z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_zero (k : ℕ) (z : ℂ) : scaledJetNormSq k (0 : ℂ → W) z = 0 := by
  simp [scaledJetNormSq, iteratedFDeriv_zero]

theorem firstOrderOperator_congr (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') {g h : ℂ → W} {z : ℂ}
    (e : g =ᶠ[𝓝 z] h) : firstOrderOperator γ B g z = firstOrderOperator γ B h z := by
  simp only [firstOrderOperator, e.fderiv_eq, e.eq_of_nhds]

theorem firstOrderOperator_zero (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (z : ℂ) :
    firstOrderOperator γ B (0 : ℂ → W) z = 0 := by
  simp [firstOrderOperator]

def directionalContraction (γ : Fin 2 → W →L[ℝ] W') : (ℂ →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, (γ i).comp (ContinuousLinearMap.apply ℝ W (coordDirection i))

theorem isScaledDerivBounded_firstOrderOperator (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B)
    {p : ℝ} {f : ℂ → W} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (firstOrderOperator γ B f) := by
  have e1 := ((hT W W W).2.2.2.1 p f hf).2.2.1
  have e2 := (hT (ℂ →L[ℝ] W) W' W').2.2.2.2.1 (directionalContraction γ) p _ e1
  have e3 := (hT (W →L[ℝ] W') W W').2.2.2.2.2.1 (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) 0 p B f hB hf
  rw [zero_add] at e3
  have := e2.add e3
  convert this using 1
  funext z
  simp only [Pi.add_apply, firstOrderOperator, ContinuousLinearMap.map_smul, ContinuousLinearMap.id_apply]
  congr 2

theorem integrable_weightedNormIntegrand_of_isRapidlyDecaying (hT : ScaledDerivBoundedCalculus) {f : ℂ → W} (hf : IsRapidlyDecaying f) : Integrable (weightedNormIntegrand 0 0 f) :=
  ((hT W W W).2.2.2.1 (-2) f (hf (-2))).2.2.2.2 0 0 (by norm_num)

theorem integrable_weightedNormIntegrand_firstOrderOperator (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B)
    {f : ℂ → W} (hf : IsRapidlyDecaying f) : Integrable (weightedNormIntegrand 0 0 (firstOrderOperator γ B f)) :=
  integrable_weightedNormIntegrand_of_isRapidlyDecaying hT (fun p => isScaledDerivBounded_firstOrderOperator hT γ hB (hf p))

theorem isRapidlyDecaying_of_locally_eq_or_zero (hJ : ScaledJetCalculus) {f g : ℂ → W} (hf : IsRapidlyDecaying f)
    (hl : ∀ z, g =ᶠ[𝓝 z] f ∨ g =ᶠ[𝓝 z] 0) : IsRapidlyDecaying g := fun p =>
  ⟨fun z hz => by
    rcases hl z with e | e
    · exact (((hf p).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).congr_of_eventuallyEq e).contDiffWithinAt
    · exact ((contDiff_zero_fun.contDiffAt).congr_of_eventuallyEq e).contDiffWithinAt,
   fun k => by
    obtain ⟨C, hC⟩ := (hf p).scaledJetNormSq_le k
    refine ⟨C, fun z hz => ?_⟩
    rcases hl z with e | e
    · rw [(hJ W W W k).2.1 g f z e]; exact hC z hz
    · rw [(hJ W W W k).2.1 g 0 z e, scaledJetNormSq_zero]; exact (scaledJetNormSq_nonneg k f z).trans (hC z hz)⟩

end
end FirstOrderCoercivity
end MonopoleEquations
