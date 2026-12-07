import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedConfigurationReflection
open PlanarFieldEquations

def negConjIsometryEquiv : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)

theorem negConjIsometryEquiv_apply (z : ℂ) : negConjIsometryEquiv z = negConj z := rfl

theorem negConj_negConj (z : ℂ) : negConj (negConj z) = z := by simp [negConj]

theorem norm_negConj (z : ℂ) : ‖negConj z‖ = ‖z‖ := by simp [negConj]

theorem negConj_ne_zero (z : ℂ) (hz : z ≠ 0) : negConj z ≠ 0 := by
  intro h; apply hz; simpa [negConj] using h

theorem negConj_neg (z : ℂ) : negConj (-z) = -negConj z := by simp [negConj]

theorem coshWeight_negConj (z : ℂ) : coshWeight (negConj z) = coshWeight z := by simp [coshWeight, negConj, Real.cosh_neg]

theorem iteratedFDerivNorm_comp_negConj {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : A ≃ₗᵢ[ℝ] B) (f : ℂ → A) (j : ℕ) (z : ℂ) :
    iteratedFDerivNorm j (fun w => M (f (negConj w))) z = iteratedFDerivNorm j f (negConj z) := by
  have : (fun w => M (f (negConj w))) = (M ∘ f) ∘ negConjIsometryEquiv := rfl
  simp only [iteratedFDerivNorm]
  rw [this, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  rfl

theorem scaledDerivBoundNearOrigin_comp_negConj {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : A ≃ₗᵢ[ℝ] B) {f : ℂ → A} {a : ℝ} {j : ℕ} {C : ℝ} (h : ScaledDerivBoundNearOrigin a j C f) :
    ScaledDerivBoundNearOrigin a j C (fun w => M (f (negConj w))) := by
  intro z hz h1
  rw [iteratedFDerivNorm_comp_negConj, ← norm_negConj z]
  exact h _ (negConj_ne_zero z hz) (by rwa [norm_negConj])

theorem measurePreserving_negConjIsometryEquiv : MeasurePreserving negConjIsometryEquiv := negConjIsometryEquiv.measurePreserving

theorem weightedL2BoundAwayFromOrigin_comp_negConj {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : A ≃ₗᵢ[ℝ] B) {f : ℂ → A} {d : ℝ} {j : ℕ} {C : ℝ} (h : WeightedL2BoundAwayFromOrigin d j C f) :
    WeightedL2BoundAwayFromOrigin d j C (fun w => M (f (negConj w))) := by
  have hS : negConjIsometryEquiv ⁻¹' {z : ℂ | 1 / 2 ≤ ‖z‖} = {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    ext z; simp [negConjIsometryEquiv_apply, norm_negConj]
  have he : MeasurableEmbedding negConjIsometryEquiv := negConjIsometryEquiv.toHomeomorph.measurableEmbedding
  have hfun : (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun w => M (f (negConj w))) z ^ 2) =
      (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) ∘ negConjIsometryEquiv := by
    funext z; simp only [Function.comp, negConjIsometryEquiv_apply, iteratedFDerivNorm_comp_negConj, coshWeight_negConj, norm_negConj]
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hfun, ← hS]
    exact (measurePreserving_negConjIsometryEquiv.integrableOn_comp_preimage he).2 h1
  · rw [hfun]
    have := measurePreserving_negConjIsometryEquiv.setIntegral_preimage_emb he (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2)
      {z : ℂ | 1 / 2 ≤ ‖z‖}
    rw [hS] at this
    exact this.le.trans h2

end WeightedConfigurationReflection
end MonopoleEquations
