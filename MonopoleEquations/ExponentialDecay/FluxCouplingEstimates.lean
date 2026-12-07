import MonopoleEquations.ExponentialDecay.FluxConnectionCoordinates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem doubletCouplings_pos {t₀ t' : ℝ} (ht0 : 1 ≤ t₀) (ht' : 2 < t') (f : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' f := by
  rcases f with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem sq_div_le_couplingWeightedNormSq {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (η : SelfDualTensor GaugeAlgebra) (a : Fin 3) (β : GaugeAlgebraBasisIndex 2 2) :
    (η a β) ^ 2 / t β.factor ≤ couplingWeightedNormSq t η := by
  unfold couplingWeightedNormSq
  calc (η a β) ^ 2 / t β.factor ≤ ∑ β' : GaugeAlgebraBasisIndex 2 2, (η a β') ^ 2 / t β'.factor :=
        Finset.single_le_sum (f := fun β' : GaugeAlgebraBasisIndex 2 2 => (η a β') ^ 2 / t β'.factor)
          (fun β' _ => div_nonneg (sq_nonneg _) (ht _).le) (Finset.mem_univ β)
    _ ≤ ∑ a' : Fin 3, ∑ β' : GaugeAlgebraBasisIndex 2 2, (η a' β') ^ 2 / t β'.factor :=
        Finset.single_le_sum (f := fun a' : Fin 3 => ∑ β' : GaugeAlgebraBasisIndex 2 2, (η a' β') ^ 2 / t β'.factor)
          (fun a' _ => Finset.sum_nonneg fun β' _ => div_nonneg (sq_nonneg _) (ht _).le) (Finset.mem_univ a)

theorem sq_antiSelfDualFieldStrength_div_le_defectDensity {t₀ t' : ℝ} (ht0 : 1 ≤ t₀) (ht' : 2 < t') (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) (β : GaugeAlgebraBasisIndex 2 2) :
    (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 β) ^ 2 / doubletCouplings t₀ t' β.factor ≤ planarDefectDensity t₀ t' m c z := by
  unfold planarDefectDensity
  have h1 := sq_div_le_couplingWeightedNormSq (doubletCouplings_pos ht0 ht') (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) 1 β
  have h2 := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (c z).snd).2 ht0 ht'.le
  have h3 : 0 ≤ 2 * ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 := by positivity
  have h4 : 0 ≤ (‖(c z).snd‖ ^ 2 + 3 / 4 * m.scalarCurvature z) ^ 2 / 3 := by positivity
  linarith

theorem rpow_sub_one_mul_rpow_eq_div {r k C : ℝ} (hr : 0 < r) :
    r ^ (k - 1) * (C * r ^ (1 / 10 + 0 - k)) = C * r ^ (1 / 10 : ℝ) / r := by
  have e : r ^ (k - 1) * r ^ (1 / 10 + 0 - k) = r ^ (1 / 10 : ℝ) / r := by
    rw [← Real.rpow_add hr, ← Real.rpow_sub_one hr.ne']; ring_nf
  calc r ^ (k - 1) * (C * r ^ (1 / 10 + 0 - k)) = C * (r ^ (k - 1) * r ^ (1 / 10 + 0 - k)) := by ring
    _ = _ := by rw [e]; ring

theorem mem_puncturedPlane {z : ℂ} (hz : z ≠ 0) : z ∈ puncturedPlane := hz

end FluxCutoffIntegration
end MonopoleEquations
