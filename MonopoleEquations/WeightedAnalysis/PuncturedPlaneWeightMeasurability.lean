import MonopoleEquations.WeightedAnalysis.PuncturedPlaneJetWeightBounds
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace PuncturedPlaneJetWeights

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem measurableSet_half_le_norm : MeasurableSet {z : ℂ | 1 / 2 ≤ ‖z‖} :=
  measurableSet_le measurable_const measurable_norm

theorem half_le_norm_subset_puncturedPlane : {z : ℂ | 1 / 2 ≤ ‖z‖} ⊆ originComplement := by
  intro z hz h0
  simp only [Set.mem_ofPred_eq] at hz
  rw [Set.mem_singleton_iff] at h0
  rw [h0, norm_zero] at hz; linarith

theorem continuousOn_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f originComplement) (j : ℕ) : ContinuousOn (fun z => iteratedFDerivNorm j f z) originComplement := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) isOpen_puncturedPlane.uniqueDiffOn
  have h' : ContinuousOn (iteratedFDeriv ℝ j f) originComplement :=
    h.congr (fun z hz => (iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hz).symm)
  exact h'.norm

theorem exists_slowWeight_rpow_le_mul_exp [Fact ScaleFunctionsProperties] (p d : ℝ) (hpd : 0 < d ∨ (d = 0 ∧ p ≤ 0)) :
    ∃ K, 0 ≤ K ∧ ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → slowWeight z ^ (2 * p) ≤ K * Real.exp (d * ‖z‖) := by
  have hd0 : 0 ≤ d := by rcases hpd with h | h; exact h.le; exact h.1.ge
  by_cases hp : p ≤ 0
  · refine ⟨1, zero_le_one, fun z hz => ?_⟩
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_slowWeight z) (by linarith)).trans
      (Real.one_le_exp (by positivity))
  · replace hp := not_le.mp hp
    have hd : 0 < d := hpd.resolve_right fun h => by linarith [h.2]
    refine ⟨(2 * p / d) ^ (2 * p) * Real.exp (2 * d), by positivity, fun z hz => ?_⟩
    have h1 : slowWeight z ^ (2 * p) ≤ (2 + ‖z‖) ^ (2 * p) :=
      Real.rpow_le_rpow (by linarith [one_le_slowWeight z]) (slowWeight_le_two_add_norm z hz) (by linarith)
    have h2 := rpow_le_mul_exp (2 + ‖z‖) (2 * p) d (by positivity) (by linarith) hd
    have h3 : Real.exp (d * (2 + ‖z‖)) = Real.exp (2 * d) * Real.exp (d * ‖z‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3] at h2
    linarith [h1, h2, show (2 * p / d) ^ (2 * p) * (Real.exp (2 * d) * Real.exp (d * ‖z‖)) =
      (2 * p / d) ^ (2 * p) * Real.exp (2 * d) * Real.exp (d * ‖z‖) by ring]

end PuncturedPlaneJetWeights
end MonopoleEquations
