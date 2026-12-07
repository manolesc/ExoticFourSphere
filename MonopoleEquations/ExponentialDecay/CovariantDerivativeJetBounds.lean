import MonopoleEquations.ExponentialDecay.PositiveSpinorConnection
import MonopoleEquations.ExponentialDecay.IntegralLinearLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem norm_covariantDerivs_le_of_fieldJetBound {z₀ : ℂ} {c : ℂ → FieldSpace} {T : ℝ} {x : RealFourSpace} (h : (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) :
    ‖liftedSpinor c x‖ ≤ T ∧
    (∀ i, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (liftedSpinor c) x‖ ≤ T ^ 2) ∧
    (∀ i j, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
      (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) j (liftedSpinor c)) x‖ ≤ T ^ 3) ∧
    (∀ i k j, ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
      (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) k
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) j (liftedSpinor c))) x‖ ≤ T ^ 4) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i k j => ?_⟩
  · simpa [iteratedCovariantDerivAlong, localConfigurationOnDisc] using h.spinor_jetLe [] (by simp)
  · simpa [iteratedCovariantDerivAlong, localConfigurationOnDisc] using h.spinor_jetLe [i] (by simp)
  · simpa [iteratedCovariantDerivAlong, localConfigurationOnDisc] using h.spinor_jetLe [i, j] (by simp)
  · simpa [iteratedCovariantDerivAlong, localConfigurationOnDisc] using h.spinor_jetLe [i, k, j] (by simp)

theorem pow_le_one_add_pow_four {T : ℝ} (hT : 0 ≤ T) : T ≤ (1 + T) ^ 4 ∧ T ^ 2 ≤ (1 + T) ^ 4 ∧
    T ^ 3 ≤ (1 + T) ^ 4 ∧ T ^ 4 ≤ (1 + T) ^ 4 ∧ 1 ≤ (1 + T) ^ 4 := by
  have h1 : 1 ≤ 1 + T := by linarith
  have hk : ∀ k ≤ 4, T ^ k ≤ (1 + T) ^ 4 := fun k hk =>
    (pow_le_pow_left₀ hT (by linarith) k).trans (pow_le_pow_right₀ h1 hk)
  refine ⟨by simpa using hk 1 (by norm_num), hk 2 (by norm_num), hk 3 (by norm_num),
    hk 4 le_rfl, one_le_pow₀ h1⟩

theorem norm_positiveSpinorDerivs_le_of_fieldJetBound [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (hcomm : CovariantDerivCommutatorIdentities) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ (i : Fin 4) (z v w : ℂ), ‖spinConnectionCoeffs i z‖ ≤ Cs ∧ ‖fderiv ℝ (spinConnectionCoeffs i) z v‖ ≤ Cs * ‖v‖ ∧
      ‖fderiv ℝ (fun y => fderiv ℝ (spinConnectionCoeffs i) y v) z w‖ ≤ Cs * ‖v‖ * ‖w‖)
    {z₀ : ℂ} {c : ℂ → FieldSpace} {T : ℝ} (hT : 0 ≤ T) (hok : (localConfigurationOnDisc z₀ c).IsSmooth)
    {x : RealFourSpace} (hx : planeComplexCoord x ∈ ball z₀ 5) (hj : (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) (i j : Fin 4) :
    ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c) x‖ ≤
        4 * (1 + Cs) * (1 + T) ^ 4 ∧
    ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c)) x‖ ≤
        4 * (1 + Cs) * (1 + T) ^ 4 ∧
    ‖covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (liftedPotential c)) i
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) j (liftedSpinor c))) x‖ ≤
        4 * (1 + Cs) * (1 + T) ^ 4 := by
  obtain ⟨j0, j1, j2, j3⟩ := norm_covariantDerivs_le_of_fieldJetBound hj
  obtain ⟨p1, p2, p3, p4, p0⟩ := pow_le_one_add_pow_four hT
  set P := (1 + T) ^ 4 with hPdef
  have hv := norm_frameBaseDirections_le_one i
  have hv0 : 0 ≤ ‖frameBaseDirections i‖ := norm_nonneg _
  obtain ⟨s0, -, -⟩ := hCs j (planeComplexCoord x) (frameBaseDirections i) (frameBaseDirections i)
  have s1 : ‖fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord x) (frameBaseDirections i)‖ ≤ Cs :=
    (hCs j (planeComplexCoord x) (frameBaseDirections i) (frameBaseDirections i)).2.1.trans (mul_le_of_le_one_right hCs0 hv)
  have s2 : ‖fderiv ℝ (fun y => fderiv ℝ (spinConnectionCoeffs j) y (frameBaseDirections i)) (planeComplexCoord x) (frameBaseDirections i)‖ ≤ Cs :=
    (hCs j (planeComplexCoord x) (frameBaseDirections i) (frameBaseDirections i)).2.2.trans (by
      rw [mul_assoc]; exact mul_le_of_le_one_right hCs0 (mul_le_one₀ hv hv0 hv))
  have qn := norm_quaternionMul QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hU := isOpen_preimage_complexCoord_ball z₀
  have hx' : x ∈ planeComplexCoord ⁻¹' ball z₀ 5 := hx
  have he : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.IsSmoothOn (planeComplexCoord ⁻¹' ball z₀ 5) := hok.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.potential_contDiffOn
  have hΦ : ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' ball z₀ 5) := hok.spinor_contDiffOn
  have m1 : ∀ (a b u vn : ℝ), 0 ≤ u → a ≤ Cs → vn ≤ b → b ≤ u → 0 ≤ vn →
      a * vn ≤ Cs * u := fun a b u vn hu ha hb hbu hv0 =>
    (mul_le_mul ha (hb.trans hbu) hv0 hCs0)
  have hP0 : 0 ≤ P := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [covariantDerivAlong_positiveSpinorConnection_eq hW hLA]
    refine (norm_add_le _ _).trans ?_
    rw [qn]
    have := m1 _ _ P _ hP0 s0 j0 p1 (norm_nonneg _)
    have := j1 j
    nlinarith
  · rw [covariantDerivAlong_gauge_positiveSpinor_eq hW hLA z₀ hU he hA hΦ hcomm i j hx']
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    simp only [qn]
    have := m1 _ _ P _ hP0 s1 j0 p1 (norm_nonneg _)
    have := m1 _ _ P _ hP0 s0 (j1 i) p2 (norm_nonneg _)
    have := j2 i j
    nlinarith
  · rw [covariantDerivAlong_gauge_twice_positiveSpinor_eq hW hLA z₀ hU he hA hΦ hcomm i j hx']
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    refine (add_le_add (add_le_add le_rfl (norm_add_le _ _)) le_rfl).trans ?_
    simp only [qn]
    have := m1 _ _ P _ hP0 s2 j0 p1 (norm_nonneg _)
    have := m1 _ _ P _ hP0 s1 (j1 i) p2 (norm_nonneg _)
    have := m1 _ _ P _ hP0 s0 (j2 i i) p3 (norm_nonneg _)
    have := j3 i i j
    nlinarith

end SpinConnectionCoefficientBounds
end MonopoleEquations
