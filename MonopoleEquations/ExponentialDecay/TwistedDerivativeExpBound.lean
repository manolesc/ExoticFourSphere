import MonopoleEquations.ExponentialDecay.PointwiseBoundsFromSliceIntegrals
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma iteratedFDerivNorm_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (w : ℂ) : iteratedFDerivNorm 0 f w = ‖f w‖ := by
  simp [iteratedFDerivNorm]

theorem expBoundedOnLeftHalfPlane_twistedDerivAlongImag [Fact DecayWithDecayingSource] [Fact LinearDbarInteriorEstimates] (J Y n : E →L[ℝ] E) (b : ℂ → E) (C₀ : ℕ → ℝ) (hT : IsCompatibleTwist J Y n)
    (hnJ : ∀ v, n (J v) = J (n v)) (hnY : ∀ v, n (Y v) = Y (n v)) (hb : ContDiffOn ℝ ∞ b (leftHalfPlane (1 / 2)))
    (hper : IsTwistPeriodic n (1 / 2) b) (hC₀ : ExpBoundedOnLeftHalfPlane (-(1 / 10)) 0 C₀ b) (hg : HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (sourceTerm J Y b))
    (hgap : ∀ s < 0, (1 / 2) ^ 2 * sliceSqNormIntegral (twistedDerivAlongImag Y b) s ≤ sliceSqNormIntegral (twistedDerivAlongImag Y (twistedDerivAlongImag Y b)) s) :
    ∃ C : ℕ → ℝ, ExpBoundedOnLeftHalfPlane (1 / 3) 0 C (twistedDerivAlongImag Y b) := by
  have ho := isOpen_leftHalfPlane (1 / 2)
  obtain ⟨Cn, hCn0, hCn⟩ := sliceSqNormIntegral_twistedDerivAlongImag_le_exp J Y n b C₀ hT hnJ hnY hb hper hC₀ hg hgap
  have hρE : HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (twistedDerivAlongImag Y (sourceTerm J Y b)) := hg.hasExpBoundedDerivs_twistedDerivAlongImag (isOpen_leftHalfPlane _) Y
  obtain ⟨-, Kρ, hKρ⟩ := hρE
  have hK' : ∀ i, ∀ w ∈ leftHalfPlane (-1), iteratedFDerivNorm i (twistedDerivAlongImag Y (sourceTerm J Y b)) w ≤ max (Kρ i) 0 * Real.exp (1 / 3 * w.re) :=
    fun i w hw => (hKρ i w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hp := norm_add_pi_mul_I_of_isTwistPeriodic hT.inner_twist_twist (isTwistPeriodic_zero_of_half (isTwistPeriodic_twistedDerivAlongImag hb n Y hnY hper))
  have hC₀' := expBoundedOnLeftHalfPlane_max_zero hC₀
  have key : ∀ j, ∃ c, ∀ w : ℂ, w.re ≤ 0 → iteratedFDerivNorm j (twistedDerivAlongImag Y b) w ≤ c * Real.exp (1 / 3 * w.re) := by
    intro j
    obtain ⟨ci, hci⟩ := iteratedFDerivNorm_le_exp_of_sliceSqNormIntegral_le J Y hT.isOrthogonalComplexStructure (twistedDerivAlongImag Y b) (twistedDerivAlongImag Y (sourceTerm J Y b)) Cn (fun i => max (Kρ i) 0) j
      (contDiffOn_twistedDerivAlongImag ho hb Y) (contDiffOn_twistedDerivAlongImag ho (contDiffOn_sourceTerm ho hb J Y) Y) (derivAlongReal_twistedDerivAlongImag_eq ho hb J Y hT.complexStructure_comm) hp hCn hCn0 hK'
      (fun i => le_max_right _ _)
    set S := max (C₀ (j + 1)) 0 + ‖Y‖ * max (C₀ j) 0
    have hS : 0 ≤ S := add_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
    refine ⟨max ci (S * Real.exp (3 / 10) * Real.exp 1), fun w hw => ?_⟩
    rcases le_or_gt w.re (-3) with h3 | h3
    · exact (hci w h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
      have h1 := iteratedFDerivNorm_twistedDerivAlongImag_le ho hb hw' Y j
      have hA := hC₀' (j + 1) w hw
      have hB := hC₀' j w hw
      have he : Real.exp (-(1 / 10) * w.re) ≤ Real.exp (3 / 10) := Real.exp_le_exp.2 (by linarith)
      have h2 : iteratedFDerivNorm j (twistedDerivAlongImag Y b) w ≤ S * Real.exp (3 / 10) := by
        refine h1.trans ?_
        have := add_le_add hA (mul_le_mul_of_nonneg_left hB (norm_nonneg Y))
        refine this.trans ?_
        have : max (C₀ (j + 1)) 0 * Real.exp (-(1 / 10) * w.re) + ‖Y‖ * (max (C₀ j) 0 * Real.exp (-(1 / 10) * w.re))
            = S * Real.exp (-(1 / 10) * w.re) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left he hS
      have h4 : 1 ≤ Real.exp 1 * Real.exp (1 / 3 * w.re) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc iteratedFDerivNorm j (twistedDerivAlongImag Y b) w ≤ S * Real.exp (3 / 10) := h2
        _ ≤ S * Real.exp (3 / 10) * (Real.exp 1 * Real.exp (1 / 3 * w.re)) :=
          le_mul_of_one_le_right (by positivity) h4
        _ = S * Real.exp (3 / 10) * Real.exp 1 * Real.exp (1 / 3 * w.re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  choose C hC using key
  exact ⟨C, fun j w hw => hC j w hw⟩

end
end CylinderHigherDerivBounds
end MonopoleEquations
