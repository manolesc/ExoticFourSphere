import MonopoleEquations.ExponentialDecay.SpectralGapSliceIntegralBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

lemma expBoundedOnLeftHalfPlane_clm_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : ℂ → A} {a : ℝ} {C : ℕ → ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane (1 / 2))) (L : A →L[ℝ] B) (h : ExpBoundedOnLeftHalfPlane a 0 C f) :
    ExpBoundedOnLeftHalfPlane a 0 (fun j => ‖L‖ * C j) (fun w => L (f w)) := by
  intro j w hw
  have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
  refine (iteratedFDerivNorm_clm_apply_le (isOpen_leftHalfPlane _) hf hw' L j).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h j w hw) (norm_nonneg _)

lemma iteratedFDerivNorm_congr_of_eqOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → A}
    (h : EqOn F G U) {w : ℂ} (hw : w ∈ U) (j : ℕ) : iteratedFDerivNorm j F w = iteratedFDerivNorm j G w := by
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hw j G, iteratedFDerivWithin_congr h hw]

end CylinderHigherDerivBounds
open PlanarFieldEquations CylinderHigherDerivBounds

theorem higgsBoundedOnHalfCylinder_holds [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorBoundedOnHalfCylinder] [Fact HiggsSpectralGap]
    [Fact DecayWithDecayingSource] [Fact LinearDbarInteriorEstimates] [Fact FrameChangeActionProperties] : HiggsBoundedOnHalfCylinder := by
  intro t₀ t' ht₀ ht' τ y u hg hs
  have hτ := hg.mem_unitInterval
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -, -, -, -, -, -, -, -, -, -, -, hAd, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : CylinderFrameFormulas) τ hτ u 0
  have ho := isOpen_leftHalfPlane (1 / 2)
  have hp1 : ∀ w ∈ leftHalfPlane (1 / 2), firstFiberPotential u w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (firstFiberPotential u (w + Real.pi * Complex.I)) := fun w hw => by
    show (u w).fst 1 = _
    rw [hs.isTwistPeriodic w hw]; exact (h6 _).1 1
  have hp3 : ∀ w ∈ leftHalfPlane (1 / 2), secondFiberPotential u w = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (secondFiberPotential u (w + Real.pi * Complex.I)) := fun w hw => by
    show (u w).fst 3 = _
    rw [hs.isTwistPeriodic w hw]; exact (h6 _).1 3
  have hperE : IsTwistPeriodic (diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge)) (1 / 2) (connectionPairOf u) := fun w hw =>
    gaugeAlgebraPair_ext (by simp [hp1 w hw]) (by simp [hp3 w hw])
  have hb : ContDiffOn ℝ ∞ (connectionPairOf u) (leftHalfPlane (1 / 2)) := connectionFirstThirdComponents.contDiff.comp_contDiffOn hs.contDiffOn
  have hbb : ContDiffOn ℝ ∞ (fiberPotentials u) (leftHalfPlane (1 / 2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).contDiff.comp_contDiffOn hb
  obtain ⟨C, -, hCb, -⟩ := hs.exists_expBoundedOnLeftHalfPlane
  have hC₀ : ExpBoundedOnLeftHalfPlane (-(1 / 10)) 0 _ (connectionPairOf u) :=
    expBoundedOnLeftHalfPlane_clm_apply hbb (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).symm.toContinuousLinearMap hCb
  obtain ⟨K, hKb, hKβ⟩ := expBoundedOnLeftHalfPlane_self_and_twistedDeriv complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (diagonalMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge)) (connectionPairOf u) _ (isCompatibleTwist_torusVector y hnG) diagonalMap_adjointAction_comm_complexStructure
    (diagonalMap_adjointAction_comm_bracket_torusVector y hnG (hAd y)) hb hperE hC₀ (hasExpBoundedDerivs_sourceTerm t₀ t' τ y u ht₀ ht' hg hs) (sliceSqNormIntegral_connectionPairOf_le_of_higgsSpectralGap hg hs.contDiffOn hp1 hp3)
  set eq := (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).toContinuousLinearMap
  have h1 : ExpBoundedOnLeftHalfPlane 0 0 (fun j => ‖eq‖ * K j) (fiberPotentials u) := expBoundedOnLeftHalfPlane_clm_apply hb eq hKb
  have hβ : ContDiffOn ℝ ∞ (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u)) (leftHalfPlane (1 / 2)) := contDiffOn_twistedDerivAlongImag ho hb _
  have h2 := expBoundedOnLeftHalfPlane_clm_apply hβ pairSnd hKβ
  have hEq : EqOn (twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential u)) (fun w => pairSnd (twistedDerivAlongImag (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u) w)) (leftHalfPlane (1 / 2)) :=
    fun x hx => (pairSnd_twistedDerivAlongImag_connectionPairOf ((contDiffAt_of_contDiffOn_of_mem ho hs.contDiffOn hx).differentiableAt (by simp)) y).symm
  refine ⟨fun j => max (‖eq‖ * K j) (‖pairSnd‖ * K j), fun j w hw => ?_, fun j w hw => ?_⟩
  · exact (h1 j w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
    rw [iteratedFDerivNorm_congr_of_eqOn ho hEq hw' j]
    exact (h2 j w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

instance instFactHiggsBoundedOnHalfCylinder
    [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorBoundedOnHalfCylinder] [Fact HiggsSpectralGap]
    [Fact DecayWithDecayingSource] [Fact LinearDbarInteriorEstimates] [Fact FrameChangeActionProperties] : Fact HiggsBoundedOnHalfCylinder := ⟨higgsBoundedOnHalfCylinder_holds⟩

end MonopoleEquations
