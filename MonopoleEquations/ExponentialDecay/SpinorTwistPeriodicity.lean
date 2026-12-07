import MonopoleEquations.ExponentialDecay.IteratedDerivNormAndPeriodicIntegrals
import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

abbrev MatterSpaceEnd : Type := MatterSpace →L[ℝ] MatterSpace
def twistOperator : MatterSpaceEnd := -(bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge)
def basePotentialCoupling : GaugeAlgebra →L[ℝ] MatterSpaceEnd := (ContinuousLinearMap.mul ℝ MatterSpaceEnd (imaginaryUnitAction 1)).comp infinitesimalRepresentation
def fiberPotentialCoupling : GaugeAlgebra × GaugeAlgebra →L[ℝ] MatterSpaceEnd :=
  ((ContinuousLinearMap.mul ℝ MatterSpaceEnd (imaginaryUnitAction 0)).comp infinitesimalRepresentation).comp (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra) +
  ((ContinuousLinearMap.mul ℝ MatterSpaceEnd (imaginaryUnitAction 2)).comp infinitesimalRepresentation).comp (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)
def halfIdentity : MatterSpaceEnd := (1 / 2 : ℝ) • (1 : MatterSpaceEnd)
def halfImaginaryUnit : MatterSpaceEnd := (1 / 2 : ℝ) • imaginaryUnitAction 1
def rescaledSpinorPotential (τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) (w : ℂ) : MatterSpaceEnd :=
  basePotentialCoupling (shiftedPotentialIm τ y u w) + Real.exp ((cylinderMetric τ).logConformalFactor w) • fiberPotentialCoupling (fiberPotentials u w)
def spinorPotential (τ : ℝ) (u : ℂ → FieldSpace) (w : ℂ) : MatterSpaceEnd :=
  basePotentialCoupling (potentialIm (cylinderMetric τ) u w) - derivAlongReal (logConformalWarpProduct (cylinderMetric τ)) w • halfIdentity + derivAlongImag (logConformalWarpProduct (cylinderMetric τ)) w • halfImaginaryUnit + Real.exp ((cylinderMetric τ).logConformalFactor w) • fiberPotentialCoupling (fiberPotentials u w)
def rescaledSpinor (τ : ℝ) (u : ℂ → FieldSpace) (w : ℂ) : MatterSpace := Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) • spinorField u w

lemma imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
lemma star_imaginaryUnits_one : star (imaginaryUnits 1) = -imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits]

lemma isCompatibleTwist_and_twistOperator_comm_imaginaryUnitAction (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hL : RepresentationBracketIdentities) (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) :
    IsCompatibleTwist (imaginaryUnitAction 1) (infinitesimalRepresentation (torusVector y)) twistOperator ∧ ∀ v, twistOperator (imaginaryUnitAction 1 v) = imaginaryUnitAction 1 (twistOperator v) := by
  have hV' : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := hV
  have hLF := hL 2 2 _ bifundamentalDoubletFirstRep hV'
  have hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.1
  refine ⟨⟨⟨fun v => ?_, fun v w => ?_⟩, fun v w => ?_, fun v w => ?_, fun v => ?_⟩, fun v => ?_⟩
  · simp only [imaginaryUnitAction]
    rw [← ContinuousLinearMap.mul_apply, ← hV'.quaternionMul_mul, imaginaryUnits_one_mul_self, map_neg, hV'.quaternionMul_one]; simp
  · simp only [imaginaryUnitAction]
    rw [hV'.inner_quaternionMul_left, star_imaginaryUnits_one, map_neg]; simp [inner_neg_right]
  · exact hLF.inner_infinitesimalAction_eq_neg _ _ _
  · simp only [twistOperator, ContinuousLinearMap.neg_apply, inner_neg_neg]
    rw [hV'.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hV'.groupAction_mul, Unitary.star_mul_self_of_mem hnG,
      hV'.groupAction_one]; rfl
  · simp only [imaginaryUnitAction]
    rw [← ContinuousLinearMap.mul_apply, ← hLF.infinitesimalAction_commute_quaternionMul]; rfl
  · simp only [twistOperator, imaginaryUnitAction, ContinuousLinearMap.neg_apply, map_neg]
    rw [← ContinuousLinearMap.mul_apply, hV'.groupAction_commute_quaternionMul]; rfl

lemma isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const

lemma cylinderMetric_isSmoothPositiveOn_univ (hC : CylinderChartProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (cylinderMetric τ).IsSmoothPositiveOn Set.univ :=
  ((hC.1 τ hτ).1).isSmoothPositiveOn_source

lemma derivAlongReal_spinorField_sub_eq_spinorPotential (hE : FieldEquationsCoordFormulas) (hC : CylinderChartProperties) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {w : ℂ} (hw : w ∈ leftHalfPlane (1 / 2)) :
    derivAlongReal (spinorField u) w - imaginaryUnitAction 1 (derivAlongImag (spinorField u) w) = spinorPotential τ u w (spinorField u w) := by
  have hd : DifferentiableAt ℝ u w :=
    (hu.contDiffOn.contDiffAt ((isOpen_leftHalfPlane _).mem_nhds hw)).differentiableAt (by simp)
  have h := (hE (cylinderMetric τ) Set.univ (cylinderMetric_isSmoothPositiveOn_univ hC hτ) (doubletCouplings t₀ t') u w trivial hd).1
  rw [hu.fieldEquations_eq_zero w hw] at h
  have hAt := hu.potentialRe_eq_zero w hw
  simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, hAt] at h
  have h0 : WithLp.snd (0 : EquationSpace) = (0 : MatterSpace) := rfl
  rw [h0, smul_zero] at h
  simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero, map_add] at h
  simp [spinorPotential, basePotentialCoupling, fiberPotentialCoupling, halfIdentity, halfImaginaryUnit, fiberPotentials]
  linear_combination (norm := module) (-1 : ℝ) • h

lemma contDiff_logConformalWarpProduct (hC : CylinderChartProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (logConformalWarpProduct (cylinderMetric τ)) := by
  have hs := cylinderMetric_isSmoothPositiveOn_univ hC hτ
  have hσ : ContDiff ℝ ∞ (cylinderMetric τ).logConformalFactor := contDiffOn_univ.1 hs.contDiffOn_logConformalFactor
  have hP : ContDiff ℝ ∞ (cylinderMetric τ).firstFiberWarp := contDiffOn_univ.1 hs.contDiffOn_firstFiberWarp
  have hQ : ContDiff ℝ ∞ (cylinderMetric τ).secondFiberWarp := contDiffOn_univ.1 hs.contDiffOn_secondFiberWarp
  have hW : ContDiff ℝ ∞ (cylinderMetric τ).fiberWarpProduct := hP.mul hQ
  have hpos : ∀ w, (cylinderMetric τ).fiberWarpProduct w ≠ 0 := fun w => by
    have := hs.fiberWarps_pos w trivial
    exact (mul_pos this.1 this.2).ne'
  exact hσ.add (hW.log hpos)

lemma differentiableAt_spinorField {u : ℂ → FieldSpace} {w : ℂ} (hd : DifferentiableAt ℝ u w) : DifferentiableAt ℝ (spinorField u) w :=
  ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt).comp w hd

lemma derivAlong_rescaledSpinor_eq (hC : CylinderChartProperties) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {w : ℂ} (hw : w ∈ leftHalfPlane (1 / 2)) :
    derivAlongReal (rescaledSpinor τ u) w = Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) • derivAlongReal (spinorField u) w +
      (Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) * (derivAlongReal (logConformalWarpProduct (cylinderMetric τ)) w / 2)) • spinorField u w ∧
    derivAlongImag (rescaledSpinor τ u) w = Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) • derivAlongImag (spinorField u) w +
      (Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) * (derivAlongImag (logConformalWarpProduct (cylinderMetric τ)) w / 2)) • spinorField u w := by
  have hd : DifferentiableAt ℝ u w :=
    (hu.contDiffOn.contDiffAt ((isOpen_leftHalfPlane _).mem_nhds hw)).differentiableAt (by simp)
  have hL : HasFDerivAt (logConformalWarpProduct (cylinderMetric τ)) (fderiv ℝ (logConformalWarpProduct (cylinderMetric τ)) w) w :=
    ((contDiff_logConformalWarpProduct hC hτ).differentiable (by simp) w).hasFDerivAt
  have hE : HasFDerivAt (fun x => Real.exp (logConformalWarpProduct (cylinderMetric τ) x / 2))
      (Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) • ((1 / 2 : ℝ) • fderiv ℝ (logConformalWarpProduct (cylinderMetric τ)) w)) w := by
    have h1 := (hL.const_mul (1 / 2 : ℝ)).exp
    have e : (fun x => Real.exp (logConformalWarpProduct (cylinderMetric τ) x / 2)) = fun x => Real.exp (1 / 2 * logConformalWarpProduct (cylinderMetric τ) x) := by
      funext x; ring_nf
    rw [e, show logConformalWarpProduct (cylinderMetric τ) w / 2 = 1 / 2 * logConformalWarpProduct (cylinderMetric τ) w by ring]; exact h1
  have hΦ := (differentiableAt_spinorField hd).hasFDerivAt
  have hF := hE.smul hΦ
  have hF' : fderiv ℝ (rescaledSpinor τ u) w = _ := hF.fderiv
  constructor
  · simp only [derivAlongReal]; rw [hF']
    simp [ContinuousLinearMap.smulRight_apply]
    congr 1; ring
  · simp only [derivAlongImag]; rw [hF']
    simp [ContinuousLinearMap.smulRight_apply]
    congr 1; ring

lemma potentialIm_cylinderMetric_eq_sub_torusVector (τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) (w : ℂ) : potentialIm (cylinderMetric τ) u w = shiftedPotentialIm τ y u w - torusVector y := by
  simp [shiftedPotentialIm]

lemma derivAlongReal_rescaledSpinor_eq (hE : FieldEquationsCoordFormulas) (hC : CylinderChartProperties) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {w : ℂ} (hw : w ∈ leftHalfPlane (1 / 2)) :
    derivAlongReal (rescaledSpinor τ u) w = imaginaryUnitAction 1 (twistedDerivAlongImag (infinitesimalRepresentation (torusVector y)) (rescaledSpinor τ u) w) + rescaledSpinorPotential τ y u w (rescaledSpinor τ u w) := by
  have h1 := derivAlongReal_spinorField_sub_eq_spinorPotential hE hC hτ hu hw
  obtain ⟨ht, hh⟩ := derivAlong_rescaledSpinor_eq hC hτ hu hw
  simp only [twistedDerivAlongImag, ht, hh, rescaledSpinorPotential, rescaledSpinor]
  simp only [spinorPotential, potentialIm_cylinderMetric_eq_sub_torusVector τ y u w] at h1
  simp [basePotentialCoupling, fiberPotentialCoupling, halfIdentity, halfImaginaryUnit, fiberPotentials, map_sub] at h1 ⊢
  linear_combination (norm := module) Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) • h1

lemma exp_add_pi_mul_I (w : ℂ) : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma logConformalWarpProduct_add_pi_mul_I (τ : ℝ) (w : ℂ) : logConformalWarpProduct (cylinderMetric τ) (w + Real.pi * Complex.I) = logConformalWarpProduct (cylinderMetric τ) w := by
  simp only [logConformalWarpProduct, cylinderMetric, WarpedMetric.fiberWarpProduct, exp_add_pi_mul_I]
  simp [warpedMetric, radialCutoff, Real.cosh_neg]

lemma spinorField_eq_twistOperator_spinorField_add_pi_mul_I (hCF : CylinderFrameFormulas) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {w : ℂ} (hw : w ∈ leftHalfPlane (1 / 2)) :
    spinorField u w = twistOperator (spinorField u (w + Real.pi * Complex.I)) := by
  have h := hu.isTwistPeriodic w hw
  have hk := ((hCF τ hτ u w).2.2.2.2.2.1 (u (w + Real.pi * Complex.I))).2
  simp only [spinorField, twistOperator, ContinuousLinearMap.neg_apply]
  rw [h, hk]

lemma norm_twistOperator (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hL : RepresentationBracketIdentities) (hA : FrameChangeActionProperties) (v : MatterSpace) : ‖twistOperator v‖ = ‖v‖ := by
  have := ((isCompatibleTwist_and_twistOperator_comm_imaginaryUnitAction hV hL hA 0).1.inner_twist_twist v v)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have h1 := norm_nonneg (twistOperator v); have h2 := norm_nonneg v
  nlinarith [sq_nonneg (‖twistOperator v‖ - ‖v‖), sq_nonneg (‖twistOperator v‖ + ‖v‖)]

lemma isTwistPeriodic_rescaledSpinor (hCF : CylinderFrameFormulas) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) : IsTwistPeriodic twistOperator 0 (rescaledSpinor τ u) := by
  intro w hw
  have hw' : w ∈ leftHalfPlane (1 / 2) := by simp only [leftHalfPlane, Set.mem_setOf_eq] at hw ⊢; linarith
  simp only [rescaledSpinor]
  rw [spinorField_eq_twistOperator_spinorField_add_pi_mul_I hCF hτ hu hw', logConformalWarpProduct_add_pi_mul_I, map_smul]

end SpinorFieldDecay
end MonopoleEquations
