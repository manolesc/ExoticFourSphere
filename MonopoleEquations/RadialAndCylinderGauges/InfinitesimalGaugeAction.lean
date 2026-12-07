import MonopoleEquations.RadialAndCylinderGauges.WeightedConfigurationGaugeInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

def insertFirstFiberComponent : GaugeAlgebra →L[ℝ] FieldSpace :=
  orthogonalSumProd ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => GaugeAlgebra)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => GaugeAlgebra) 1) 0
def insertSecondFiberComponent : GaugeAlgebra →L[ℝ] FieldSpace :=
  orthogonalSumProd ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => GaugeAlgebra)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => GaugeAlgebra) 3) 0
def insertSpinorComponent : MatterSpace →L[ℝ] FieldSpace := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ MatterSpace)
theorem insertFirstFiberComponent_fst_apply (a : GaugeAlgebra) (i : Fin 4) : (insertFirstFiberComponent a).fst i = (Pi.single (1 : Fin 4) a : Fin 4 → GaugeAlgebra) i := rfl
theorem insertSecondFiberComponent_fst_apply (a : GaugeAlgebra) (i : Fin 4) : (insertSecondFiberComponent a).fst i = (Pi.single (3 : Fin 4) a : Fin 4 → GaugeAlgebra) i := rfl
theorem insertSpinorComponent_fst_apply (a : MatterSpace) (i : Fin 4) : (insertSpinorComponent a).fst i = 0 := rfl
theorem insertFirstFiberComponent_snd (a : GaugeAlgebra) : (insertFirstFiberComponent a).snd = 0 := rfl
theorem insertSecondFiberComponent_snd (a : GaugeAlgebra) : (insertSecondFiberComponent a).snd = 0 := rfl
theorem insertSpinorComponent_snd (a : MatterSpace) : (insertSpinorComponent a).snd = a := rfl

theorem fieldSpace_toLp_fst (a : CotangentTensor GaugeAlgebra) (b : MatterSpace) : (WithLp.toLp 2 (a, b) : FieldSpace).fst = a := rfl
theorem toLp_snd_fieldSpace (a : CotangentTensor GaugeAlgebra) (b : MatterSpace) : (WithLp.toLp 2 (a, b) : FieldSpace).snd = b := rfl

def infinitesimalGaugeAction (m : WarpedMetric) (c : ℂ → FieldSpace) (ξ : ℂ → GaugeAlgebra) (z : ℂ) : FieldSpace :=
  Real.exp (-m.logConformalFactor z) • (insertTComponent (-adjointCovDerivRe m c ξ z) + insertHComponent (-adjointCovDerivIm m c ξ z)) + insertFirstFiberComponent (-InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (ξ z)) +
    insertSecondFiberComponent (-InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (ξ z)) + insertSpinorComponent (infinitesimalRepresentation (ξ z) (spinorField c z))

section
variable (m : WarpedMetric) (c : ℂ → FieldSpace) (ξ : ℂ → GaugeAlgebra) (z : ℂ)
theorem potentialRe_infinitesimalGaugeAction : potentialRe m (infinitesimalGaugeAction m c ξ) z = -adjointCovDerivRe m c ξ z := by
  have he : Real.exp (m.logConformalFactor z) * Real.exp (-m.logConformalFactor z) = 1 := by rw [← Real.exp_add]; simp
  simp [potentialRe, infinitesimalGaugeAction, insertTComponent_fst, insertHComponent_fst_apply, insertFirstFiberComponent_fst_apply, insertSecondFiberComponent_fst_apply, insertSpinorComponent_fst_apply, smul_smul, he]
theorem potentialIm_infinitesimalGaugeAction : potentialIm m (infinitesimalGaugeAction m c ξ) z = -adjointCovDerivIm m c ξ z := by
  have he : Real.exp (m.logConformalFactor z) * Real.exp (-m.logConformalFactor z) = 1 := by rw [← Real.exp_add]; simp
  simp [potentialIm, infinitesimalGaugeAction, insertTComponent_fst, insertHComponent_fst_apply, insertFirstFiberComponent_fst_apply, insertSecondFiberComponent_fst_apply, insertSpinorComponent_fst_apply, smul_smul, he]
theorem firstFiberPotential_infinitesimalGaugeAction : firstFiberPotential (infinitesimalGaugeAction m c ξ) z = -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (ξ z) := by
  simp [firstFiberPotential, infinitesimalGaugeAction, insertTComponent_fst, insertHComponent_fst_apply, insertFirstFiberComponent_fst_apply, insertSecondFiberComponent_fst_apply, insertSpinorComponent_fst_apply]
theorem secondFiberPotential_infinitesimalGaugeAction : secondFiberPotential (infinitesimalGaugeAction m c ξ) z = -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (ξ z) := by
  simp [secondFiberPotential, infinitesimalGaugeAction, insertTComponent_fst, insertHComponent_fst_apply, insertFirstFiberComponent_fst_apply, insertSecondFiberComponent_fst_apply, insertSpinorComponent_fst_apply]
theorem spinorField_infinitesimalGaugeAction : spinorField (infinitesimalGaugeAction m c ξ) z = infinitesimalRepresentation (ξ z) (spinorField c z) := by
  simp [spinorField, infinitesimalGaugeAction, insertTComponent_snd, insertHComponent_snd, insertFirstFiberComponent_snd, insertSecondFiberComponent_snd, insertSpinorComponent_snd]
end

theorem infinitesimalGaugeAction_eq_formula [Fact LinearizationCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra}
    (hc : ContDiffOn ℝ ∞ c U) (hξ : ContDiffOn ℝ ∞ ξ U) {z : ℂ} (hz : z ∈ U) : planarInfinitesimalGaugeAction m c ξ z = infinitesimalGaugeAction m c ξ z := by
  have hcd : DifferentiableAt ℝ c z := (hc.differentiableOn (by simp)).differentiableAt (hm.isOpen.mem_nhds hz)
  have hξd : DifferentiableAt ℝ ξ z := (hξ.differentiableOn (by simp)).differentiableAt (hm.isOpen.mem_nhds hz)
  have h := ((Fact.out : LinearizationCoordFormulas) m U hm (fun _ => 1) c c z hz hcd hcd).2.2.2.2.2.2.2 ξ hξd
  rw [h]
  refine fieldSpace_ext (fun i => ?_) ?_
  · fin_cases i <;> simp [infinitesimalGaugeAction, insertTComponent_fst, insertHComponent_fst_apply, insertFirstFiberComponent_fst_apply, insertSecondFiberComponent_fst_apply, insertSpinorComponent_fst_apply, fieldSpace_toLp_fst]
  · simp [infinitesimalGaugeAction, insertTComponent_snd, insertHComponent_snd, insertFirstFiberComponent_snd, insertSecondFiberComponent_snd, insertSpinorComponent_snd, toLp_snd_fieldSpace]

theorem warpedMetric_logConformalFactor_neg (τ : ℝ) (z : ℂ) : (warpedMetric τ).logConformalFactor (-z) = (warpedMetric τ).logConformalFactor z := by simp [warpedMetric, radialCutoff]

section
variable [Fact FrameChangeActionProperties]

theorem fieldSymmetryAction_negationLift_fst (v : FieldSpace) : (fieldSymmetryAction negationLift v).fst 0 = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 0) ∧ (fieldSymmetryAction negationLift v).fst 2 = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 2) ∧
    (fieldSymmetryAction negationLift v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 1) ∧ (fieldSymmetryAction negationLift v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrot, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  have h := hrot (-Real.pi) imaginaryUnitGauge v
  rw [rotationLift_neg_pi_imaginaryUnitGauge] at h
  simp only [Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi, neg_zero, zero_smul, add_zero, zero_add,
    neg_one_smul, map_neg] at h
  exact h

theorem components_fieldSymmetryAction_comp_neg (τ : ℝ) (f : ℂ → FieldSpace) (z : ℂ) :
    potentialRe (warpedMetric τ) (fun z => fieldSymmetryAction negationLift (f (-z))) z = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (potentialRe (warpedMetric τ) f (-z)) ∧
    potentialIm (warpedMetric τ) (fun z => fieldSymmetryAction negationLift (f (-z))) z = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (potentialIm (warpedMetric τ) f (-z)) ∧
    firstFiberPotential (fun z => fieldSymmetryAction negationLift (f (-z))) z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (firstFiberPotential f (-z)) ∧
    secondFiberPotential (fun z => fieldSymmetryAction negationLift (f (-z))) z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (secondFiberPotential f (-z)) ∧
    spinorField (fun z => fieldSymmetryAction negationLift (f (-z))) z = bifundamentalDoubletFirstRep.positiveAction negationLift (spinorField f (-z)) := by
  obtain ⟨h0, h2, h1, h3⟩ := fieldSymmetryAction_negationLift_fst (f (-z))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [potentialRe, h0, warpedMetric_logConformalFactor_neg, map_smul, smul_neg]
  · simp only [potentialIm, h2, warpedMetric_logConformalFactor_neg, map_smul, smul_neg]
  · simp only [firstFiberPotential, h1]
  · simp only [secondFiberPotential, h3]
  · simp only [spinorField, fieldSymmetryAction_snd]

theorem components_of_eq_fieldSymmetryAction_neg (τ : ℝ) {f : ℂ → FieldSpace} {z : ℂ} (h : f z = fieldSymmetryAction negationLift (f (-z))) :
    potentialRe (warpedMetric τ) f z = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (potentialRe (warpedMetric τ) f (-z)) ∧ potentialIm (warpedMetric τ) f z = -InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (potentialIm (warpedMetric τ) f (-z)) ∧
    firstFiberPotential f z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (firstFiberPotential f (-z)) ∧ secondFiberPotential f z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (secondFiberPotential f (-z)) ∧
    spinorField f z = bifundamentalDoubletFirstRep.positiveAction negationLift (spinorField f (-z)) := by
  have e0 : potentialRe (warpedMetric τ) f z = potentialRe (warpedMetric τ) (fun z => fieldSymmetryAction negationLift (f (-z))) z := by simp only [potentialRe]; rw [h]
  have e2 : potentialIm (warpedMetric τ) f z = potentialIm (warpedMetric τ) (fun z => fieldSymmetryAction negationLift (f (-z))) z := by simp only [potentialIm]; rw [h]
  have e1 : firstFiberPotential f z = firstFiberPotential (fun z => fieldSymmetryAction negationLift (f (-z))) z := by simp only [firstFiberPotential]; rw [h]
  have e3 : secondFiberPotential f z = secondFiberPotential (fun z => fieldSymmetryAction negationLift (f (-z))) z := by simp only [secondFiberPotential]; rw [h]
  have e4 : spinorField f z = spinorField (fun z => fieldSymmetryAction negationLift (f (-z))) z := by simp only [spinorField]; rw [h]
  obtain ⟨c0, c2, c1, c3, c4⟩ := components_fieldSymmetryAction_comp_neg τ f z
  exact ⟨e0.trans c0, e2.trans c2, e1.trans c1, e3.trans c3, e4.trans c4⟩

theorem gaugeAction_adjointAction_positiveAction (a : GaugeAlgebra) (φ : MatterSpace) : infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge a) (bifundamentalDoubletFirstRep.positiveAction negationLift φ) = bifundamentalDoubletFirstRep.positiveAction negationLift (infinitesimalRepresentation a φ) := by
  show bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge a) (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge φ)) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.infinitesimalAction a φ))
  rw [← ContinuousLinearMap.mul_apply, MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.infinitesimalAction_mul_quaternionMul_comm, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.infinitesimalAction _), ← MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul_infinitesimalAction imaginaryUnitGauge_mem_unitary,
    ContinuousLinearMap.mul_apply]

theorem eq_adjointAction_neg_of_weightedInfinitesimalGauge {y : Fin 4 → ℝ} {ξ : ℂ → GaugeAlgebra} (h : WeightedInfinitesimalGauge y ξ) {z : ℂ} (hz : z ∈ puncturedPlane) :
    ξ z = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (ξ (-z)) := by
  have e := h.mul_eq_mul_apply_neg z hz
  calc ξ z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)) := (InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra _).symm
    _ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z) * imaginaryUnitGauge * star imaginaryUnitGauge) := by
        rw [mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]
    _ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (ξ (-z)) := by rw [e]; rfl
end

theorem derivAlong_eq_neg_map_neg_of_eq_map_neg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : X →L[ℝ] X) {f : ℂ → X}
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) (h : ∀ z ∈ puncturedPlane, f z = L (f (-z))) {z : ℂ} (hz : z ∈ puncturedPlane) :
    derivAlongReal f z = -L (derivAlongReal f (-z)) ∧ derivAlongImag f z = -L (derivAlongImag f (-z)) := by
  have hev : f =ᶠ[𝓝 z] fun x => L (f (-x)) := Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) h
  have hd : DifferentiableAt ℝ f (-z) :=
    (hf.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds (neg_mem_puncturedPlane hz))
  have h1 : HasFDerivAt (fun x : ℂ => -x) (-ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).neg
  have h2 : HasFDerivAt (fun x => f (-x)) ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ ℂ)) z := by
    have := hd.hasFDerivAt.comp z h1; exact this
  have h3 : HasFDerivAt (fun x => L (f (-x))) (L.comp ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ ℂ))) z := by
    have := L.hasFDerivAt.comp z h2; exact this
  simp only [derivAlongReal, derivAlongImag, hev.fderiv_eq, h3.fderiv]
  simp

end FieldGaugeAction
end MonopoleEquations
