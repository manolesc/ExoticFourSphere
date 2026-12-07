import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace CylinderFrameTransform

lemma quaternionExpJ_pi : quaternionExpJ Real.pi = -1 := by
  ext <;> simp [quaternionExpJ]

lemma quaternionExpJ_neg_pi : quaternionExpJ (-Real.pi) = -1 := by
  ext <;> simp [quaternionExpJ]

lemma cylinderTwist_eq_rotationLift : cylinderTwist = rotationLift (-(2 * Real.pi)) imaginaryUnitGauge := by
  have e1 : -(-(2 * Real.pi)) / 2 = Real.pi := by ring
  have e2 : -(2 * Real.pi) / 2 = -Real.pi := by ring
  simp only [cylinderTwist, rotationLift, e1, e2, quaternionExpJ_pi, quaternionExpJ_neg_pi]

lemma fieldSymmetryAction_rotationLift_fst (hA : FrameChangeActionProperties) (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := hA
  exact hR α h v

lemma toCylinderFrame_apply (c : ℂ → FieldSpace) (w : ℂ) : toCylinderFrame c w = fieldSymmetryAction (rotationLift w.im 1) (c (Complex.exp w)) := rfl

lemma toCylinderFrame_fst_zero (hA : FrameChangeActionProperties) (c : ℂ → FieldSpace) (w : ℂ) : (toCylinderFrame c w).fst 0 =
    Real.cos w.im • (c (Complex.exp w)).fst 0 + Real.sin w.im • (c (Complex.exp w)).fst 2 := by
  rw [toCylinderFrame_apply, (fieldSymmetryAction_rotationLift_fst hA _ _ _).1, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

lemma toCylinderFrame_fst_two (hA : FrameChangeActionProperties) (c : ℂ → FieldSpace) (w : ℂ) : (toCylinderFrame c w).fst 2 =
    -Real.sin w.im • (c (Complex.exp w)).fst 0 + Real.cos w.im • (c (Complex.exp w)).fst 2 := by
  rw [toCylinderFrame_apply, (fieldSymmetryAction_rotationLift_fst hA _ _ _).2.1, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

lemma toCylinderFrame_fst_one (hA : FrameChangeActionProperties) (c : ℂ → FieldSpace) (w : ℂ) : (toCylinderFrame c w).fst 1 = (c (Complex.exp w)).fst 1 := by
  rw [toCylinderFrame_apply, (fieldSymmetryAction_rotationLift_fst hA _ _ _).2.2.1, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

lemma toCylinderFrame_fst_three (hA : FrameChangeActionProperties) (c : ℂ → FieldSpace) (w : ℂ) : (toCylinderFrame c w).fst 3 = (c (Complex.exp w)).fst 3 := by
  rw [toCylinderFrame_apply, (fieldSymmetryAction_rotationLift_fst hA _ _ _).2.2.2, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

lemma potentialRe_toCylinderFrame (hA : FrameChangeActionProperties) (τ : ℝ) (c : ℂ → FieldSpace) (w : ℂ) :
    potentialRe (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialRe (warpedMetric τ) c (Complex.exp w) +
      (Complex.exp w).im • potentialIm (warpedMetric τ) c (Complex.exp w) := by
  have hm : (cylinderMetric τ).logConformalFactor w = (warpedMetric τ).logConformalFactor (Complex.exp w) + w.re := rfl
  simp only [potentialRe, potentialIm]
  rw [toCylinderFrame_fst_zero hA, hm, Real.exp_add, Complex.exp_re, Complex.exp_im]
  module

lemma potentialIm_toCylinderFrame (hA : FrameChangeActionProperties) (τ : ℝ) (c : ℂ → FieldSpace) (w : ℂ) :
    potentialIm (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialIm (warpedMetric τ) c (Complex.exp w) -
      (Complex.exp w).im • potentialRe (warpedMetric τ) c (Complex.exp w) := by
  have hm : (cylinderMetric τ).logConformalFactor w = (warpedMetric τ).logConformalFactor (Complex.exp w) + w.re := rfl
  simp only [potentialRe, potentialIm]
  rw [toCylinderFrame_fst_two hA, hm, Real.exp_add, Complex.exp_re, Complex.exp_im]
  module

lemma spinorField_toCylinderFrame (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (c : ℂ → FieldSpace) (w : ℂ) :
    spinorField (toCylinderFrame c) w = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2)) (spinorField c (Complex.exp w)) := by
  show bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2)) (bifundamentalDoubletFirstRep.groupAction 1 (c (Complex.exp w)).snd) = _
  rw [hV.groupAction_one]; rfl

lemma toCylinderFrame_eq_cylinderTwist_add_pi_mul_I (hA : FrameChangeActionProperties) (c : ℂ → FieldSpace) (w : ℂ)
    (h : c (Complex.exp w) = fieldSymmetryAction negationLift (c (-Complex.exp w))) :
    toCylinderFrame c w = fieldSymmetryAction cylinderTwist (toCylinderFrame c (w + Real.pi * Complex.I)) := by
  obtain ⟨hk, -, -, -, hU, hM, hz, -, hn, -⟩ := hA
  have e : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw : (w + Real.pi * Complex.I).im = w.im + Real.pi := by simp
  have u1 : ∀ α, rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) := fun α => hU α 1 (one_mem _)
  have uz : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by rw [hz]; exact hU _ _ hn
  have uc : cylinderTwist ∈ unitary (SpinGaugeMonoid 2 2) := by rw [cylinderTwist_eq_rotationLift]; exact hU _ _ hn
  have e1 : rotationLift w.im 1 * negationLift = rotationLift (w.im + -Real.pi) (1 * imaginaryUnitGauge) := by rw [hz, hM]
  have e2 : cylinderTwist * rotationLift (w.im + Real.pi) 1 = rotationLift (-(2 * Real.pi) + (w.im + Real.pi)) (imaginaryUnitGauge * 1) := by
    rw [cylinderTwist_eq_rotationLift, hM]
  have e3 : rotationLift w.im 1 * negationLift = cylinderTwist * rotationLift (w.im + Real.pi) 1 := by
    rw [e1, e2, one_mul, mul_one]; congr 1; ring
  rw [toCylinderFrame_apply, toCylinderFrame_apply, e, hw, h, ← (hk _ _ (u1 _) uz).1, ← (hk _ _ uc (u1 _)).1, e3]

lemma fieldSymmetryAction_cylinderTwist (hA : FrameChangeActionProperties) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (v : FieldSpace) :
    (∀ i, (fieldSymmetryAction cylinderTwist v).fst i = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst i)) ∧ (fieldSymmetryAction cylinderTwist v).snd = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v.snd := by
  constructor
  · intro i
    have h := fieldSymmetryAction_rotationLift_fst hA (-(2 * Real.pi)) imaginaryUnitGauge v
    rw [← cylinderTwist_eq_rotationLift] at h
    fin_cases i
    · simpa using h.1
    · exact h.2.2.1
    · simpa using h.2.1
    · exact h.2.2.2
  · show bifundamentalDoubletFirstRep.quaternionMul (-1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v.snd) = _
    rw [map_neg, hV.quaternionMul_one]; rfl

lemma adjointCovDerivIm_toCylinderFrame (hA : FrameChangeActionProperties) (τ : ℝ) (c : ℂ → FieldSpace) (w : ℂ)
    (hc : DifferentiableAt ℝ c (Complex.exp w)) :
    adjointCovDerivIm (cylinderMetric τ) (toCylinderFrame c) (secondFiberPotential (toCylinderFrame c)) w = adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) (Complex.exp w) := by
  have hf : secondFiberPotential (toCylinderFrame c) = fun x => secondFiberPotential c (Complex.exp x) := funext fun x => toCylinderFrame_fst_three hA c x
  have hg : DifferentiableAt ℝ (secondFiberPotential c) (Complex.exp w) :=
    ((piLpProj GaugeAlgebra (3 : Fin 4) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt).comp _ hc
  have hexp := (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
  have hd : derivAlongImag (secondFiberPotential (toCylinderFrame c)) w = (Complex.exp w).re • derivAlongImag (secondFiberPotential c) (Complex.exp w) -
      (Complex.exp w).im • derivAlongReal (secondFiberPotential c) (Complex.exp w) := by
    have h2 := (hg.hasFDerivAt.comp w hexp).fderiv
    have e : Complex.I • Complex.exp w = (Complex.exp w).re • Complex.I - (Complex.exp w).im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hf]
    simp only [derivAlongImag, derivAlongReal]
    have h3 : fderiv ℝ (fun x => secondFiberPotential c (Complex.exp x)) w Complex.I =
        fderiv ℝ (secondFiberPotential c) (Complex.exp w) (Complex.I • Complex.exp w) := by
      have := congrArg (fun L => L Complex.I) h2
      simpa [Function.comp_def] using this
    rw [h3, e, map_sub, map_smul, map_smul]
  simp only [adjointCovDerivIm, adjointCovDerivAngular, adjointCovDerivRe]
  rw [hd, potentialIm_toCylinderFrame hA, hf]
  simp only [map_sub, map_smul, sub_apply, smul_apply]
  module

end CylinderFrameTransform

open CylinderFrameTransform in
theorem cylinderFrameFormulas_of_actionProperties [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : CylinderFrameFormulas := by
  have hA : FrameChangeActionProperties := Fact.out
  have hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  intro τ _ c w
  refine ⟨potentialRe_toCylinderFrame hA τ c w, potentialIm_toCylinderFrame hA τ c w, ?_, spinorField_toCylinderFrame hV c w, toCylinderFrame_eq_cylinderTwist_add_pi_mul_I hA c w, fieldSymmetryAction_cylinderTwist hA hV,
    adjointCovDerivIm_toCylinderFrame hA τ c w⟩
  exact Prod.ext (toCylinderFrame_fst_one hA c w) (toCylinderFrame_fst_three hA c w)

instance instFactCylinderFrameFormulas [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact CylinderFrameFormulas :=
  ⟨cylinderFrameFormulas_of_actionProperties⟩

end MonopoleEquations
