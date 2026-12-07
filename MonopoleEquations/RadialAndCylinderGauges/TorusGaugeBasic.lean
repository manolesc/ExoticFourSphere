import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TorusGaugeSymmetry
open PlanarFieldEquations

theorem fieldSpace_ext {v v' : FieldSpace} (h0 : v.fst 0 = v'.fst 0) (h1 : v.fst 1 = v'.fst 1) (h2 : v.fst 2 = v'.fst 2)
    (h3 : v.fst 3 = v'.fst 3) (hs : v.snd = v'.snd) : v = v' := by
  have hf : v.fst = v'.fst := by
    apply PiLp.ext; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact WithLp.ofLp_injective 2 (Prod.ext hf hs)

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ]

theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = ((1 : ℍ), (1 : ℍ), h) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem fieldSymmetryAction_rotationLift_fst [Fact FrameChangeActionProperties] : ∀ (α : ℝ) h (v : FieldSpace),
    (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrot, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hrot

theorem fieldSymmetryAction_one_one_fst [Fact FrameChangeActionProperties] (h : GaugeAmbientAlgebra 2 2) (w : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), h) w).fst i = InfinitesimalGaugeAlgebra.adjointAction h (w.fst i) := by
  rw [← rotationLift_zero]
  obtain ⟨e0, e2, e1, e3⟩ := fieldSymmetryAction_rotationLift_fst 0 h w
  fin_cases i
  · simpa using e0
  · exact e1
  · simpa using e2
  · exact e3

theorem fieldSymmetryAction_one_one_snd (h : GaugeAmbientAlgebra 2 2) (w : FieldSpace) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), h) w).snd = bifundamentalDoubletFirstRep.groupAction h w.snd := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  show bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), h) w.snd = _
  simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one]

theorem one_one_mem_unitary [Fact FrameChangeActionProperties] {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ((1 : ℍ), (1 : ℍ), a) ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hU, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [← rotationLift_zero]; exact hU 0 a ha

theorem fieldSymmetryAction_one_one_mul [Fact FrameChangeActionProperties] {a b : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2))
    (v : FieldSpace) : fieldSymmetryAction ((1 : ℍ), (1 : ℍ), a * b) v = fieldSymmetryAction ((1 : ℍ), (1 : ℍ), a) (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), b) v) := by
  obtain ⟨hm, -⟩ := (Fact.out : FrameChangeActionProperties)
  have := (hm _ _ (one_one_mem_unitary ha) (one_one_mem_unitary hb)).1 v
  rw [← this]
  congr 1
  simp

theorem torusExp_zero_left [Fact TypeClassificationProperties] (θ : ℝ) : torusExp 0 θ = 1 := by
  obtain ⟨-, -, -, -, hm, h0, -⟩ := (Fact.out : TypeClassificationProperties)
  have := (hm 0 0 θ).2.2 0
  rw [zero_smul, zero_mul, (h0 0).2] at this
  exact this

theorem torusExp_neg [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp (-y) θ = torusExp y (-θ) := by
  obtain ⟨-, -, -, -, hm, -⟩ := (Fact.out : TypeClassificationProperties)
  have := (hm y y θ).2.2 (-1)
  rw [neg_one_smul, neg_one_mul] at this
  exact this

theorem torusVector_neg (y : Fin 4 → ℝ) : torusVector (-y) = -torusVector y := by
  simp only [torusVector, Pi.neg_apply, neg_smul]
  abel

theorem torusExp_mul_torusVector_comm [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (θ : ℝ) :
    torusExp y θ * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -, hd, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, -, -, -, -, h0, -⟩ := (Fact.out : TypeClassificationProperties)
  have d1 : HasDerivAt (fun s => torusExp y (θ + s)) (torusExp y θ * (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y 0)) 0 := by
    have := (hd y 0).const_mul (torusExp y θ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact hadd y θ s
  have d2 : HasDerivAt (fun s => torusExp y (θ + s)) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y 0) * torusExp y θ) 0 := by
    have := (hd y 0).mul_const (torusExp y θ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show torusExp y (θ + s) = torusExp y s * torusExp y θ
    rw [add_comm]; exact hadd y s θ
  have := d1.unique d2
  simpa only [(h0 y).2, mul_one] using this

theorem adjointAction_torusExp_torusVector [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (θ : ℝ) : InfinitesimalGaugeAlgebra.adjointAction (torusExp y θ) (torusVector y) = torusVector y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hU, -⟩ := (Fact.out : FrameChangeActionProperties)
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, torusExp_mul_torusVector_comm, mul_assoc, Unitary.mul_star_self_of_mem (hU y θ), mul_one]

theorem imaginaryUnitGauge_mem_unitary [Fact FrameChangeActionProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hn

theorem torusExp_mul_star_imaginaryUnitGauge_comm [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ * star imaginaryUnitGauge = star imaginaryUnitGauge * torusExp y θ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := (Fact.out : FrameChangeActionProperties)
  have h1 := Unitary.mul_star_self_of_mem (imaginaryUnitGauge_mem_unitary)
  have h2 := Unitary.star_mul_self_of_mem (imaginaryUnitGauge_mem_unitary)
  calc torusExp y θ * star imaginaryUnitGauge = star imaginaryUnitGauge * (imaginaryUnitGauge * torusExp y θ) * star imaginaryUnitGauge := by
        rw [← mul_assoc (star imaginaryUnitGauge), h2, one_mul]
    _ = star imaginaryUnitGauge * (torusExp y θ * imaginaryUnitGauge) * star imaginaryUnitGauge := by rw [hc]
    _ = star imaginaryUnitGauge * torusExp y θ := by rw [mul_assoc, mul_assoc, h1, mul_one]

theorem adjointAction_typeIsotropy_torusVector [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.adjointAction (typeIsotropy y) (torusVector y) = torusVector y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hs : InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) (torusVector y) = torusVector y := by
    calc InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) (torusVector y) = InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (torusVector y)) := by rw [hn y]
      _ = InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge * imaginaryUnitGauge) (torusVector y) := by rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
      _ = torusVector y := by rw [Unitary.star_mul_self_of_mem imaginaryUnitGauge_mem_unitary, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [typeIsotropy, InfinitesimalGaugeAlgebra.adjointAction_mul]
  show InfinitesimalGaugeAlgebra.adjointAction (torusExp y Real.pi) (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) (torusVector y)) = _
  rw [hs, adjointAction_torusExp_torusVector]

def gaugeInhomogeneousTerm (y : Fin 4 → ℝ) (w : ℂ) : FieldSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 ![0, 0, Real.exp (-(cylinderMetric 0).logConformalFactor w) • torusVector y, 0], 0)

theorem derivAlong_torusExpIm [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (w : ℂ) :
    derivAlongReal (torusExpIm y) w = 0 ∧ derivAlongImag (torusExpIm y) w = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExpIm y w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := (Fact.out : FrameChangeActionProperties)
  have h : HasFDerivAt (torusExpIm y) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y w.im)).comp Complex.imCLM) w :=
    (hd y w.im).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  refine ⟨?_, ?_⟩
  · simp [derivAlongReal, h.fderiv]
  · simp [derivAlongImag, h.fderiv, torusExpIm]

end TorusGaugeSymmetry
end MonopoleEquations
