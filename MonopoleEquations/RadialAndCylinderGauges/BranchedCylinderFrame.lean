import MonopoleEquations.RadialAndCylinderGauges.BranchedCylinderDescent
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric Complex
noncomputable section
namespace MonopoleEquations
namespace BranchedCylinderDescent
open PlanarFieldEquations

section
variable (hA : FrameChangeActionProperties)
include hA

theorem fieldSymmetryAction_mul {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := (hA.1 k k' hk hk').1 v
theorem norm_fieldSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) : ‖fieldSymmetryAction k v‖ = ‖v‖ :=
  (hA.1 k k hk hk).2.2.2.1 v
theorem fieldSymmetryAction_one (v : FieldSpace) : fieldSymmetryAction 1 v = v := hA.2.1 v
theorem rotationLift_mem_unitary (a : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift a h ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, h4, -⟩ := hA; exact h4 a h hh
theorem rotationLift_add_mul (a b : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (a + b) (h * h') = rotationLift a h * rotationLift b h' := by
  obtain ⟨-, -, -, -, -, h5, -⟩ := hA; exact h5 a b h h'
theorem fieldSymmetryAction_rotationLift_apply (a : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (rotationLift a h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos a • v.fst 0 + Real.sin a • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift a h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin a • v.fst 0 + Real.cos a • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift a h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift a h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h23, -⟩ := hA
  exact h23 a h v
theorem contDiff_fieldSymmetryAction : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h28, -⟩ := hA
  exact h28
end

theorem one_mem_unitary_gaugeAmbientAlgebra : (1 : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := one_mem _

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]
theorem quaternionExpJ_mul (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring
theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = (1, 1, h) := by simp [rotationLift, quaternionExpJ_zero]
theorem rotationLift_zero_one : rotationLift 0 (1 : GaugeAmbientAlgebra 2 2) = 1 := by rw [rotationLift_zero]; rfl

theorem quaternionExpJ_eq : quaternionExpJ = fun b => Real.cos b • (1 : ℍ) + Real.sin b • quaternionMk 0 0 1 0 := by
  funext b; ext <;> simp [quaternionExpJ]
theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  rw [quaternionExpJ_eq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
theorem contDiff_rotationLift_one : ContDiff ℝ ∞ (fun a : ℝ => rotationLift a (1 : GaugeAmbientAlgebra 2 2)) := by
  unfold rotationLift
  exact (contDiff_quaternionExpJ.comp (contDiff_id.neg.div_const 2)).prodMk
    ((contDiff_quaternionExpJ.comp (contDiff_id.div_const 2)).prodMk contDiff_const)

theorem toCylinderFrameOfBranched_apply (c : ℂ → FieldSpace) (w : ℂ) : toCylinderFrameOfBranched c w = fieldSymmetryAction (rotationLift (2 / 3 * w.im) 1) (c (expTwoThirds w)) := rfl

theorem exp_cylinderMetric_logConformalFactor (w : ℂ) :
    Real.exp ((cylinderMetric 0).logConformalFactor w) = 2 / 3 * Real.exp (2 / 3 * w.re) * Real.exp (branchedCoverMetric.logConformalFactor (expTwoThirds w)) := by
  rw [← exp_cylinder_sub_branched_logConformalFactor, ← Real.exp_add]; ring_nf

theorem expTwoThirds_re (w : ℂ) : (expTwoThirds w).re = Real.exp (2 / 3 * w.re) * Real.cos (2 / 3 * w.im) := by
  rw [expTwoThirds, Complex.exp_re, twoThirds_mul_re, twoThirds_mul_im]
theorem expTwoThirds_im (w : ℂ) : (expTwoThirds w).im = Real.exp (2 / 3 * w.re) * Real.sin (2 / 3 * w.im) := by
  rw [expTwoThirds, Complex.exp_im, twoThirds_mul_re, twoThirds_mul_im]

section
variable (hA : FrameChangeActionProperties)
include hA

theorem fieldSymmetryAction_rotationLift_comp {h h' : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) (a b : ℝ) (v : FieldSpace) :
    fieldSymmetryAction (rotationLift a h) (fieldSymmetryAction (rotationLift b h') v) = fieldSymmetryAction (rotationLift (a + b) (h * h')) v := by
  rw [rotationLift_add_mul hA, fieldSymmetryAction_mul hA (rotationLift_mem_unitary hA a hh) (rotationLift_mem_unitary hA b hh')]

theorem fieldSymmetryAction_rotationLift_cancel_of_add_eq_zero (a b : ℝ) (hab : a + b = 0) (v : FieldSpace) : fieldSymmetryAction (rotationLift a 1) (fieldSymmetryAction (rotationLift b 1) v) = v := by
  rw [fieldSymmetryAction_rotationLift_comp hA one_mem_unitary_gaugeAmbientAlgebra one_mem_unitary_gaugeAmbientAlgebra, hab, one_mul, rotationLift_zero_one, fieldSymmetryAction_one hA]

theorem adjointAction_one_fieldComponents (v : FieldSpace) : InfinitesimalGaugeAlgebra.adjointAction 1 (v.fst 0) = v.fst 0 ∧ InfinitesimalGaugeAlgebra.adjointAction 1 (v.fst 1) = v.fst 1 ∧
    InfinitesimalGaugeAlgebra.adjointAction 1 (v.fst 2) = v.fst 2 ∧ InfinitesimalGaugeAlgebra.adjointAction 1 (v.fst 3) = v.fst 3 := by
  obtain ⟨h0, h2, h1, h3⟩ := fieldSymmetryAction_rotationLift_apply hA 0 1 v
  rw [rotationLift_zero_one, fieldSymmetryAction_one hA] at h0 h1 h2 h3
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add, neg_zero] at h0 h2
  exact ⟨h0.symm, h1.symm, h2.symm, h3.symm⟩

theorem branchedOfCylinderFrame_toCylinderFrameOfBranched (c : ℂ → FieldSpace) (u : ℂ) (hu : u ∈ puncturedPlane) : branchedOfCylinderFrame (toCylinderFrameOfBranched c) u = c u := by
  have hu' : u ≠ 0 := hu
  have e1 : expTwoThirds (3 / 2 * Complex.log u) = u := by
    rw [expTwoThirds, show (2 / 3 : ℂ) * (3 / 2 * Complex.log u) = Complex.log u by ring, Complex.exp_log hu']
  have e2 : (3 / 2 * Complex.log u).im = 3 / 2 * Complex.arg u := by simp [Complex.mul_im, Complex.log_im]
  rw [branchedOfCylinderFrame, toCylinderFrameOfBranched_apply, e1, e2]
  exact fieldSymmetryAction_rotationLift_cancel_of_add_eq_zero hA _ _ (by ring) _

theorem norm_toCylinderFrameOfBranched (c : ℂ → FieldSpace) (w : ℂ) : ‖toCylinderFrameOfBranched c w‖ = ‖c (expTwoThirds w)‖ := norm_fieldSymmetryAction hA (rotationLift_mem_unitary hA _ one_mem_unitary_gaugeAmbientAlgebra) _

theorem spinorField_expTwoThirds_eq_quaternionMul (c : ℂ → FieldSpace) (w : ℂ) :
    spinorField c (expTwoThirds w) = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(2 / 3 * w.im) / 4)) (spinorPlaneFrame (toCylinderFrameOfBranched c) w) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have key : ∀ (a b d : ℍ) (φ : MatterSpace), bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b (bifundamentalDoubletFirstRep.quaternionMul d φ)) = bifundamentalDoubletFirstRep.quaternionMul (a * (b * d)) φ := by
    intro a b d φ; rw [hV.quaternionMul_mul, hV.quaternionMul_mul]; rfl
  show (c (expTwoThirds w)).snd = bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(2 / 3 * w.im) / 2)) (bifundamentalDoubletFirstRep.groupAction 1 (c (expTwoThirds w)).snd)))
  rw [hV.groupAction_one, ContinuousLinearMap.one_apply, key, quaternionExpJ_mul, quaternionExpJ_mul,
    show -(2 / 3 * w.im) / 4 + (w.im / 2 + -(2 / 3 * w.im) / 2) = 0 by ring, quaternionExpJ_zero, hV.quaternionMul_one]
  rfl

theorem fiberPotentials_toCylinderFrameOfBranched (c : ℂ → FieldSpace) (w : ℂ) : firstFiberPotential (toCylinderFrameOfBranched c) w = firstFiberPotential c (expTwoThirds w) ∧ secondFiberPotential (toCylinderFrameOfBranched c) w = secondFiberPotential c (expTwoThirds w) := by
  obtain ⟨-, -, h1, h3⟩ := fieldSymmetryAction_rotationLift_apply hA (2 / 3 * w.im) 1 (c (expTwoThirds w))
  obtain ⟨-, e1, -, e3⟩ := adjointAction_one_fieldComponents hA (c (expTwoThirds w))
  exact ⟨h1.trans e1, h3.trans e3⟩

theorem potentialRe_potentialIm_toCylinderFrameOfBranched (c : ℂ → FieldSpace) (w : ℂ) :
    potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched c) w = (2 / 3 : ℝ) • ((expTwoThirds w).re • potentialRe branchedCoverMetric c (expTwoThirds w) + (expTwoThirds w).im • potentialIm branchedCoverMetric c (expTwoThirds w)) ∧
    potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched c) w = (2 / 3 : ℝ) • (-(expTwoThirds w).im • potentialRe branchedCoverMetric c (expTwoThirds w) + (expTwoThirds w).re • potentialIm branchedCoverMetric c (expTwoThirds w)) := by
  obtain ⟨h0, h2, -, -⟩ := fieldSymmetryAction_rotationLift_apply hA (2 / 3 * w.im) 1 (c (expTwoThirds w))
  obtain ⟨e0, -, e2, -⟩ := adjointAction_one_fieldComponents hA (c (expTwoThirds w))
  simp only [potentialRe, potentialIm, toCylinderFrameOfBranched_apply, h0, h2, map_add, map_smul, e0, e2, exp_cylinderMetric_logConformalFactor, expTwoThirds_re, expTwoThirds_im]
  constructor <;> module

theorem toCylinderFrameOfBranched_add_three_piMulI (hG : ActionKernelProperties) (c : ℂ → FieldSpace) (w : ℂ) :
    toCylinderFrameOfBranched c (w + 3 * piMulI) = fieldSymmetryAction (1, 1, centralInvolution) (toCylinderFrameOfBranched c w) := by
  have e1 : expTwoThirds (w + 3 * piMulI) = expTwoThirds w := by
    rw [expTwoThirds, expTwoThirds, show (2 / 3 : ℂ) * (w + 3 * piMulI) = 2 / 3 * w + 2 * Real.pi * I by simp only [piMulI]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have e2 : (w + 3 * piMulI).im = w.im + 3 * Real.pi := by simp [piMulI]
  have g8 : ∀ v, fieldSymmetryAction (-1, -1, 1) v = fieldSymmetryAction (1, 1, centralInvolution) v := hG.2.2.2.2.2.2.2.2.1
  have g10 : rotationLift (2 * Real.pi) 1 = (-1, -1, 1) := hG.2.2.2.2.2.2.2.2.2.2.1
  rw [toCylinderFrameOfBranched_apply, toCylinderFrameOfBranched_apply, e1, e2, ← g8, ← g10, fieldSymmetryAction_rotationLift_comp hA one_mem_unitary_gaugeAmbientAlgebra one_mem_unitary_gaugeAmbientAlgebra, one_mul]
  congr 2; ring
end

end BranchedCylinderDescent
end MonopoleEquations
