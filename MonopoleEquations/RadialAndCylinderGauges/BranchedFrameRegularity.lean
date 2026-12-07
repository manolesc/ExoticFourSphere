import MonopoleEquations.RadialAndCylinderGauges.ExpBoundedLeftHalfPlane
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

variable [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact GaugeActionCoordFormulas]

theorem cylinderMetric_zero_isSmoothPositiveOn_univ : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
theorem branchedCoverMetric_isSmoothPositiveOn_univ : branchedCoverMetric.IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_target

theorem toBranchedFrame_contDiffOn_and_eq_gaugeAction {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane)
    (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) :
    ContDiffOn ℝ ∞ (toBranchedFrame y c) puncturedPlane ∧ toCylinderFrameOfBranched (toBranchedFrame y c) = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c) := by
  obtain ⟨_, _, _, h⟩ := ((Fact.out : TorusGaugeCylinderProperties) y).2.2 c hsm heq
  obtain ⟨h1, h2, _⟩ := h hy
  exact ⟨h1, h2⟩

theorem components_toBranchedFrame_eq_adjointAction {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane)
    (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (w : ℂ) :
    potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w = InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w) (potentialRe (cylinderMetric 0) (toCylinderFrame c) w) ∧
    potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w = InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w) (potentialIm (cylinderMetric 0) (toCylinderFrame c) w + torusVector y) ∧
    firstFiberPotential (toBranchedFrame y c) (expTwoThirds w) = InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w) (firstFiberPotential c (Complex.exp w)) ∧
    secondFiberPotential (toBranchedFrame y c) (expTwoThirds w) = InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w) (secondFiberPotential c (Complex.exp w)) ∧
    spinorField (toBranchedFrame y c) (expTwoThirds w) = bifundamentalDoubletFirstRep.positiveAction (rotationLift (1 / 3 * w.im) (torusExp (-y) w.im)) (spinorField c (Complex.exp w)) := by
  have hG := (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).2
  obtain ⟨_, hZph, hZn, _, hZsm, _⟩ := (Fact.out : CylinderCoverProperties).2.1 c
  have hcC : ContDiffOn ℝ ∞ (toCylinderFrame c) Set.univ := (hZsm hsm).contDiffOn
  have hIsG : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)) := ((Fact.out : TorusGaugeCylinderProperties) (-y)).2.1
  obtain ⟨_, _, _, hGF⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ cylinderMetric_zero_isSmoothPositiveOn_univ (torusExpIm (-y)) hIsG (toCylinderFrame c) hcC
  obtain ⟨gAt, gAh, ga1, ga3, gph, _⟩ := hGF w (Set.mem_univ w)
  obtain ⟨_, hUw, _⟩ := (Fact.out : BranchedCylinderCoverProperties).2.1 (toBranchedFrame y c)
  obtain ⟨_, uph, ua1, ua3, _, _⟩ := hUw w
  have hun : torusExpIm (-y) w * star (torusExpIm (-y) w) = 1 :=
    Unitary.mul_star_self_of_mem (SymmetryGroupAction.torusExp_mem_unitary (-y) w.im)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hG, gAt, derivAlongReal_torusExpIm]; simp
  · rw [hG, gAh, derivAlongImag_torusExpIm, mul_assoc, hun, mul_one, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, torusVector_neg, map_add]
    rw [show InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w) (torusVector y) = torusVector y from adjointAction_torusExp_torusVector y (-y) w.im]
    abel
  · rw [← ua1, hG, ga1, (hZn w).2.1]
  · rw [← ua3, hG, ga3, (hZn w).2.2]
  · rw [uph, hG, spinorPlaneFrame, gph, ← hZph w, spinorPlaneFrame]
    have hq := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T (spinorField (toCylinderFrame c) w))
      (SymmetryGroupAction.bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul (torusExpIm (-y) w) (quaternionExpJ (w.im / 2)))
    simp only [ContinuousLinearMap.mul_apply] at hq
    rw [← hq, SymmetryGroupAction.positiveAction_apply]
    simp only [rotationLift, torusExpIm]
    congr 2
    ring_nf

theorem potential_toCylinderFrameOfBranched_eq_branchedCoverMetric {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (w : ℂ) :
    potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w = (2 / 3 : ℝ) • ((expTwoThirds w).re • potentialRe branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w) +
      (expTwoThirds w).im • potentialIm branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w)) ∧
    potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched (toBranchedFrame y c)) w = (2 / 3 : ℝ) • (-(expTwoThirds w).im • potentialRe branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w) +
      (expTwoThirds w).re • potentialIm branchedCoverMetric (toBranchedFrame y c) (expTwoThirds w)) := by
  obtain ⟨_, hUw, _⟩ := (Fact.out : BranchedCylinderCoverProperties).2.1 (toBranchedFrame y c)
  obtain ⟨_, _, _, _, h1, h2⟩ := hUw w
  exact ⟨h1, h2⟩

end BranchedFrameRegularity
end MonopoleEquations
