import MonopoleEquations.RadialAndCylinderGauges.FarFieldGroupAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem exists_isSmoothUnitaryGauge_satisfiesShiftRelation [Fact TypeClassificationProperties] [Fact TorusGaugeCylinderProperties] (h : GaugeAmbientAlgebra 2 2) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∃ k0 : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge Set.univ k0 ∧ SatisfiesShiftRelation Set.univ h 1 k0 := by
  obtain ⟨hT1, -⟩ := (Fact.out : TypeClassificationProperties)
  obtain ⟨p, hp, y, -, hpy⟩ := hT1 h hh
  obtain ⟨hS, hG, -⟩ := (Fact.out : TorusGaugeCylinderProperties) y
  refine ⟨fun w => torusExpIm y w * p, ⟨hG.contDiffOn.mul contDiffOn_const,
    fun z hz => Submonoid.mul_mem _ (hG.mem_unitary z hz) hp⟩, ?_⟩
  intro w hw
  have e1 : p * h = typeIsotropy y * p := by
    rw [← hpy, mul_assoc (p * h), Unitary.star_mul_self_of_mem hp, mul_one]
  have := hS w hw
  calc torusExpIm y w * p * h = torusExpIm y w * typeIsotropy y * p := by rw [mul_assoc, e1, mul_assoc]
    _ = 1 * star imaginaryUnitGauge * (torusExpIm y (w + piMulI) * p) := by rw [this, mul_assoc]

theorem contDiff_isGaugePeriodic_toCylinderFrameOfBranched [Fact BranchedCylinderCoverProperties] {t₀ t' R : ℝ} {e : ℂ → BoundedPolynomialMap} {h : GaugeAmbientAlgebra 2 2} {cU : ℂ → FieldSpace}
    (hU : IsEquivariantFiniteDefectSolution t₀ t' R e h cU) :
    ContDiff ℝ ∞ (toCylinderFrameOfBranched cU) ∧ IsGaugePeriodic h (toCylinderFrameOfBranched cU) ∧
      (∀ w, toCylinderFrameOfBranched cU (w + 3 * piMulI) = fieldSymmetryAction (1, 1, centralInvolution) (toCylinderFrameOfBranched cU w)) ∧
      (∀ w, ‖spinorField cU (expTwoThirds w)‖ = ‖spinorPlaneFrame (toCylinderFrameOfBranched cU) w‖) := by
  obtain ⟨-, hcu, -⟩ := (Fact.out : BranchedCylinderCoverProperties)
  obtain ⟨-, h2, h3, h4, h5⟩ := hcu cU
  refine ⟨h4 hU.contDiff.contDiffOn, (h5 h hU.unitary_mem).1 hU.isThreefoldEquivariant, h3, fun w => ?_⟩
  rw [(h2 w).2.1, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_quaternionMul, norm_quaternionExpJ, one_mul]

theorem groupAction_cube_mul_centralInvolution_spinorPlaneFrame [Fact BranchedCylinderCoverProperties] {t₀ t' R : ℝ} {e : ℂ → BoundedPolynomialMap} {h : GaugeAmbientAlgebra 2 2} {cU : ℂ → FieldSpace}
    (hU : IsEquivariantFiniteDefectSolution t₀ t' R e h cU) (w : ℂ) :
    bifundamentalDoubletFirstRep.groupAction (h ^ 3 * centralInvolution) (spinorPlaneFrame (toCylinderFrameOfBranched cU) w) = spinorPlaneFrame (toCylinderFrameOfBranched cU) w := by
  obtain ⟨-, hper, h3, -⟩ := contDiff_isGaugePeriodic_toCylinderFrameOfBranched hU
  have hs : ∀ w, spinorField (toCylinderFrameOfBranched cU) w = bifundamentalDoubletFirstRep.groupAction h (spinorField (toCylinderFrameOfBranched cU) (w + piMulI)) := fun w => by
    simp only [spinorField]; rw [hper w, fieldSymmetryAction_snd, positiveAction_one_one_eq_groupAction]
  have e3 : spinorField (toCylinderFrameOfBranched cU) (w + 3 * piMulI) = bifundamentalDoubletFirstRep.groupAction centralInvolution (spinorField (toCylinderFrameOfBranched cU) w) := by
    simp only [spinorField]; rw [h3 w, fieldSymmetryAction_snd, positiveAction_one_one_eq_groupAction]
  have e : spinorField (toCylinderFrameOfBranched cU) w = bifundamentalDoubletFirstRep.groupAction (h ^ 3 * centralInvolution) (spinorField (toCylinderFrameOfBranched cU) w) := by
    have : w + 3 * piMulI = w + piMulI + piMulI + piMulI := by ring
    rw [show h ^ 3 * centralInvolution = h * (h * (h * centralInvolution)) by rw [pow_three]; simp only [mul_assoc]]
    simp only [groupAction_mul_apply]
    rw [← e3, this, ← hs, ← hs, ← hs]
  simp only [spinorPlaneFrame]
  rw [groupAction_quaternionMul_apply, ← e]

end CylinderFarField
end MonopoleEquations
