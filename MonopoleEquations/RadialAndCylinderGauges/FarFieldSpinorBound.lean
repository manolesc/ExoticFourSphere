import MonopoleEquations.RadialAndCylinderGauges.FarFieldGaugeSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem rotationLift_zero (g : GaugeAmbientAlgebra 2 2) : rotationLift 0 g = (1, 1, g) := by
  simp only [rotationLift, neg_zero, zero_div]
  ext <;> simp [quaternionExpJ]

theorem norm_spinorField_ofCylinderFrame_le_two [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] (t₀ t' R₁ : ℝ) (hR₁ : 0 < R₁)
    (e : ℂ → BoundedPolynomialMap) (h : GaugeAmbientAlgebra 2 2) (cU : ℂ → FieldSpace) (hU : IsEquivariantFiniteDefectSolution t₀ t' (R₁ ^ (2 / 3 : ℝ)) e h cU)
    (k0 : ℂ → GaugeAmbientAlgebra 2 2) (hk0 : IsSmoothUnitaryGauge Set.univ k0) (hk0s : SatisfiesShiftRelation Set.univ h 1 k0) :
    ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖spinorField (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) z‖ ≤ 2 := by
  obtain ⟨hf, hfp, -, hnorm⟩ := contDiff_isGaugePeriodic_toCylinderFrameOfBranched hU
  obtain ⟨-, hF, hFp, hFph⟩ := gaugeAction_contDiff_isGaugePeriodic_spinorField hU.unitary_mem hf hfp hk0 hk0s
  obtain ⟨-, -, hphZ, -, -⟩ := ofCylinderFrame_contDiffOn_and_spinorField_exp _ hF hFp
  intro z hz
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  set w := Complex.log z
  have hw : Complex.exp w = z := Complex.exp_log hz0
  have hV := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  rw [← hw, hphZ w]
  show ‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU)) w)‖ ≤ 2
  rw [hV.norm_quaternionMul, norm_quaternionExpJ, one_mul, hFph, hV.norm_groupAction (hk0.mem_unitary w trivial)]
  have e1 : ‖spinorField (toCylinderFrameOfBranched cU) w‖ = ‖spinorField cU (expTwoThirds w)‖ := by
    rw [hnorm w]; show _ = ‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrameOfBranched cU) w)‖
    rw [hV.norm_quaternionMul, norm_quaternionExpJ, one_mul]
  rw [e1]
  refine hU.norm_snd_le_two (expTwoThirds w) ?_
  have hre : R₁ ≤ Real.exp w.re := by rw [← Complex.norm_exp, hw]; exact hz
  have h2 : ‖expTwoThirds w‖ = Real.exp w.re ^ (2 / 3 : ℝ) := by
    rw [← Real.exp_mul]; simp [expTwoThirds, Complex.norm_exp]; ring_nf
  rw [h2]
  exact Real.rpow_le_rpow hR₁.le hre (by norm_num)

end CylinderFarField
end MonopoleEquations
