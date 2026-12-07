import MonopoleEquations.RadialAndCylinderGauges.RotationLiftSymmetryNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace BranchedLinearizationKernel

lemma ne_zero_of_mem_puncturedPlane {z : ℂ} (hz : z ∈ puncturedPlane) : z ≠ 0 := hz

lemma linearization_and_gaugeFixing_eq_zero_of_branched [Fact EquationsChartCompatibility] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact BranchedCylinderCoverProperties] (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap)
    (y : Fin 4 → ℝ) (c cU v v' : ℂ → FieldSpace) (heq : ∀ z, (e z).IsEquivariant)
    (hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1))
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hcU : ContDiff ℝ ∞ cU) (hv : ContDiff ℝ ∞ v)
    (htg : IsSmoothUnitaryGauge Set.univ (torusExpIm y)) (hToC : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU))
    (hv' : ContDiffOn ℝ ∞ v' puncturedPlane) (hf : toCylinderFrame v' = fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w))
    (hk : ∀ u, perturbedLinearization (doubletCouplings t₀ t') branchedCoverMetric (polynomialToBranchedFrame e) cU v u = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') branchedCoverMetric cU v u = 0) :
    ∀ z ∈ puncturedPlane, perturbedLinearization (doubletCouplings t₀ t') (warpedMetric 0) e c v' z = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric 0) c v' z = 0 := by
  intro z hz
  have hzw : Complex.exp (Complex.log z) = z := Complex.exp_log (ne_zero_of_mem_puncturedPlane hz)
  set w := Complex.log z
  obtain ⟨hCP, hZ, -⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e c v' hc hv' heq
  obtain ⟨-, -, hU⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e cU v hcU.contDiffOn hv.contDiffOn heq
  obtain ⟨-, hlinZ, hgfZ, -⟩ := hZ 0 ⟨le_rfl, zero_le_one⟩ w
  obtain ⟨-, hlinU, hgfU, -⟩ := hU hrot w
  have hsmooth : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hcUs : ContDiffOn ℝ ∞ (toCylinderFrameOfBranched cU) Set.univ :=
    (((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.2.2.1 hcU.contDiffOn).contDiffOn
  have hvs : ContDiffOn ℝ ∞ (toCylinderFrameOfBranched v) Set.univ :=
    (((Fact.out : BranchedCylinderCoverProperties).2.1 v).2.2.2.1 hv.contDiffOn).contDiffOn
  have hG := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsmooth (torusExpIm y) htg (toCylinderFrameOfBranched cU) hcUs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlinG⟩ := hG.2.2.2 w (Set.mem_univ _)
  obtain ⟨hl, hg⟩ := hlinG (toCylinderFrameOfBranched v) hvs (doubletCouplings t₀ t') (polynomialToCylinderFrame e) (hCP w)
  rw [← hToC, ← hf] at hl hg
  rw [hlinU, (hk _).1, map_zero, map_zero, hlinZ, hzw] at hl
  rw [hgfU, (hk _).2, map_zero, hgfZ, hzw] at hg
  refine ⟨?_, hg⟩
  have := norm_equationSymmetryAction (rotationLift_one_mem_unitary w.im) (perturbedLinearization (doubletCouplings t₀ t') (warpedMetric 0) e c v' z)
  rw [hl, norm_zero] at this
  exact norm_eq_zero.mp this.symm

end BranchedLinearizationKernel
end MonopoleEquations
