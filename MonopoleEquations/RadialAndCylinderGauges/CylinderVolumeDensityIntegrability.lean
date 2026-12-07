import MonopoleEquations.RadialAndCylinderGauges.RotationLiftSymmetryNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace BranchedLinearizationKernel

lemma continuous_cylinderMetric_volumeDensity [Fact BranchedCylinderCoverProperties] : Continuous (cylinderMetric 0).volumeDensity := by
  have hsmooth : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hσ := continuousOn_univ.mp hsmooth.contDiffOn_logConformalFactor.continuousOn
  have hP := continuousOn_univ.mp hsmooth.contDiffOn_firstFiberWarp.continuousOn
  have hQ := continuousOn_univ.mp hsmooth.contDiffOn_secondFiberWarp.continuousOn
  unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct
  exact (Real.continuous_exp.comp (continuous_const.mul hσ)).mul (hP.mul hQ)

lemma cylinderMetric_volumeDensity_add_piMulI [Fact CylinderCoverProperties] (w : ℂ) : (cylinderMetric 0).volumeDensity (w + piMulI) = (cylinderMetric 0).volumeDensity w := by
  obtain ⟨h1, h2, h3⟩ := (Fact.out : CylinderCoverProperties).1 0 ⟨le_rfl, zero_le_one⟩ w
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, h1, h2, h3]

lemma integrableOn_norm_sq_mul_volumeDensity_puncturedPlane [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence] [Fact FrameChangeActionProperties]
    (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap) (y : Fin 4 → ℝ) (heq : ∀ z, (e z).IsEquivariant)
    (hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1)) (htgU : ∀ w, torusExpIm y w ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (v v' : ℂ → FieldSpace) (hv : ContDiff ℝ ∞ v) (hvi : Integrable fun u => ‖v u‖ ^ 2 * branchedCoverMetric.volumeDensity u)
    (hv' : ContDiffOn ℝ ∞ v' puncturedPlane) (hfsm : ContDiff ℝ ∞ (fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)))
    (hper : IsGaugePeriodic (star imaginaryUnitGauge) (fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)))
    (hf : toCylinderFrame v' = fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)) :
    IntegrableOn (fun z => ‖v' z‖ ^ 2 * (warpedMetric 0).volumeDensity z) puncturedPlane := by
  obtain ⟨-, hZ, -⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e v' v' hv' hv' heq
  obtain ⟨-, -, hU⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e v v hv.contDiffOn hv.contDiffOn heq
  refine ((Fact.out : PlaneIntegrabilityEquivalence) (fun w => ‖fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)‖ ^ 2 * (cylinderMetric 0).volumeDensity w)
    (fun z => ‖v' z‖ ^ 2 * (warpedMetric 0).volumeDensity z) (fun u => ‖v u‖ ^ 2 * branchedCoverMetric.volumeDensity u) ?_ ?_ ?_ ?_).2 hvi
  · exact (hfsm.continuous.norm.pow 2).mul continuous_cylinderMetric_volumeDensity
  · intro w
    have h1 := hper w
    beta_reduce at h1
    rw [cylinderMetric_volumeDensity_add_piMulI, h1, norm_fieldSymmetryAction (mk_one_one_mem_unitary (Unitary.star_mem hnG))]
  · intro w
    have h1 : ‖fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)‖ = ‖v' (Complex.exp w)‖ := by
      have := congrFun hf w
      rw [← this]
      exact (((Fact.out : CylinderCoverProperties).2.1 v').2.2.1 w).1
    rw [h1, ((hZ 0 ⟨le_rfl, zero_le_one⟩ w)).2.2.2.2]
    ring
  · intro w
    have h1 : ‖fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)‖ = ‖v (expTwoThirds w)‖ := by
      rw [norm_fieldSymmetryAction (mk_one_one_mem_unitary (htgU w))]
      exact (((Fact.out : BranchedCylinderCoverProperties).2.1 v).2.1 w).1
    rw [h1, (hU hrot w).2.2.2.2]
    ring

end BranchedLinearizationKernel
end MonopoleEquations
