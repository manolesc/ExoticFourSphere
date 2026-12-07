import MonopoleEquations.RadialAndCylinderGauges.FarFieldSpinorBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem integrableOn_defectDensity_ofCylinderFrame_gaugeAction [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence] [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties]
    [Fact PointwiseSumOfSquaresIdentity] [Fact ConformalCoordChangeCovariance] [Fact FrameChangeActionProperties] (t₀ t' : ℝ) (ht₀ : 0 < t₀) (ht' : 0 < t') (R₁ R₂ R : ℝ)
    (e : ℂ → BoundedPolynomialMap) (hP : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (h : GaugeAmbientAlgebra 2 2) (cU : ℂ → FieldSpace)
    (hU : IsEquivariantFiniteDefectSolution t₀ t' R (polynomialToBranchedFrame e) h cU) (k0 : ℂ → GaugeAmbientAlgebra 2 2) (hk0 : IsSmoothUnitaryGauge Set.univ k0)
    (hk0s : SatisfiesShiftRelation Set.univ h 1 k0) :
    IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric 0) (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) z * (warpedMetric 0).volumeDensity z) puncturedPlane := by
  obtain ⟨hf, hfp, -, -⟩ := contDiff_isGaugePeriodic_toCylinderFrameOfBranched hU
  obtain ⟨hsm, hF, hFp, -⟩ := gaugeAction_contDiff_isGaugePeriodic_spinorField hU.unitary_mem hf hfp hk0 hk0s
  set F := planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU) with hFdef
  obtain ⟨hc0, hc0F, -⟩ := ofCylinderFrame_contDiffOn_and_spinorField_exp F hF hFp
  obtain ⟨hz1, -⟩ := (Fact.out : CylinderCoverProperties)
  have hτ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hper0 := hz1 0 hτ
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  set G : ℂ → ℝ := fun w => planarDefectDensity t₀ t' (cylinderMetric 0) F w * (cylinderMetric 0).volumeDensity w with hG
  have hcont : Continuous G := by
    have h1 := (contDiffOn_univ.1 ((Fact.out : PointwiseSumOfSquaresIdentity) (cylinderMetric 0) Set.univ hsm t₀ t' F ht₀ ht'
      hF.contDiffOn).2.2.1).continuous
    have hσ := (contDiffOn_univ.1 hsm.contDiffOn_logConformalFactor).continuous
    have hP' := (contDiffOn_univ.1 hsm.contDiffOn_firstFiberWarp).continuous
    have hQ := (contDiffOn_univ.1 hsm.contDiffOn_secondFiberWarp).continuous
    have h2 : Continuous (cylinderMetric 0).volumeDensity := by
      show Continuous fun w => Real.exp (2 * (cylinderMetric 0).logConformalFactor w) * ((cylinderMetric 0).firstFiberWarp w * (cylinderMetric 0).secondFiberWarp w)
      fun_prop
    exact h1.mul h2
  have hper : ∀ w, G (w + piMulI) = G w := by
    intro w
    have hchg : ConformalCoordChange Set.univ (cylinderMetric 0) Set.univ (cylinderMetric 0) (fun w => w + piMulI) (fun _ => 0) := by
      refine ⟨hsm, hsm, (differentiable_id.add_const _).differentiableOn, fun _ _ => trivial,
        contDiffOn_const, fun z _ => ?_, fun z _ => (hper0 z).2.1.symm, fun z _ => (hper0 z).2.2.symm⟩
      simp [(hper0 z).1]
    have hcov := (Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ hchg (star imaginaryUnitGauge) (Unitary.star_mem hnG) F hF.contDiffOn
    have hpull : fieldPullback (fun w => w + piMulI) (fun z => rotationLift ((fun _ => (0 : ℝ)) z) (star imaginaryUnitGauge)) F = F := by
      funext w'
      simp only [fieldPullback, rotationLift_zero]
      exact (hFp w').symm
    have hd := ((hcov.2 w trivial).2.2.1 t₀ t').2
    rw [hpull] at hd
    simp only [hG]
    rw [← hd]
    congr 1
    simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, (hper0 w).1, (hper0 w).2.1, (hper0 w).2.2]
  have hz : ∀ w, G w = (fun z => planarDefectDensity t₀ t' (warpedMetric 0) (ofCylinderFrame F) z * (warpedMetric 0).volumeDensity z) (Complex.exp w) *
      ‖Complex.exp w‖ ^ 2 := by
    intro w
    obtain ⟨-, -, -, hd, hv⟩ := ((Fact.out : EquationsChartCompatibility) t₀ t' e _ _ hc0 hc0 hP.isEquivariant).2.1 0 hτ w
    simp only [hG]
    rw [show planarDefectDensity t₀ t' (cylinderMetric 0) F w = planarDefectDensity t₀ t' (cylinderMetric 0) (toCylinderFrame (ofCylinderFrame F)) w by rw [hc0F], hd, hv]; ring
  have hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1) := fun z => by
    have := hP.eq_conj_rotation z; rwa [exp_neg_pi_mul_I, neg_one_mul] at this
  have hu : ∀ w, G w = (fun u => planarDefectDensity t₀ t' branchedCoverMetric cU u * branchedCoverMetric.volumeDensity u) (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2 := by
    intro w
    obtain ⟨-, -, -, hd, hv⟩ :=
      ((Fact.out : EquationsChartCompatibility) t₀ t' e cU cU hU.contDiff.contDiffOn hU.contDiff.contDiffOn hP.isEquivariant).2.2 hrot w
    have hGF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsm k0 hk0 (toCylinderFrameOfBranched cU) hf.contDiffOn
    obtain ⟨-, -, -, -, -, -, -, -, -, hdfc, -⟩ := hGF.2.2.2 w trivial
    simp only [hG]
    rw [hFdef, hdfc t₀ t', hd, hv]; ring
  exact ((Fact.out : PlaneIntegrabilityEquivalence) G _ _ hcont hper hz hu).2 hU.integrable_defect

end CylinderFarField
end MonopoleEquations
