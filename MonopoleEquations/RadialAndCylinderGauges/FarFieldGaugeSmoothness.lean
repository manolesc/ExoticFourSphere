import MonopoleEquations.RadialAndCylinderGauges.FarFieldShiftRelationGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem exp_mem_puncturedPlane (w : ℂ) : Complex.exp w ∈ puncturedPlane := fun h0 => Complex.exp_ne_zero w h0

theorem gaugeAction_contDiff_isGaugePeriodic_spinorField [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact GaugeActionCoordFormulas] [Fact ActionKernelProperties] {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : ℂ → FieldSpace} (hf : ContDiff ℝ ∞ f) (hfp : IsGaugePeriodic h f) {k0 : ℂ → GaugeAmbientAlgebra 2 2}
    (hk0 : IsSmoothUnitaryGauge Set.univ k0) (hk0s : SatisfiesShiftRelation Set.univ h 1 k0) :
    (cylinderMetric 0).IsSmoothPositiveOn Set.univ ∧ ContDiff ℝ ∞ (planarGaugeAction (cylinderMetric 0) k0 f) ∧ IsGaugePeriodic (star imaginaryUnitGauge) (planarGaugeAction (cylinderMetric 0) k0 f) ∧
      ∀ w, spinorField (planarGaugeAction (cylinderMetric 0) k0 f) w = bifundamentalDoubletFirstRep.groupAction (k0 w) (spinorField f w) := by
  obtain ⟨hchg, -⟩ := (Fact.out : BranchedCylinderCoverProperties)
  have hsm := hchg.isSmoothPositiveOn_source
  obtain ⟨-, -, -, -, -, hz6⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨h1G, -⟩ := (Fact.out : ActionKernelProperties)
  have hGF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsm k0 hk0 f hf.contDiffOn
  exact ⟨hsm, contDiffOn_univ.1 hGF.1,
    (hz6 0 ⟨le_refl _, zero_le_one⟩ h 1 k0 f hh h1G hk0 hk0s hf hfp).1,
    fun w => (hGF.2.2.2 w trivial).2.2.2.2.1⟩

theorem ofCylinderFrame_contDiffOn_and_spinorField_exp [Fact CylinderCoverProperties] (F : ℂ → FieldSpace) (hF : ContDiff ℝ ∞ F) (hFp : IsGaugePeriodic (star imaginaryUnitGauge) F) :
    ContDiffOn ℝ ∞ (ofCylinderFrame F) puncturedPlane ∧ toCylinderFrame (ofCylinderFrame F) = F ∧ (∀ w, spinorField (ofCylinderFrame F) (Complex.exp w) = spinorPlaneFrame F w) ∧
    (∀ w, spinorField (ofCylinderFrame F) (Complex.exp w) = bifundamentalDoubletFirstRep.positiveAction negationLift (spinorField (ofCylinderFrame F) (Complex.exp (w + piMulI)))) ∧
    ContDiff ℝ ∞ (fun w => spinorField (ofCylinderFrame F) (Complex.exp w)) := by
  obtain ⟨-, hz2, hz3, -⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨hc0, hc0F, hc0z⟩ := hz3 F hF hFp
  refine ⟨hc0, hc0F, fun w => ?_, fun w => ?_, ?_⟩
  · rw [← (hz2 (ofCylinderFrame F)).2.1 w, hc0F]
  · have hz := hc0z (Complex.exp w) (exp_mem_puncturedPlane w)
    have e1 : Complex.exp (w + piMulI) = -Complex.exp w := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [spinorField]; rw [e1, ← fieldSymmetryAction_snd, ← hz]
  · exact (orthogonalSumSnd _ _).contDiff.comp (hc0.comp_contDiff
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ) exp_mem_puncturedPlane)

theorem perturbedEquations_ofCylinderFrame_gaugeAction_eq_zero [Fact EquationsChartCompatibility] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact BranchedCylinderCoverProperties] (t₀ t' R₁ R₂ R : ℝ) (e : ℂ → BoundedPolynomialMap)
    (hP : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (h : GaugeAmbientAlgebra 2 2) (cU : ℂ → FieldSpace) (hU : IsEquivariantFiniteDefectSolution t₀ t' R (polynomialToBranchedFrame e) h cU)
    (k0 : ℂ → GaugeAmbientAlgebra 2 2) (hk0 : IsSmoothUnitaryGauge Set.univ k0)
    (hc0 : ContDiffOn ℝ ∞ (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) puncturedPlane)
    (hc0F : toCylinderFrame (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) = planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU)) :
    ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) z = 0 := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  obtain ⟨hchg, hcu, -⟩ := (Fact.out : BranchedCylinderCoverProperties)
  have hfcd : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU) := (hcu cU).2.2.2.1 hU.contDiff.contDiffOn
  have hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1) := fun z => by
    have := hP.eq_conj_rotation z; rwa [exp_neg_pi_mul_I, neg_one_mul] at this
  obtain ⟨htoCP, -, h3⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e cU cU hU.contDiff.contDiffOn hU.contDiff.contDiffOn hP.isEquivariant
  obtain ⟨-, h2c, -⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e _ _ hc0 hc0 hP.isEquivariant
  set w := Complex.log z
  have hw : Complex.exp w = z := Complex.exp_log hz0
  have hGF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hchg.isSmoothPositiveOn_source k0 hk0 (toCylinderFrameOfBranched cU) hfcd.contDiffOn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, heqnE, -⟩ := hGF.2.2.2 w trivial
  have hA : equationSymmetryAction (rotationLift w.im 1) (perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) (Complex.exp w)) = 0 := by
    rw [← (h2c 0 ⟨le_refl _, zero_le_one⟩ w).1, hc0F, heqnE (polynomialToCylinderFrame e) (doubletCouplings t₀ t') (htoCP w),
      ((h3 hrot) w).1, hU.eqn_eq_zero, map_zero, map_zero]
  obtain ⟨hAA, -, -, -, hrk, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hk := hrk w.im 1 (one_mem _)
  have hn := (hAA _ _ hk hk).2.2.2.2.1 (perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e (ofCylinderFrame (planarGaugeAction (cylinderMetric 0) k0 (toCylinderFrameOfBranched cU))) (Complex.exp w))
  rw [hA, norm_zero] at hn
  rw [← hw]; exact norm_eq_zero.1 hn.symm

end CylinderFarField
end MonopoleEquations
