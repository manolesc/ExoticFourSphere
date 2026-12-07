import MonopoleEquations.WeightedAnalysis.UnitaryCommutatorComponents
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

theorem eq_commutator_of_eq_conj_sub {g d X : GaugeAmbientAlgebra 2 2} (hu : star g * g = 1) (hX : X = g * X * star g - d * star g) :
    d = g * X - X * g := by
  have hdg : d * star g = g * X * star g - X := by
    rw [eq_sub_iff_add_eq] at hX ⊢
    rw [← hX]
    exact add_comm _ _
  calc d = d * (star g * g) := by rw [hu, mul_one]
    _ = (d * star g) * g := by rw [mul_assoc]
    _ = g * X * (star g * g) - X * g := by rw [hdg, sub_mul, mul_assoc (g * X)]
    _ = g * X - X * g := by rw [hu, mul_one]

theorem gaugePart_fibreOne : (ModelDeformationComplex.fibreOne : ModelFibreAlgebra).gaugePart = 1 :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep isQuaternionicUnitary_bifundamentalDoubletFirstRep).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 1 1).1

theorem actsTrivially_of_gaugeAct_eq_self [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties] [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas]
    (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) :
    ∀ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct s g u = u → 𝒮.ActsTrivially g := by
  intro g hg hact
  obtain ⟨hinj, hone, -, -, -, ⟨hρX1, hρY1, -⟩, -, hρM1, -, hnab1, -, -, -, hIsG⟩ :=
    (Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 hM
  have hgs := (hM.mem_gaugeGroup_iff g).1 hg
  obtain ⟨hc, -, -, hdz⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  have hG : IsSmoothUnitaryGauge originComplement (gaugeTransformation g) := (hIsG g hg).1
  have hfix : ∀ z ∈ originComplement, planarGaugeAction (D.warpedMetricAt s) (gaugeTransformation g) (D.configuration s u.1) z = D.configuration s u.1 z := by
    intro z hz
    rw [← ((hdz z hz).2.2.2.1 g hg).1, hact]
  have hGF := (Fact.out : GaugeActionCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) (gaugeTransformation g) hG (D.configuration s u.1) hc
  have hder : ∀ z ∈ originComplement, derivAlongReal (gaugeTransformation g) z = gaugeTransformation g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u.1) z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u.1) z) * gaugeTransformation g z ∧
      derivAlongImag (gaugeTransformation g) z = gaugeTransformation g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u.1) z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u.1) z) * gaugeTransformation g z := by
    intro z hz
    obtain ⟨hAt, hAh, -, -, -, -, htA, htH, -⟩ := hGF.2.2.2 z hz
    have hu : star (gaugeTransformation g z) * gaugeTransformation g z = 1 := Unitary.star_mul_self_of_mem (hgs.2 z hz).1
    have e1 : potentialRe (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) (gaugeTransformation g) (D.configuration s u.1)) z = potentialRe (D.warpedMetricAt s) (D.configuration s u.1) z := by
      simp only [potentialRe]; rw [hfix z hz]
    have e2 : potentialIm (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) (gaugeTransformation g) (D.configuration s u.1)) z = potentialIm (D.warpedMetricAt s) (D.configuration s u.1) z := by
      simp only [potentialIm]; rw [hfix z hz]
    rw [e1] at hAt
    rw [e2] at hAh
    refine ⟨eq_commutator_of_eq_conj_sub hu ?_, eq_commutator_of_eq_conj_sub hu ?_⟩
    · have := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra hAt
      rwa [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, htA] at this
    · have := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra hAh
      rwa [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, htH] at this
  have hlim : Tendsto (gaugeTransformation g) (cocompact ℂ) (𝓝 1) := by
    have h := (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).2.2.2.2
    rw [hgs.1, one_smul] at h
    have := (FibreAlgebraLinearMaps.algebraComponent.continuous.tendsto _).comp h
    rwa [FibreAlgebraLinearMaps.algebraComponent_apply, gaugePart_fibreOne] at this
  have hone' : ∀ z ∈ originComplement, gaugeTransformation g z = 1 := by
    intro z hz
    refine eq_one_of_unitary_of_components_eq_one (hgs.2 z hz).1 (fun a => ?_) (fun b => ?_)
    · rw [apply_eq_apply_one_of_map_commutator_eq_zero hG.contDiffOn _ _ (fun z hz => (hder z hz).1) (fun z hz => (hder z hz).2) hlim (quaternionComponentReCLM a)
        (quaternionComponentReCLM_commutator a) z hz]
      show ((1 : GaugeAmbientAlgebra 2 2).1 a).re = 1
      simp
    · rw [apply_eq_apply_one_of_map_commutator_eq_zero hG.contDiffOn _ _ (fun z hz => (hder z hz).1) (fun z hz => (hder z hz).2) hlim (complexComponentReCLM b)
        (complexComponentReCLM_commutator b) z hz]
      show ((1 : GaugeAmbientAlgebra 2 2).2 b).re = 1
      simp
  have hg1 : g = 𝒮.one := by
    refine hinj g 𝒮.one fun z hz => ?_
    rw [(hone z hz).1, (hgs.2 z hz).2, hone' z hz]
    exact ((Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep isQuaternionicUnitary_bifundamentalDoubletFirstRep _ (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep isQuaternionicUnitary_bifundamentalDoubletFirstRep).1.choose_spec).1
  subst hg1
  refine ⟨fun t u' => ?_, hρY1, hρM1⟩
  simp [ScaledGaugeSliceSystem.gaugeAct, hρX1, hnab1]

end GaugeActionFreeness
end MonopoleEquations
