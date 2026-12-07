import MonopoleEquations.WeightedAnalysis.GaugeGroupActionEquations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
section
variable [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties]
  [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem covariantDeriv_eq_sub : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covariantDeriv t g = 𝒮.configRightMul g u - 𝒮.configLeftMul (𝒮.gaugeAct t g u) g := by
  intro t g hg u
  have MD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  have hG : GaugeActionCoordFormulas := Fact.out
  have hF : FieldComponentProperties := Fact.out
  have hMW := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have hsm := metric_smoothOn_puncturedPlane D hD t
  obtain ⟨hc1, hGg, hT⟩ := mem_gaugeGroup_spec hD h𝒮 hg
  have hcu := (MD t u).1
  obtain ⟨-, -, -, hGz⟩ := hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation g) hGg (D.configuration t u.1) hcu
  obtain ⟨L, hLm⟩ := exists_continuousBilinear_fibreAlgebra_mul
  have hW := (Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary L hLm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcm, -⟩ := hF
  apply rapidEquivariantSubmodule_ext
  intro z hz
  set u' := 𝒮.gaugeAct t g u with hu'
  obtain ⟨hAt, hAh, h1, h3, hph, -, hXt, hXh, -⟩ := hGz z hz
  have hact : D.configuration t u'.1 z = planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (D.configuration t u.1) z := (((MD t u).2.2.2 z hz).2.2.2.1 g hg).1
  have hGu := hGg.mem_unitary z hz
  have hGd : DifferentiableAt ℝ (gaugeTransformation g) z := differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hGg.contDiffOn hz
  have hTJ : ∀ ξ, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) =
      (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ξ)).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)) := fun ξ => (hW.2.2.2.2.2.2.2 _ hGu ξ).1
  have hevT : fibreAlgebraFunction g =ᶠ[𝓝 z] fun y => bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g y) :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) hT
  have hdt : derivAlongReal (fibreAlgebraFunction g) z = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal (gaugeTransformation g) z * star (gaugeTransformation g z)))).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)) := by
    simp only [derivAlongReal]; rw [hevT.fderiv_eq]; exact fderiv_unitaryRep_comp hGd hGu 1 hXt
  have hdh : derivAlongImag (fibreAlgebraFunction g) z = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag (gaugeTransformation g) z * star (gaugeTransformation g z)))).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)) := by
    simp only [derivAlongImag]; rw [hevT.fderiv_eq]; exact fderiv_unitaryRep_comp hGd hGu Complex.I hXh
  have wa0 : D.baseConnectionWeight t z ≠ 0 := (hMW.2.2.2.2.2.2.1.pos t z hz).ne'
  have wh0 : D.fiberConnectionWeight t z ≠ 0 := (hMW.2.2.2.2.2.2.2.1.pos t z hz).ne'
  have wf0 : D.spinorWeight t z ≠ 0 := (hMW.2.2.2.2.2.2.2.2.1.pos t z hz).ne'
  have hx0 : D.baseConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst 0) = (D.configuration t u.1 z).fst 0 - (D.referenceConfigurationAt t z).fst 0 := by
    rw [configuration_apply]; change _ = ((D.referenceConfigurationAt t z).fst 0 + (D.fieldNormalization t z (u.1 z)).fst 0) - _; rw [fieldNormalization_fst_zero]; abel
  have hx1 : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst 1) = (D.configuration t u.1 z).fst 1 - (D.referenceConfigurationAt t z).fst 1 := by
    rw [configuration_apply]; change _ = ((D.referenceConfigurationAt t z).fst 1 + (D.fieldNormalization t z (u.1 z)).fst 1) - _; rw [fieldNormalization_fst_one]; abel
  have hx2 : D.baseConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst 2) = (D.configuration t u.1 z).fst 2 - (D.referenceConfigurationAt t z).fst 2 := by
    rw [configuration_apply]; change _ = ((D.referenceConfigurationAt t z).fst 2 + (D.fieldNormalization t z (u.1 z)).fst 2) - _; rw [fieldNormalization_fst_two]; abel
  have hx3 : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst 3) = (D.configuration t u.1 z).fst 3 - (D.referenceConfigurationAt t z).fst 3 := by
    rw [configuration_apply]; change _ = ((D.referenceConfigurationAt t z).fst 3 + (D.fieldNormalization t z (u.1 z)).fst 3) - _; rw [fieldNormalization_fst_three]; abel
  have hxs : D.spinorWeight t z • (u.1 z).snd = (D.configuration t u.1 z).snd - (D.referenceConfigurationAt t z).snd := by
    rw [configuration_apply]; change _ = ((D.referenceConfigurationAt t z).snd + (D.fieldNormalization t z (u.1 z)).snd) - _; rw [fieldNormalization_snd]; abel
  have hy0' : D.baseConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 0) = (D.configuration t u'.1 z).fst 0 - (D.referenceConfigurationAt t z).fst 0 := by
    rw [configuration_apply D t z u'.1]; change _ = ((D.referenceConfigurationAt t z).fst 0 + (D.fieldNormalization t z (u'.1 z)).fst 0) - _; rw [fieldNormalization_fst_zero]; abel
  have hy1' : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 1) = (D.configuration t u'.1 z).fst 1 - (D.referenceConfigurationAt t z).fst 1 := by
    rw [configuration_apply D t z u'.1]; change _ = ((D.referenceConfigurationAt t z).fst 1 + (D.fieldNormalization t z (u'.1 z)).fst 1) - _; rw [fieldNormalization_fst_one]; abel
  have hy2' : D.baseConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 2) = (D.configuration t u'.1 z).fst 2 - (D.referenceConfigurationAt t z).fst 2 := by
    rw [configuration_apply D t z u'.1]; change _ = ((D.referenceConfigurationAt t z).fst 2 + (D.fieldNormalization t z (u'.1 z)).fst 2) - _; rw [fieldNormalization_fst_two]; abel
  have hy3' : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 3) = (D.configuration t u'.1 z).fst 3 - (D.referenceConfigurationAt t z).fst 3 := by
    rw [configuration_apply D t z u'.1]; change _ = ((D.referenceConfigurationAt t z).fst 3 + (D.fieldNormalization t z (u'.1 z)).fst 3) - _; rw [fieldNormalization_fst_three]; abel
  have hys' : D.spinorWeight t z • (u'.1 z).snd = (D.configuration t u'.1 z).snd - (D.referenceConfigurationAt t z).snd := by
    rw [configuration_apply D t z u'.1]; change _ = ((D.referenceConfigurationAt t z).snd + (D.fieldNormalization t z (u'.1 z)).snd) - _; rw [fieldNormalization_snd]; abel
  have g0 : (D.configuration t u'.1 z).fst 0 = InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 0) -
      Real.exp (-(D.warpedMetricAt t).logConformalFactor z) • InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal (gaugeTransformation g) z * star (gaugeTransformation g z)) := by
    apply eq_of_exp_smul_eq_exp_smul (σ := (D.warpedMetricAt t).logConformalFactor z)
    rw [hact]
    change potentialRe (D.warpedMetricAt t) (planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (D.configuration t u.1)) z = _
    rw [hAt, smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, ← map_smul]
    rfl
  have g2 : (D.configuration t u'.1 z).fst 2 = InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 2) -
      Real.exp (-(D.warpedMetricAt t).logConformalFactor z) • InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag (gaugeTransformation g) z * star (gaugeTransformation g z)) := by
    apply eq_of_exp_smul_eq_exp_smul (σ := (D.warpedMetricAt t).logConformalFactor z)
    rw [hact]
    change potentialIm (D.warpedMetricAt t) (planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (D.configuration t u.1)) z = _
    rw [hAh, smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, ← map_smul]
    rfl
  have g1' : (D.configuration t u'.1 z).fst 1 = InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 1) := by
    rw [hact]; exact h1
  have g3 : (D.configuration t u'.1 z).fst 3 = InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 3) := by
    rw [hact]; exact h3
  have gs : (D.configuration t u'.1 z).snd = bifundamentalDoubletFirstRep.groupAction (gaugeTransformation g z) ((D.configuration t u.1 z).snd) := by
    rw [hact]; exact hph
  have hy0 := hy0'.trans (by rw [g0])
  have hy2 := hy2'.trans (by rw [g2])
  have hy1 : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 1) =
      InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 1) - (0 : ℝ) • (0 : GaugeAlgebra) - (D.referenceConfigurationAt t z).fst 1 := by
    rw [hy1', g1']; simp
  have hy3 : D.fiberConnectionWeight t z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u'.1 z).fst 3) =
      InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g z) ((D.configuration t u.1 z).fst 3) - (0 : ℝ) • (0 : GaugeAlgebra) - (D.referenceConfigurationAt t z).fst 3 := by
    rw [hy3', g3]; simp
  have hys := hys'.trans (by rw [gs])
  rw [h𝒮.covariantDerivative_apply t g z hz, Submodule.coe_sub, Pi.sub_apply, h𝒮.rightMul_apply g u z hz, h𝒮.leftMul_apply u' g z hz, hc1]
  unfold CouplingPath.gaugeCovariantDerivative
  rw [hdt, hdh, hT z hz]
  simp only [(hcm _ _).2]
  refine fibreTensor_ext (fun i => ?_) ?_
  · rw [fibreTensor_toLp_fst, fibreTensor_sub_fst, fibreTensor_toLp_fst, fibreTensor_toLp_fst]
    fin_cases i
    · exact inv_smul_commutator_eq_sub_of_intertwine hTJ wa0 rfl hx0 hy0
    · exact inv_smul_commutator_eq_sub_of_intertwine (e := 0) (X := 0) hTJ wh0 (by simp) hx1 hy1
    · exact inv_smul_commutator_eq_sub_of_intertwine hTJ wa0 rfl hx2 hy2
    · exact inv_smul_commutator_eq_sub_of_intertwine (e := 0) (X := 0) hTJ wh0 (by simp) hx3 hy3
  · rw [fibreTensor_toLp_snd, fibreTensor_sub_snd, fibreTensor_toLp_snd, fibreTensor_toLp_snd, positivePart_gaugeToFibreAlgebra]
    exact inv_smul_map_sub_self_eq_neg_sub wf0 hxs hys

end
end MonopoleEquations.FieldEquationGaugeEquivariance
