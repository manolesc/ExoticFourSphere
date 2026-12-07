import MonopoleEquations.WeightedAnalysis.SecondOrderBlockOperators
open scoped Topology RealInnerProductSpace ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockOperators
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem continuous_complexCoord : Continuous planeComplexCoord := by
  have e : planeComplexCoord = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [e]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 2))

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem eventuallyEq_comp_complexCoord {A : Type} {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    (fun x => f (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding z)] (fun x => g (planeComplexCoord x)) := by
  have := continuous_complexCoord.continuousAt (x := complexEmbedding z)
  rw [ContinuousAt, complexCoord_complexEmbedding] at this
  exact this.eventually h

theorem gaugeFixingCondition_congr_of_eventuallyEq (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v v' : ℂ → FieldSpace) (z : ℂ) (h : v =ᶠ[𝓝 z] v') :
    gaugeFixingCondition t m c v z = gaugeFixingCondition t m c v' z := by
  have h2 : liftedPotential v =ᶠ[𝓝 (complexEmbedding z)] liftedPotential v' := (eventuallyEq_comp_complexCoord h).mono fun x hx => by simp [liftedPotential, hx]
  unfold gaugeFixingCondition codiffSelfDualOperator covariantFirstOrderOperator covariantDerivAlong Frame.directionalDeriv
  rw [h2.fderiv_eq, h2.eq_of_nhds, h.eq_of_nhds]

theorem infinitesimalGaugeAction_congr_of_eventuallyEq (m : WarpedMetric) (c : ℂ → FieldSpace) {ξ ξ' : ℂ → GaugeAlgebra} {z : ℂ} (h : ξ =ᶠ[𝓝 z] ξ') :
    planarInfinitesimalGaugeAction m c ξ z = planarInfinitesimalGaugeAction m c ξ' z := by
  have h2 := eventuallyEq_comp_complexCoord h
  unfold planarInfinitesimalGaugeAction QuaternionicRepresentation.infinitesimalGaugeAction covariantDeriv covariantDerivAlong Frame.directionalDeriv
  simp only [h2.fderiv_eq, h2.eq_of_nhds]

theorem eqOn_infinitesimalGaugeAction_of_eqOn (m : WarpedMetric) (c : ℂ → FieldSpace) {ξ ξ' : ℂ → GaugeAlgebra} {U : Set ℂ} (hU : IsOpen U)
    (h : Set.EqOn ξ ξ' U) : Set.EqOn (planarInfinitesimalGaugeAction m c ξ) (planarInfinitesimalGaugeAction m c ξ') U := fun z hz =>
  infinitesimalGaugeAction_congr_of_eventuallyEq m c (Filter.eventually_of_mem (hU.mem_nhds hz) h)

theorem isWeight_weightedPairingRatio [Fact WeightProperties] [Fact WeightClassProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : IsWeight (D.weightedPairingRatio s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hN, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  exact (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hN s

theorem weightedPairingRatio_neg [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.weightedPairingRatio s (-z) = D.weightedPairingRatio s z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  exact (hev s z).2.2.2.2.2.2.1

theorem exists_local_inv_weightedPairingRatio_smul [Fact CutoffProperties] [Fact WeightProperties] [Fact WeightClassProperties] [Fact ScaleFunctionsProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    (ζ : rapidEquivariantSubmodule gaugeNegationSymmetry) {z0 : ℂ} (hz0 : z0 ∈ originComplement) :
    ∃ (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) (U : Set ℂ), IsOpen U ∧ z0 ∈ U ∧ U ⊆ originComplement ∧ ∀ x ∈ U, γ.1 x = (D.weightedPairingRatio s x)⁻¹ • ζ.1 x := by
  have hN := isWeight_weightedPairingRatio hD s
  have hf : ContDiffOn ℝ ∞ (fun x => (D.weightedPairingRatio s x)⁻¹ • ζ.1 x) originComplement :=
    (hN.contDiffOn.inv fun x hx => (hN.pos x hx).ne').smul (ζ.2.1 0).contDiffOn
  have he : ∀ z ∈ originComplement, (fun x => (D.weightedPairingRatio s x)⁻¹ • ζ.1 x) z = gaugeNegationSymmetry ((fun x => (D.weightedPairingRatio s x)⁻¹ • ζ.1 x) (-z)) :=
    fun z _ => by
      simp only [map_smul, weightedPairingRatio_neg hD]
      rw [← ζ.2.2.2 z]
  obtain ⟨hc1, -, hc3⟩ := (Fact.out : CutoffProperties)
  refine ⟨⟨_, (hc3 GaugeAlgebra gaugeNegationSymmetry _ hf he).1 ⌈slowWeight z0⌉₊⟩, originComplement ∩ slowWeight ⁻¹' Iio ((⌈slowWeight z0⌉₊ : ℝ) + 1), ?_, ⟨hz0, ?_⟩,
    inter_subset_left, ?_⟩
  · exact isWeight_slowWeight.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_puncturedPlane isOpen_Iio
  · show slowWeight z0 < ⌈slowWeight z0⌉₊ + 1
    have := Nat.le_ceil (slowWeight z0); linarith
  · rintro x ⟨hx, hx2⟩
    show exhaustionCutoff ⌈slowWeight z0⌉₊ x • _ = _
    rw [((hc1 ⌈slowWeight z0⌉₊).2.2.2 x).2.2.2.1 hx (le_of_lt hx2), one_smul]

section
variable [Fact FieldComponentProperties]
theorem deformationEquationProj_deformationEquationIncl (a : EquationSpace) : deformationEquationProj (deformationEquationIncl a) = a := by
  simpa using congrArg (fun L : EquationSpace →L[ℝ] EquationSpace => L a) (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.1
theorem deformationGaugeProj_deformationGaugeIncl (a : GaugeAlgebra) : deformationGaugeProj (deformationGaugeIncl a) = a := by
  simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] GaugeAlgebra => L a) (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.1
theorem deformationEquationProj_deformationGaugeIncl (a : GaugeAlgebra) : deformationEquationProj (deformationGaugeIncl a) = 0 := by
  simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] EquationSpace => L a) (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.1
theorem deformationGaugeProj_deformationEquationIncl (a : EquationSpace) : deformationGaugeProj (deformationEquationIncl a) = 0 := by
  simpa using congrArg (fun L : EquationSpace →L[ℝ] GaugeAlgebra => L a) (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.1
end

section
variable [Fact StandardScaleOperatorBounds] [Fact WeightOperatorProperties] [Fact CodiffAdjointInfinitesimalAction] [Fact ScaleFunctionsProperties] [Fact FieldComponentProperties] [Fact CutoffProperties] [Fact WeightProperties]
  [Fact WeightClassProperties]
variable {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮) {s : ℝ} {sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)}
  {O : SecondOrderBlockOperators D 𝒮 s sW} (hO : O.IsAdmissible)

theorem deformationOperator_apply_of_mem (hO : O.IsAdmissible) (u : rapidEquivariantSubmodule fieldNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (O.deformationOperator u).1 z = deformationEquationIncl ((𝒮.equationDeriv s 0 u).1 z) + deformationGaugeIncl ((𝒮.gaugeFixing s 0 u).1 z) := by
  simp only [SecondOrderBlockOperators.deformationOperator, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, Pi.add_apply]
  rw [hO.equationIncl_representsMultiplication _ z hz, hO.gaugeIncl_representsMultiplication _ z hz]

include hD h𝒮 hO in
theorem exists_local_deformationOp_adjoint_inclGauge_eq (ζ : rapidEquivariantSubmodule gaugeNegationSymmetry) {z0 : ℂ} (hz0 : z0 ∈ originComplement) : ∃ (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) (U : Set ℂ), IsOpen U ∧ z0 ∈ U ∧
    U ⊆ originComplement ∧ (∀ x ∈ U, γ.1 x = (D.weightedPairingRatio s x)⁻¹ • ζ.1 x) ∧
    Set.EqOn (O.deformationOp (O.deformationAdjoint (O.inclGauge ζ))).1 (-O.deformationSecondOrderOp (O.deformationOperator (O.scaledInfinitesimalAction γ))).1 U := by
  obtain ⟨γ, U, hU, hzU, hUO, hγ⟩ := exists_local_inv_weightedPairingRatio_smul hD s ζ hz0
  refine ⟨γ, U, hU, hzU, hUO, hγ, ?_⟩
  have h1 : Set.EqOn (O.gaugeSecondOrderOp γ).1 ζ.1 U := fun x hx => by
    rw [hO.gaugePairingScale_representsMultiplication γ x (hUO hx), hγ x hx]
    have := (isWeight_weightedPairingRatio hD s).pos x (hUO hx)
    simp [smul_smul, inv_mul_cancel₀ this.ne']
  have h3 := eqOn_of_representsFirstOrderOperator hO.formalAdjoint_representsFirstOrderOperator hU hUO (eqOn_of_representsMultiplication hO.gaugeIncl_representsMultiplication hUO h1)
  rw [deformationAdjoint_inclGauge_gaugeSecondOrderOp hD h𝒮 hO] at h3
  have h4 := eqOn_of_representsFirstOrderOperator hO.conjugatedOperator_representsFirstOrderOperator hU hUO h3.symm
  rwa [map_neg, deformationOp_fieldSecondOrderOp hD hO] at h4

include hD h𝒮 hO in
theorem projEquation_deformationOp_adjoint_inclGauge_apply (ζ : rapidEquivariantSubmodule gaugeNegationSymmetry) {z0 : ℂ} (hz0 : z0 ∈ originComplement) :
    (O.projEquation (O.deformationOp (O.deformationAdjoint (O.inclGauge ζ)))).1 z0 = -O.pointwiseGaugeToEquation z0 (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 z0)) := by
  obtain ⟨γ, U, -, hzU, hUO, hγ, hE⟩ := exists_local_deformationOp_adjoint_inclGauge_eq hD h𝒮 hO ζ hz0
  have hL := ((Fact.out : WeightOperatorProperties) D hD s).2.2 z0 hz0
  have hNi : ∀ b, D.equationPairingScale s z0 (deformationGaugeIncl b) = D.weightedPairingRatio s z0 • deformationGaugeIncl b := fun b => by
    simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] DeformationTarget => L b) hL.2.2.2.2.2.1
  have hN := ((isWeight_weightedPairingRatio hD s).pos z0 hz0).ne'
  rw [hO.equationProj_representsMultiplication _ z0 hz0, hE hzU, Submodule.coe_neg, Pi.neg_apply, map_neg, hO.deformationPairingScale_representsMultiplication _ z0 hz0, deformationOperator_apply_of_mem hO _ hz0,
    equationDeriv_scaledInfinitesimalAction_apply hO γ hz0, hγ z0 hzU]
  congr 1
  by_cases hs : ‖z0‖ < 1 / 2
  · rw [hO.actionCoeff_eq_zero_of_norm_lt_half z0 hz0 hs]
    simp [hNi, deformationEquationProj_deformationGaugeIncl]
  · rw [hL.2.2.2.2.2.2.1 (not_lt.1 hs)]
    simp [map_smul, deformationEquationProj_deformationEquationIncl, deformationEquationProj_deformationGaugeIncl, smul_smul, mul_inv_cancel₀ hN]

include hD h𝒮 hO in
theorem gaugeFixingCondition_eq_zero_of_gaugeBlock_eq_zero [Fact RealizationFieldEquationFormulas] (ζ : rapidEquivariantSubmodule gaugeNegationSymmetry) (hQ : O.projGauge (O.deformationOp (O.deformationAdjoint (O.inclGauge ζ))) = 0) {z0 : ℂ} (hz0 : z0 ∈ originComplement) :
    gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => (connectionWeight x / D.weightedPairingRatio s x) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 x)) z0 = 0 := by
  obtain ⟨γ, U, hU, hzU, hUO, hγ, hE⟩ := exists_local_deformationOp_adjoint_inclGauge_eq hD h𝒮 hO ζ hz0
  obtain ⟨-, -, -, hpt⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 s 0
  have hN := ((isWeight_weightedPairingRatio hD s).pos z0 hz0).ne'
  have h0 := congrArg (fun u : rapidEquivariantSubmodule gaugeNegationSymmetry => u.1 z0) hQ
  simp only [Submodule.coe_zero, Pi.zero_apply] at h0
  have hpN : ∀ w, deformationGaugeProj (D.equationPairingScale s z0 w) = D.weightedPairingRatio s z0 • deformationGaugeProj w := fun w => by
    simp [CouplingPath.equationPairingScale, deformationGaugeProj_deformationGaugeIncl, deformationGaugeProj_deformationEquationIncl]
  rw [hO.gaugeProj_representsMultiplication _ z0 hz0, hE hzU, Submodule.coe_neg, Pi.neg_apply, map_neg, hO.deformationPairingScale_representsMultiplication _ z0 hz0, deformationOperator_apply_of_mem hO _ hz0,
    hpN, map_add, deformationGaugeProj_deformationEquationIncl, deformationGaugeProj_deformationGaugeIncl, zero_add, neg_eq_zero, smul_eq_zero] at h0
  have hδ := h0.resolve_left hN
  have hp := hpt z0 hz0
  rw [(hp.2.2.2.2.2.1 (O.scaledInfinitesimalAction γ)).2] at hδ
  obtain ⟨e, he⟩ := hp.2.2.1
  have hg : gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1) (D.variation s (O.scaledInfinitesimalAction γ).1) z0 = 0 := by
    apply e.injective
    show (e : GaugeAlgebra →L[ℝ] GaugeAlgebra) _ = (e : GaugeAlgebra →L[ℝ] GaugeAlgebra) 0
    rw [he, hδ, map_zero]
  have hcfg : D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1 = D.referenceConfigurationAt s := funext fun x => by simp [CouplingPath.configuration, CouplingPath.variation]
  rw [hcfg] at hg
  rw [← hg]
  refine gaugeFixingCondition_congr_of_eventuallyEq _ _ _ _ _ _ (Filter.eventually_of_mem (hU.mem_nhds hzU) fun x hx => ?_)
  rw [show O.scaledInfinitesimalAction γ = 𝒮.infinitesimalAction s 0 (0, O.gaugeScalar γ) from rfl, ((hpt x (hUO hx)).2.2.2.2.2.2 (0, O.gaugeScalar γ)), hcfg]
  refine eqOn_infinitesimalGaugeAction_of_eqOn _ _ hU (fun y hy => ?_) hx
  simp only [gaugeAlgebraFunction, hO.couplingScale_representsMultiplication γ y (hUO hy), hγ y hy]
  simp [CouplingPath.gaugeAlgebraAngularTransport, map_smul, smul_smul, div_eq_mul_inv]
end

end DeformationBlockOperators
end MonopoleEquations
