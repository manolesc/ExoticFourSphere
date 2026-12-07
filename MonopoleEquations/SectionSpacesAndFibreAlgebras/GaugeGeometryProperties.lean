import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem geometricSystem_valid [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact BilinearMapsBounded] [Fact OperatorsSmoothAlongPath]
    [Fact GaugeGroupAxioms] [Fact ManifoldGaugeEquivariance] [Fact CovDerivGaugeEstimate] [Fact GaugeExponentialChart] [Fact DeformationFiniteIndexRegular] [Fact SliceActionHypoelliptic] : ScaledSystemValid := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG
  obtain ⟨kX, kY, kL, kA, kT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have good : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ → ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → σ.IsAdmissible := fun W _ _ _ κ hκ σ hσ =>
    ⟨((Fact.out : CoordinateScaleCompactInjective) X 𝒜 W κ hκ σ hσ).1, ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 W κ hκ σ hσ).2,
      (Fact.out : CoordinateScaleComplete) X 𝒜 W κ hκ σ hσ⟩
  obtain ⟨bmul, bρX, bρY, bρL, bb, br, bl, bQ, pQ, bE, bstar, bj, bjl⟩ :=
    (Fact.out : BilinearMapsBounded) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨pnab, pP, pD, pf, -⟩ := (Fact.out : OperatorsSmoothAlongPath) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨jl_j, assoc, one_mul, ρ_one, ρ_mul, nab_one, one_mem, mul_mem, star_mem, l2⟩ :=
    (Fact.out : GaugeGroupAxioms) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨act_mul, eqF, eqδ, eqd⟩ := (Fact.out : ManifoldGaugeEquivariance) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨nab_eq, nab_est, nab_reg⟩ := (Fact.out : CovDerivGaugeEstimate) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  have hexp := (Fact.out : GaugeExponentialChart) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨fred, reg⟩ := (Fact.out : DeformationFiniteIndexRegular) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  have lap := (Fact.out : SliceActionHypoelliptic) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  exact
    { config_isAdmissible := good _ _ kX _ hG.configScale_isEquivalentToCoordinateNorm
      equation_isAdmissible := good _ _ kY _ hG.equationScale_isEquivalentToCoordinateNorm
      infinitesimalGauge_isAdmissible := good _ _ kL _ hG.infinitesimalScale_isEquivalent
      algebra_isAdmissible := good _ _ kA _ hG.algebraScale_isEquivalent
      oneForm_isAdmissible := good _ _ kT _ hG.formScale_isEquivalent
      mul_isTameBilinear := bmul
      configRep_isTameBilinear := bρX
      equationRep_isTameBilinear := bρY
      infinitesimalGaugeRep_isTameBilinear := bρL
      derivCoupling_isTameBilinear := bb
      gaugeMulConfig_isTameBilinear := br
      configMulGauge_isTameBilinear := bl
      quadraticTerm_isTameBilinear := bQ
      contDiff_quadraticTerm := pQ
      sliceCorrection_isTameBilinear := bE
      star_isBoundedLinear := bstar
      isBoundedLinear_generatorInclusion := bj
      isBoundedLinear_generatorProjection := bjl
      smoothFirstOrder_covariantDeriv := pnab
      smoothFirstOrder_linearEquationTerm := pP
      smoothFirstOrder_linearGaugeFixingTerm := pD
      contDiff_constantEquationTerm := pf
      generatorProjection_generatorInclusion := jl_j
      mul_assoc := assoc
      one_mul_and_mul_one := one_mul
      representation_one := ρ_one
      representation_mul := ρ_mul
      covariantDeriv_one := nab_one
      one_mem := one_mem
      mul_mem := mul_mem
      star_mem_and_mul_star_eq_one := star_mem
      action_mul := act_mul
      equation_equivariant := eqF
      gaugeFixing_equivariant := eqδ
      infinitesimalAction_equivariant := eqd
      covariantDeriv_eq_sub := nab_eq
      levelNorm_succ_le_covariantDeriv := nab_est
      regularity_of_covariantDeriv := nab_reg
      exists_levelNorm_zero_le := l2
      mem_of_mem_closure := fun m hm => (hexp m hm).1
      exp_generatorInclusion_mem_image := fun m hm => (hexp m hm).2.1
      mem_generators_of_exp_mem := fun m hm => (hexp m hm).2.2
      isFiniteIndex_linearization := fred
      regularity_of_linearization := reg
      hasEllipticRegularity_gaugeFixing_comp_orbit := lap }

instance instFactGaugeGeometryProperties
    [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact BilinearMapsBounded] [Fact OperatorsSmoothAlongPath]
    [Fact GaugeGroupAxioms] [Fact ManifoldGaugeEquivariance] [Fact CovDerivGaugeEstimate] [Fact GaugeExponentialChart] [Fact DeformationFiniteIndexRegular] [Fact SliceActionHypoelliptic] :
    Fact ScaledSystemValid := ⟨geometricSystem_valid⟩
end MonopoleEquations
