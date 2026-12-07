import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumFieldEquation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.SplitFieldEquation
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s s₁ : ℕ}
  {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (Y : S.CompletedSpaceSplitting) (D : Y.ComponentData)

theorem productGaugeSystem_fieldEquation_eq (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) : Y.productGaugeSystem.fieldEquation S.time z =
    (Y.equationEquiv (S.realization.gaugeSystem.fieldEquation S.time (Y.configEquiv.symm z) + ThickeningData.completedPerturbation S.realization.scaledSystem 7 S.realization.extensionTerm S.time (Y.configEquiv.symm z)),
      S.realization.scaledSystem.configScale.smoothExtensionInto (7 + 1) S.realization.constraintMap S.time (Y.configEquiv.symm z)) := rfl

theorem extension_isAdmissible (hEO : ExtendedEquationZeroIffSolution) (hGV : ScaledSystemValid) (hS : S.IsAdmissible) : ThickeningData.IsAdmissibleAugmentation S.realization.scaledSystem S.realization.extensionTerm S.realization.constraintMap :=
  ((hEO X 𝒜 r s V S.jointRepresentation hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.bundle S.path S.extension hS.extension_isAdmissible).2 S.realization.scaledSystem S.realization.isGeometric S.realization.extensionTerm S.realization.constraintMap S.realization.isGeometricExtension).1

theorem equation_add_extensionTerm_toCompletedLevel (hEO : ExtendedEquationZeroIffSolution) (hGV : ScaledSystemValid) (hEP : CompletedPerturbationIsAdmissible) (hS : S.IsAdmissible) (u : S.bundle.configCocycle.smoothSections) :
    S.realization.gaugeSystem.fieldEquation S.time (S.configScale.toCompletedLevel (7 + 1) u) + ThickeningData.completedPerturbation S.realization.scaledSystem 7 S.realization.extensionTerm S.time (S.configScale.toCompletedLevel (7 + 1) u) =
      S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u) :=
  (hEP _ _ _ _ _ S.realization.scaledSystem (hGV X 𝒜 r s V S.jointRepresentation hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric) 7 le_rfl S.timeSet S.realization.gaugeGroup
    S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion _ S.realization.extensionTerm S.realization.constraintMap (extension_isAdmissible S hEO hGV hS)).2.2.2.1 S.time u

theorem liftedCoefficient_toCompletedLevel (hEO : ExtendedEquationZeroIffSolution) (hGV : ScaledSystemValid) (hLA : SmoothExtensionClosedUnderOperations) (hS : S.IsAdmissible) (u : S.bundle.configCocycle.smoothSections) :
    S.realization.scaledSystem.configScale.smoothExtensionInto (7 + 1) S.realization.constraintMap S.time (S.configScale.toCompletedLevel (7 + 1) u) = S.realization.constraintMap S.time u :=
  (((hLA _ S.realization.scaledSystem.configScale _ S.realization.scaledSystem.equationScale (RealCoordinateSpace S.extension.numConstraints) (RealCoordinateSpace S.extension.numConstraints)).1 S.realization.constraintMap (extension_isAdmissible S hEO hGV hS).constraint_extendsSmoothly).1 (7 + 1)
    (by norm_num)).1.2 S.time u

end
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isFibrewise_of_pointwiseFamily {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y w => N t a y w.snd) where
  contDiffOn a := by
    have h := hN.isSmoothFibreMapFamily.contDiffOn a
    have hs : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2) :=
      (WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp contDiff_snd.snd
    have hL : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V =>
        (z.1, z.2.1, WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk hs)
    exact h.comp hL.contDiffOn (fun z hz => ⟨mem_univ _, hz.2.1, mem_univ _⟩)
  apply_transition_eq t a b x hx v := by
    have : (B.configCocycle a b x v).snd = B.positiveActionCocycle a b x v.snd := rfl
    show N t a x (B.configCocycle a b x v).snd = B.equationCocycle a b x (N t b (𝒜.transition a b x) v.snd)
    rw [this]
    exact hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd

theorem perturbation_toCompletedLevel_eq_zero (hNE : SmoothCompositionDifferentiable) (hKV : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (hN0 : 𝒜.EqOnTargets (N t) 0) (u : B.configCocycle.smoothSections) :
    ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = 0 := by
  have hK := hKV X 𝒜 r s V P hP B
  have h := ((hNE X 𝒜 (ConfigurationFibre r s V) B.configCocycle hK.1 (EquationFibre r s V) B.equationCocycle hK.2.1 ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm
    _ (isFibrewise_of_pointwiseFamily hN) (7 + 1) (by norm_num)).1).2 t u 0 (fun a x hx => by
      show (0 : EquationFibre r s V) = N t a x (u.1 a x).snd
      rw [hN0 a hx]; rfl)
  unfold OrientedCompletedRealization.perturbationTerm
  rw [h, map_zero, map_zero, neg_zero]
end

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

structure PassiveBlockSplitting (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (σ : Fin s₁ → Fin s) (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁)
    (Q : QuaternionicRepresentation r s W) (ρ' : V →L[ℝ] W) (b₀ : Fin s) : Prop where
  restrict_extendByZero : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ
  circleFactorCoord_extendByZero : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0
  extendByZero_restrict_add_circleFactorCoord_smul : ∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.restrict σ ξ) + InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) = ξ
  complementProj_inclusion_eq_zero : ∀ v, ρ' (ι v) = 0
  subrepProj_quaternionMul : ∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v)
  complementProj_quaternionMul : ∀ a v, ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v)
  subrepProj_infinitesimalAction : ∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) (ρ v)
  complementProj_infinitesimalAction : ∀ ξ v, ρ' (P.infinitesimalAction ξ v) = Q.infinitesimalAction ξ (ρ' v)
  restrict_bracket : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict σ ξ) (InfinitesimalGaugeAlgebra.restrict σ η)
  circleFactorCoord_bracket_eq_zero : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.bracket ξ η) = 0
  polarizedMomentMap_eq_add : ∀ a v w, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w)
  restrict_couplingScale : ∀ c (ξ : InfinitesimalGaugeAlgebra r s), InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale c ξ) = InfinitesimalGaugeAlgebra.couplingScale (c ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ)

theorem passiveFibreCondition_of_passive (hPA : PassiveBlockFibreAlgebra) {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} {Q : QuaternionicRepresentation r s W} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}
    (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) : PassiveBlockSplitting P P₁ σ ι ρ Q ρ' b₀ := by
  have H := hPA r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ h
  exact ⟨fun ξ => (H.1 ξ).1, fun ξ => (H.1 ξ).2.1, H.2.2.1, H.2.2.2.1,
    fun a v => (H.2.2.2.2.2.1 a v).1, fun a v => (H.2.2.2.2.2.1 a v).2,
    fun ξ v => (H.2.2.2.2.2.2.1 ξ v).1, fun ξ v => (H.2.2.2.2.2.2.1 ξ v).2,
    fun ξ η => (H.2.2.2.2.2.2.2.2.1 ξ η).1, fun ξ η => (H.2.2.2.2.2.2.2.2.1 ξ η).2,
    fun a v w => (H.2.2.2.2.2.2.2.2.2.2.1 v w).2 a, H.2.2.2.2.2.2.2.2.2.2.2.1⟩
end

end MonopoleEquations.SplitFieldEquation
