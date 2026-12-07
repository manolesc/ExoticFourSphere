import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumConstantBundleMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.CompletedSpaceSplitting
open MonopoleEquations

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
  {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}

theorem splitting_identities_of_isSplitWithCircleFactor [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) :
    (∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ ∧ InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0) ∧
    (InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = 0 ∧ InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = 1) ∧
    (∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.restrict σ ξ) + InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) = ξ) ∧
    (∀ v, ρ' (ι v) = 0) ∧
    (∀ g v, ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v) ∧ ρ' (P.groupAction g v) = Q.groupAction g (ρ' v)) ∧
    (∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v) ∧ ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v)) ∧
    (∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ) ∧
      InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ h
  exact ⟨fun ξ => ⟨(h1 ξ).1, (h1 ξ).2.1⟩, h2, h3, h4, h5, h6, fun g hg ξ => ⟨(h8 g hg ξ).1, (h8 g hg ξ).2.1⟩⟩

def smulBasisVectorCLM (r s : ℕ) (b₀ : Fin s) : ℝ →L[ℝ] InfinitesimalGaugeAlgebra r s := (1 : ℝ →L[ℝ] ℝ).smulRight (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)
@[simp] theorem smulBasisVectorCLM_apply (c : ℝ) : smulBasisVectorCLM r s b₀ c = c • (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) := by simp [smulBasisVectorCLM]

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun p : SpinGaugeMonoid r s => p.2.2) h.1, congrArg (fun p : SpinGaugeMonoid r s => p.2.2) h.2⟩

theorem adjointAction_extendByZero [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (ξ : InfinitesimalGaugeAlgebra r s₁) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) ξ) := by
  obtain ⟨h1, -, h3, -, -, -, h8⟩ := splitting_identities_of_isSplitWithCircleFactor h
  have d := h3 (InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.extendByZero σ ξ))
  rw [(h8 g hg _).1, (h8 g hg _).2, (h1 ξ).1, (h1 ξ).2, zero_smul, add_zero] at d
  exact d.symm
theorem adjointAction_basisVector_circleFactor [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) = InfinitesimalGaugeAlgebra.basisVector (.inr b₀) := by
  obtain ⟨-, h2, h3, -, -, -, h8⟩ := splitting_identities_of_isSplitWithCircleFactor h
  have d := h3 (InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)))
  rw [(h8 g hg _).1, (h8 g hg _).2, h2.1, h2.2, map_zero, map_zero, one_smul, zero_add] at d
  exact d.symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} {BQ : LiftedPrincipalBundle Q 𝒜}

theorem isConstantBundleMap_adjointCocycle_restrict [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hres : IsRestriction σ B B₁) :
    B.adjointCocycle.IsConstantBundleMap B₁.adjointCocycle (InfinitesimalGaugeAlgebra.restrict σ) := by
  obtain ⟨-, -, -, -, -, -, h8⟩ := splitting_identities_of_isSplitWithCircleFactor h
  intro a b x hx
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hu := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, hres a b x, SpinGaugeMonoid.restrict]
  exact ((h8 _ hu ξ).1).symm
theorem isConstantBundleMap_adjointCocycle_circleFactorCoord [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) :
    B.adjointCocycle.IsConstantBundleMap (TransitionCocycle.trivial 𝒜 ℝ) (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) := by
  obtain ⟨-, -, -, -, -, -, h8⟩ := splitting_identities_of_isSplitWithCircleFactor h
  intro a b x hx
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hu := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, TransitionCocycle.trivial, ContinuousLinearMap.one_apply]
  exact ((h8 _ hu ξ).2).symm
theorem isConstantBundleMap_adjointCocycle_extendByZero [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hres : IsRestriction σ B B₁) :
    B₁.adjointCocycle.IsConstantBundleMap B.adjointCocycle (InfinitesimalGaugeAlgebra.extendByZero σ) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hu := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, hres a b x, SpinGaugeMonoid.restrict]
  exact adjointAction_extendByZero h hu ξ
theorem isConstantBundleMap_trivial_smulBasisVectorCLM [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) :
    (TransitionCocycle.trivial 𝒜 ℝ).IsConstantBundleMap B.adjointCocycle (smulBasisVectorCLM r s b₀) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun c => ?_
  have hu := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, TransitionCocycle.trivial, ContinuousLinearMap.one_apply, smulBasisVectorCLM_apply,
    map_smul, adjointAction_basisVector_circleFactor h hu]

theorem isConstantBundleMap_actionCocycle_projection [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hres : IsRestriction σ B B₁) :
    B.positiveActionCocycle.IsConstantBundleMap B₁.positiveActionCocycle ρ ∧ B.negativeActionCocycle.IsConstantBundleMap B₁.negativeActionCocycle ρ := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := splitting_identities_of_isSplitWithCircleFactor h
  refine ⟨fun a b x hx => ContinuousLinearMap.ext fun v => ?_, fun a b x hx => ContinuousLinearMap.ext fun v => ?_⟩ <;>
  · simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, hres a b x, SpinGaugeMonoid.restrict,
      ContinuousLinearMap.mul_apply]
    rw [(h6 _ _).1, (h5 _ _).1]
theorem isConstantBundleMap_actionCocycle_inclusion (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hres : IsRestriction σ B B₁) :
    B₁.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle ι ∧ B₁.negativeActionCocycle.IsConstantBundleMap B.negativeActionCocycle ι := by
  refine ⟨fun a b x hx => ContinuousLinearMap.ext fun v => ?_, fun a b x hx => ContinuousLinearMap.ext fun v => ?_⟩ <;>
  · simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, hres a b x, SpinGaugeMonoid.restrict,
      ContinuousLinearMap.mul_apply]
    rw [h.isSubrepresentation_base.groupAction_incl, h.isSubrepresentation_base.quaternionMul_incl]
theorem isConstantBundleMap_actionCocycle_complementProjection [Fact PassiveBlockFibreAlgebra] (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hk : BQ.liftedTransition = B.liftedTransition) :
    B.positiveActionCocycle.IsConstantBundleMap BQ.positiveActionCocycle ρ' ∧ B.negativeActionCocycle.IsConstantBundleMap BQ.negativeActionCocycle ρ' := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := splitting_identities_of_isSplitWithCircleFactor h
  refine ⟨fun a b x hx => ContinuousLinearMap.ext fun v => ?_, fun a b x hx => ContinuousLinearMap.ext fun v => ?_⟩ <;>
  · simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, hk,
      ContinuousLinearMap.mul_apply]
    rw [(h6 _ _).2, (h5 _ _).2]
theorem isConstantBundleMap_actionCocycle_complementInclusion (h : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (hk : BQ.liftedTransition = B.liftedTransition) :
    BQ.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle ι' ∧ BQ.negativeActionCocycle.IsConstantBundleMap B.negativeActionCocycle ι' := by
  refine ⟨fun a b x hx => ContinuousLinearMap.ext fun v => ?_, fun a b x hx => ContinuousLinearMap.ext fun v => ?_⟩ <;>
  · simp only [ContinuousLinearMap.comp_apply, LiftedPrincipalBundle.positiveActionCocycle, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, hk,
      ContinuousLinearMap.mul_apply]
    rw [h.isSubrepresentation_complement.groupAction_incl, h.isSubrepresentation_complement.quaternionMul_incl]
    rfl
end MonopoleEquations.CompletedSpaceSplitting
