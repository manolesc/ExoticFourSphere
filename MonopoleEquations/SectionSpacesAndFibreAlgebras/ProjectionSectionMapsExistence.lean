import MonopoleEquations.SectionSpacesAndFibreAlgebras.SectionMapEquivariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SectionMapExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜) [Fact LocalOperatorsExist] [Fact HasAssociatedBundleCocycles] [Fact BundleCocyclesOrthogonal]

theorem exists_fibreAlgebra_action_sections [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) :
    (∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections, ∀ g ψ a, ∀ x ∈ 𝒜.chartTarget a,
      (Q g ψ).1 a x = (g.1 a x).negativePart (ψ.1 a x)) ∧
    (∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, ∀ g ψ a, ∀ x ∈ 𝒜.chartTarget a,
      (Q g ψ).1 a x = (g.1 a x).positivePart (ψ.1 a x)) := by
  obtain ⟨-, -, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hA : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  obtain ⟨-, -, -, -, -, ⟨Lp, hLp⟩, ⟨Lm, hLm⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact ⟨exists_sectionBilinearMap_of_bilinear vA hA.negativeActionCocycle_isOrthogonalCocycle hA.negativeActionCocycle_isOrthogonalCocycle (f := fun w v => w.negativePart v) ⟨Lm, fun w v => by rw [hLm]⟩
      (fun a b x hx w v => (fibreAlgebraCocycle_apply_intertwines hP B hx w v).1),
    exists_sectionBilinearMap_of_bilinear vA hA.positiveActionCocycle_isOrthogonalCocycle hA.positiveActionCocycle_isOrthogonalCocycle (f := fun w v => w.positivePart v) ⟨Lp, fun w v => by rw [hLp]⟩
      (fun a b x hx w v => (fibreAlgebraCocycle_apply_intertwines hP B hx w v).2)⟩

theorem exists_adjointSymbol_sectionBilinearMap [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) :
    ∃ Q : B.configCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, ∀ u ψ a, ∀ x ∈ 𝒜.chartTarget a,
      (Q u ψ).1 a x = -∑ i, P.adjointSymbol i (P.infinitesimalAction ((u.1 a x).fst i) (ψ.1 a x)) := by
  obtain ⟨vX, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hA : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  refine exists_sectionBilinearMap_of_bilinear vX hA.negativeActionCocycle_isOrthogonalCocycle hA.positiveActionCocycle_isOrthogonalCocycle (f := fun u v => -∑ i, P.adjointSymbol i (P.infinitesimalAction (u.fst i) v))
    ⟨-∑ i, (ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i)) ∘L P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i ∘L
      orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V, fun u v => by simp⟩ (fun a b x hx u v => configCocycle_adjointSymbol_sum_equivariant hP B hx u v)

theorem exists_chiralOperatorAdjoint_sectionMap [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ T : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, ∀ ψ a, ∀ x ∈ 𝒜.chartTarget a,
      (T ψ).1 a x = P.chiralOperatorAdjoint (M.frame a) (A a) (ψ.1 a) x := by
  have hB : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  have hM : M.HasSmoothGaugeOperations 0 := ‹Fact HasSmoothOperations›.out M 0 hP
  exact exists_sectionMap_neg_firstOrderOperator M.frameGeometry hB.negativeActionCocycle_isOrthogonalCocycle hB.positiveActionCocycle_isOrthogonalCocycle (fun a => P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol
    (fun u a x => P.chiralOperatorAdjoint (M.frame a) (A a) (u a) x) (fun u => hM.isSmoothSection_chiralSpinorDeriv hA u.2.1) fun u a x hx => rfl

theorem exists_projection_sectionMaps [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    B.positiveFieldCocycle.IsOrthogonalCocycle ∧
    (∃ T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = (u.1 a x).fst) ∧
    (∃ T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a,
      (T u).1 a x = WithLp.toLp 2 ((u.1 a x).snd.snd, 0)) ∧
    (∃ T : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = WithLp.toLp 2 (0, u.1 a x)) := by
  have vW : B.positiveFieldCocycle.IsOrthogonalCocycle := ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).1
  obtain ⟨-, vY, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hB : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  refine ⟨vW, exists_sectionMap_of_linear vW hB.positiveActionCocycle_isOrthogonalCocycle ⟨orthogonalSumFst _ _, fun w => rfl⟩ (fun a b x hx v => rfl),
    exists_sectionMap_of_linear vW vY ⟨orthogonalSumProd (orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _) 0, fun w => rfl⟩ (fun a b x hx v => ?_),
    exists_sectionMap_of_linear hB.negativeActionCocycle_isOrthogonalCocycle vY ⟨orthogonalSumProd 0 (ContinuousLinearMap.id ℝ V), fun w => rfl⟩ (fun a b x hx v => ?_)⟩
  · apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    exact map_zero (B.negativeActionCocycle a b x)
  · apply WithLp.ofLp_injective
    refine Prod.ext ?_ rfl
    exact map_zero ((B.selfDualCocycle B.adjointCocycle) a b x)

end SectionMapExistence
end MonopoleEquations
