import MonopoleEquations.SectionSpacesAndFibreAlgebras.DirectionalDerivAtLevelZero
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelOperatorDerivative

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem exists_fst_linearMap_continuousExtension [Fact LocalOperatorsExist] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] [Fact CoordinateScaleDifferentialBounds] [Fact ContinuousExtensionProperties] (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) (σP : InnerProductScale B.positiveActionCocycle.smoothSections) (hσP : IsEquivalentToCoordinateNorm σP) :
    ∃ L : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections, (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (L u).1 a x = (u.1 a x).fst) ∧
      ∀ y, σ.continuousExtension σP 0 0 L (σ.toCompletedLevel 0 y) = σP.toCompletedLevel 0 (L y) := by
  obtain ⟨hWp, -, -, -, hWpS, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hκP : B.positiveActionCocycle.IsOrthogonalCocycle := ((@Fact.out HasAssociatedBundleCocycles _ : HasAssociatedBundleCocycles) (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).positiveActionCocycle_isOrthogonalCocycle
  obtain ⟨-, -, hmk, -⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp V B.positiveActionCocycle hκP
  obtain ⟨L, hL⟩ := hmk (fun u a x => (u a x).fst) (fun u => ((hWpS u.1).1 u.2.1).1)
    (fun u v a x _ => by simp) (fun c u a x _ => by simp)
  refine ⟨L, fun u a x hx => hL u a hx, ?_⟩
  have hb : σ.IsBoundedLinear σP 0 0 L := ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp V B.positiveActionCocycle hκP σ σP hσ hσP L 0).2.1
    ⟨fun _ _ => orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))),
      fun a => contDiffOn_const, fun u a x hx => hL u a hx⟩
  exact ((Fact.out : ContinuousExtensionProperties) _ σ _ σP 0 0).2.2.2.2.2.2.2.1 L hb

theorem exists_toEquation_linearMap_continuousExtension [Fact LocalOperatorsExist] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] [Fact CoordinateScaleDifferentialBounds] [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal]
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) (σY : InnerProductScale B.equationCocycle.smoothSections) (hσY : IsEquivalentToCoordinateNorm σY) :
    ∃ L : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections,
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (L u).1 a x = WithLp.toLp 2 ((u.1 a x).snd.snd, 0)) ∧
      ∀ y, σ.continuousExtension σY 0 0 L (σ.toCompletedLevel 0 y) = σY.toCompletedLevel 0 (L y) := by
  obtain ⟨hWp, -, -, -, hWpS, -, -, hYS, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hκY : B.equationCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.1
  obtain ⟨-, -, hmk, -⟩ := (Fact.out : LocalOperatorsExist) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp (EquationFibre r s V) B.equationCocycle hκY
  obtain ⟨L, hL⟩ := hmk (fun u a x => WithLp.toLp 2 ((u a x).snd.snd, 0))
    (fun u => (hYS _).2 ⟨((hWpS u.1).1 u.2.1).2.2, B.negativeActionCocycle.smoothSections.zero_mem.1⟩)
    (fun u v a x _ => by simp [← WithLp.toLp_add]) (fun c u a x _ => by simp [← WithLp.toLp_smul])
  refine ⟨L, fun u a x hx => hL u a hx, ?_⟩
  have hb : σ.IsBoundedLinear σY 0 0 L := ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWp (EquationFibre r s V) B.equationCocycle hκY σ σY hσ hσY
    L 0).2.1 ⟨fun _ _ => orthogonalSumProd (orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _) 0, fun a => contDiffOn_const,
      fun u a x hx => by rw [hL u a hx]; rfl⟩
  exact ((Fact.out : ContinuousExtensionProperties) _ σ _ σY 0 0).2.2.2.2.2.2.2.1 L hb

end KernelOperatorDerivative
end MonopoleEquations
