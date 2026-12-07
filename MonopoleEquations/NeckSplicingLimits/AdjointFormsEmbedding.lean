import MonopoleEquations.NeckSplicingLimits.OrthogonalSumSections
open scoped ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem orthogonalSumMk_fst_mem_smoothSections [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {w : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hw : w ∈ B.positiveFieldCocycle.smoothSections) :
    (fun a x => orthogonalSumMk (w a x).fst (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) ∈ B.positiveFieldCocycle.smoothSections := by
  obtain ⟨-, -, -, -, hWp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have h := (hWp w).1 hw.1
  refine ⟨(hWp _).2 ⟨h.1, isSmoothSection_zero _, isSmoothSection_zero _⟩, fun a x hx => ?_⟩
  show orthogonalSumMk (w a x).fst 0 = 0
  rw [hw.2 a x hx]; rfl

theorem orthogonalSumMk_snd_mem_smoothSections [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {w : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hw : w ∈ B.positiveFieldCocycle.smoothSections) :
    (fun a x => orthogonalSumMk (0 : V) (w a x).snd) ∈ B.positiveFieldCocycle.smoothSections := by
  obtain ⟨-, -, -, -, hWp, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have h := (hWp w).1 hw.1
  refine ⟨(hWp _).2 ⟨isSmoothSection_zero _, h.2.1, h.2.2⟩, fun a x hx => ?_⟩
  show orthogonalSumMk 0 (w a x).snd = 0
  rw [hw.2 a x hx]; rfl

def adjointFormsEmbeddingLinearMap (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : ℕ) :
    AdjointFormsWithParameters 𝒜 r s N →ₗ[ℝ] ThickenedDeformationTargetSpace 𝒜 r s V N where
  toFun α := (fun a x => orthogonalSumMk (0 : V) (α.1 a x), 0, α.2)
  map_add' α β := by
    ext a x : 3
    · apply WithLp.ofLp_injective; ext <;> simp [orthogonalSumMk]
    · simp
    · simp
  map_smul' c α := by
    ext a x : 3
    · apply WithLp.ofLp_injective; ext <;> simp [orthogonalSumMk]
    · simp
    · simp

theorem adjointFormsEmbeddingLinearMap_injective (N : ℕ) : Function.Injective (adjointFormsEmbeddingLinearMap 𝒜 r s V N) := by
  intro α β h
  simp only [adjointFormsEmbeddingLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  ext a x : 3
  · have := congrFun (congrFun h.1 a) x
    exact congrArg WithLp.snd this
  · rw [h.2.2]

theorem chiralOperatorAdjoint_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperatorAdjoint e A (fun _ => (0 : V)) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem adjointFormsEmbeddingLinearMap_mem_thickenedAdjointKernel [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V)
    (α : AdjointFormsWithParameters 𝒜 r s p.numWords) (hα : α ∈ p.gaugeDifferentialKernel M c) : adjointFormsEmbeddingLinearMap 𝒜 r s V p.numWords α ∈ p.thickenedAdjointKernel M c := by
  obtain ⟨-, -, -, -, -, hmemW, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  refine ⟨⟨(hmemW _).2 ⟨isSmoothSection_zero _, hα.1.1⟩, fun a x hx => ?_⟩, fun a x hx => ?_⟩
  · show orthogonalSumMk 0 (α.1 a x) = 0
    rw [hα.1.2 a x hx]; rfl
  · show P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (fun y => orthogonalSumMk (0 : V) (α.1 a y)) x -
      orthogonalSumMk (p.wordCombination M c 0 a x).fst (p.wordCombination M c α.2 a x).snd = 0
    have h1 : P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (fun y => orthogonalSumMk (0 : V) (α.1 a y)) x =
        orthogonalSumMk (P.chiralOperatorAdjoint (M.frame a) (c.potential a) (fun _ => (0 : V)) x) (codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x) := rfl
    have h2 : p.wordCombination M c 0 a x = 0 := by simp [ThickeningChoice.wordCombination]
    rw [h1, chiralOperatorAdjoint_zero, hα.2 a x hx, h2]
    exact sub_self _

end StabilizedOperatorSplitting
end MonopoleEquations
