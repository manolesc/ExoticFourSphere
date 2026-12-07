import MonopoleEquations.SectionSpacesAndFibreAlgebras.ThickeningSurjectivity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.ThickenedKernelDimension
open Module

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem thickenedKernel_eq_map_pullbackSubmodule (hCoc : HasSmoothSectionCalculus) (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hU : ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections) (T : B.cotangentAdjointCocycle.smoothSections →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections)
    (hT : ∀ α a, ∀ x ∈ 𝒜.chartTarget a, (T α).1 a x = codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x) :
    p.gaugeDifferentialKernel M c = ((pullbackSubmodule T (gaugeAlgebraComponentSection hCoc p M c hU)).map
      (LinearMap.prodMap (B.cotangentAdjointCocycle.smoothSections).subtype (LinearMap.id : StandardInnerSpace p.numWords →ₗ[ℝ] StandardInnerSpace p.numWords)) : Set _) := by
  ext ⟨f, γ⟩
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨hf, heq⟩
    refine ⟨(⟨f, hf⟩, γ), mem_pullbackSubmodule.2 (smoothSections_ext fun a x hx => ?_), rfl⟩
    rw [hT _ a x hx]
    exact heq a x hx
  · rintro ⟨z, hz, hzf⟩
    have hz' := mem_pullbackSubmodule.1 hz
    have h1 : (z.1 : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))) = f := congrArg Prod.fst hzf
    have h2 : z.2 = γ := congrArg Prod.snd hzf
    subst h1 h2
    refine ⟨z.1.2, fun a x hx => ?_⟩
    have := congrArg (fun w : (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections => w.1 a x) hz'
    rw [← hT _ a x hx]
    exact this

theorem tangentDim_eq_finrank_ker (hCoc : HasSmoothSectionCalculus) (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hU : ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections) (T : B.cotangentAdjointCocycle.smoothSections →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections)
    (hT : ∀ α a, ∀ x ∈ 𝒜.chartTarget a, (T α).1 a x = codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x) :
    p.finrankSpan M c = finrank ℝ (pullbackSubmodule T (gaugeAlgebraComponentSection hCoc p M c hU)) := by
  unfold ThickeningChoice.finrankSpan
  rw [thickenedKernel_eq_map_pullbackSubmodule hCoc p M c hU T hT, Submodule.span_eq]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (Function.Injective.prodMap Subtype.val_injective Function.injective_id) _)).symm

theorem le_finrank_ker_mkQ_range_comp (hCoc : HasSmoothSectionCalculus) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
    (hU : ∀ γ, p.wordCombination M c γ ∈ B.positiveFieldCocycle.smoothSections) (T : B.cotangentAdjointCocycle.smoothSections →ₗ[ℝ] (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).smoothSections) :
    p.extension.numConstraints ≤ finrank ℝ (LinearMap.ker ((LinearMap.range T).mkQ ∘ₗ gaugeAlgebraComponentSection hCoc p M c hU)) := by
  have hz : ∀ j, gaugeAlgebraComponentSection hCoc p M c hU (EuclideanSpace.single (p.constraintIndex j) 1) = 0 := fun j =>
    smoothSections_ext fun a x hx => by
      show (p.wordCombination M c (EuclideanSpace.single (p.constraintIndex j) 1) a x).snd = 0
      rw [wordCombination_single, hp.2.2.2 j]; rfl
  let f : Fin p.extension.numConstraints → LinearMap.ker ((LinearMap.range T).mkQ ∘ₗ gaugeAlgebraComponentSection hCoc p M c hU) := fun j =>
    ⟨EuclideanSpace.single (p.constraintIndex j) 1, by simp [hz]⟩
  have hli : LinearIndependent ℝ (fun i : Fin p.numWords => EuclideanSpace.single i (1 : ℝ)) := by
    have := (EuclideanSpace.basisFun (Fin p.numWords) ℝ).orthonormal.linearIndependent
    have e : (fun i : Fin p.numWords => EuclideanSpace.single i (1 : ℝ)) =
        ⇑(EuclideanSpace.basisFun (Fin p.numWords) ℝ) := by
      funext i; rw [EuclideanSpace.basisFun_apply]
    rw [e]; exact this
  have hf : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (LinearMap.ker _).subtype (hli.comp p.constraintIndex hp.2.2.1)
  simpa using hf.fintype_card_le_finrank

end MonopoleEquations.ThickenedKernelDimension
