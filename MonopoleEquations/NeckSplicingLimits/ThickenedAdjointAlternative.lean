import MonopoleEquations.NeckSplicingLimits.AdjointFormsEmbedding
open scoped ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem finiteDimensional_kernels_and_exists_sub_eq [Fact ExistsResolventOnSections] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] (M : CompatibleMetric B)
    (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (hp : p.IsAdmissible B) (hc : M.IsSmoothConfigurationSection c) :
    FiniteDimensional ℝ (Submodule.span ℝ (p.thickenedAdjointKernel M c)) ∧
    FiniteDimensional ℝ (Submodule.span ℝ (p.gaugeDifferentialKernel M c)) ∧
    ∀ ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords, ϖ.1 ∈ B.negativeFieldCocycle.smoothSections → ∃ ϖ₀ ∈ p.thickenedAdjointKernel M c, ∃ u ∈ B.positiveFieldCocycle.smoothSections,
      𝒜.EqOnTargets (ϖ - ϖ₀).1 (M.localDeformationOperator c.potential u) ∧
      ∀ i, (ϖ - ϖ₀).2.1 i = -p.spinorWordProjection M c u i ∧ (ϖ - ϖ₀).2.2 i = -p.formWordProjection M c u i := by
  obtain ⟨hvp, hvm, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  obtain ⟨σ, hcσ, hlσ⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.positiveFieldCocycle hvp).1 M.frameGeometry
  obtain ⟨σ', hcσ', hlσ'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.negativeFieldCocycle hvm).1 M.frameGeometry
  obtain ⟨Dp, Dm, T, hO, -, -, hall⟩ :=
    (Fact.out : ExistsResolventOnSections) r s V X P 𝒜 B M hP 1 c.potential one_pos hc.1.isConnection
  obtain ⟨hg, hg', hell, -⟩ := hall σ σ' hcσ hcσ' hlσ hlσ'
  obtain ⟨-, -, cp, -⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ _ σ' Dp Dm hg hg' hell
  obtain ⟨-, hkm, cm, -⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ' _ σ Dm Dp hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩
  have adj : ∀ u v, σ'.innerForm 0 (Dp u) v = σ.innerForm 0 u (Dm v) := hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint
  have hval : ∀ i, M.wordValue p.shift c (p.word i) ∈ B.positiveFieldCocycle.smoothSections := fun i =>
    (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B M hP p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).1
  let w₁ : Fin p.numWords → B.positiveFieldCocycle.smoothSections := fun i => ⟨_, orthogonalSumMk_fst_mem_smoothSections M hP (hval i)⟩
  let w₂ : Fin p.numWords → B.positiveFieldCocycle.smoothSections := fun i => ⟨_, orthogonalSumMk_snd_mem_smoothSections M hP (hval i)⟩
  have hpr1 : ∀ (u : B.positiveFieldCocycle.smoothSections) i, p.spinorWordProjection M c u.1 i = σ.innerForm 0 u (w₁ i) := by
    intro u i
    rw [hlσ]
    unfold ThickeningChoice.spinorWordProjection CompatibleMetric.l2Inner
    congr 1; funext a x
    exact (inner_orthogonalSumMk_fst _ _).symm
  have hpr2 : ∀ (u : B.positiveFieldCocycle.smoothSections) i, p.formWordProjection M c u.1 i = σ.innerForm 0 u (w₂ i) := by
    intro u i
    rw [hlσ]
    unfold ThickeningChoice.formWordProjection CompatibleMetric.l2Inner
    congr 1; funext a x
    exact (inner_orthogonalSumMk_snd _ _).symm
  have htw : ∀ (y : B.negativeFieldCocycle.smoothSections × StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) a, ∀ x ∈ 𝒜.chartTarget a,
      (stabilizedAdjointOperator Dm w₁ w₂ y).1 a x = p.thickenedAdjointOperator M c (y.1.1, y.2) a x := by
    intro y a x hx
    have h1 : (stabilizedAdjointOperator Dm w₁ w₂ y).1 a x = (Dm y.1).1 a x -
        (∑ i, y.2.1 i • orthogonalSumMk (M.wordValue p.shift c (p.word i) a x).fst (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) +
          ∑ i, y.2.2 i • orthogonalSumMk (0 : V) (M.wordValue p.shift c (p.word i) a x).snd) := by
      simp only [stabilizedAdjointOperator, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply]
      rw [sub_sub]
    rw [h1, sum_smul_orthogonalSumMk_add, hO.adjoint_eqOn y.1 a hx]
    rfl
  have hKW : ∀ y : B.negativeFieldCocycle.smoothSections × StandardInnerSpace p.numWords × StandardInnerSpace p.numWords, (y.1.1, y.2) ∈ p.thickenedAdjointKernel M c ↔ stabilizedAdjointOperator Dm w₁ w₂ y = 0 := by
    intro y
    constructor
    · rintro ⟨-, h⟩
      apply Subtype.ext
      funext a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · rw [htw y a x hx]; exact h a x hx
      · exact (stabilizedAdjointOperator Dm w₁ w₂ y).2.2 a x hx
    · intro h
      refine ⟨y.1.2, fun a x hx => ?_⟩
      rw [← htw y a x hx, h]; rfl
  have := hkm
  obtain ⟨⟨F, hFd, hF⟩, hsplit⟩ := exists_finiteDimensional_ker_and_eq_add_range σ σ' Dp Dm adj cp cm w₁ w₂
  let j : (B.negativeFieldCocycle.smoothSections × StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] ThickenedDeformationTargetSpace 𝒜 r s V p.numWords :=
    LinearMap.prodMap B.negativeFieldCocycle.smoothSections.subtype LinearMap.id
  have hKWF : Submodule.span ℝ (p.thickenedAdjointKernel M c) ≤ F.map j := by
    rw [Submodule.span_le]
    intro ϖ hϖ
    refine ⟨(⟨ϖ.1, hϖ.1⟩, ϖ.2), hF _ ((hKW (⟨ϖ.1, hϖ.1⟩, ϖ.2)).1 hϖ), rfl⟩
  have hKWd : FiniteDimensional ℝ (Submodule.span ℝ (p.thickenedAdjointKernel M c)) :=
    Submodule.finiteDimensional_of_le hKWF
  refine ⟨hKWd, ?_, fun ϖ hϖ => ?_⟩
  · have hle : (Submodule.span ℝ (p.gaugeDifferentialKernel M c)).map (adjointFormsEmbeddingLinearMap 𝒜 r s V p.numWords) ≤ Submodule.span ℝ (p.thickenedAdjointKernel M c) := by
      rw [Submodule.map_span_le]
      intro α hα
      exact Submodule.subset_span (adjointFormsEmbeddingLinearMap_mem_thickenedAdjointKernel M hP p c α hα)
    have : FiniteDimensional ℝ ((Submodule.span ℝ (p.gaugeDifferentialKernel M c)).map (adjointFormsEmbeddingLinearMap 𝒜 r s V p.numWords)) :=
      Submodule.finiteDimensional_of_le hle
    have e := Submodule.equivMapOfInjective (adjointFormsEmbeddingLinearMap 𝒜 r s V p.numWords)
      (adjointFormsEmbeddingLinearMap_injective (𝒜 := 𝒜) (r := r) (s := s) (V := V) p.numWords) (Submodule.span ℝ (p.gaugeDifferentialKernel M c))
    exact LinearEquiv.finiteDimensional e.symm
  · obtain ⟨u, y, hy, hxy⟩ := hsplit (⟨ϖ.1, hϖ⟩, ϖ.2)
    refine ⟨j y, (hKW y).2 hy, u.1, u.2, ?_⟩
    have hd : ϖ - j y = j (stabilizedOperator σ Dp w₁ w₂ u) := by
      have : ϖ = j (⟨ϖ.1, hϖ⟩, ϖ.2) := rfl
      rw [this, hxy, map_add, add_sub_cancel_right]
    rw [hd]
    refine ⟨fun a x hx => hO.deformation_eqOn u a hx, fun i => ⟨?_, ?_⟩⟩
    · simp [j, stabilizedOperator, hpr1]
    · simp [j, stabilizedOperator, hpr2]

end StabilizedOperatorSplitting

theorem thickenedAdjointAlternative_holds [Fact ExistsResolventOnSections] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] : ThickenedAdjointAlternative := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP p c hp hc
  exact StabilizedOperatorSplitting.finiteDimensional_kernels_and_exists_sub_eq M hP p c hp hc

instance instFactSolvableIffOrthogonalCokernel [Fact ExistsResolventOnSections] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections]
    [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] : Fact ThickenedAdjointAlternative :=
  ⟨thickenedAdjointAlternative_holds⟩

end MonopoleEquations
