import MonopoleEquations.ProductDecompositionDegree.CompletedLevelExtensions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.CompletedSpaceSplitting
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W₁ W₂ W₃ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
  [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃] [FiniteDimensional ℝ W₃]

theorem exists_completedLevelEquiv_prod_three_of_fibreSplitting [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂} {κ₃ : TransitionCocycle 𝒜 W₃}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) (hκ₂ : κ₂.IsOrthogonalCocycle) (hκ₃ : κ₃.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ₁ : InnerProductScale κ₁.smoothSections} {σ₂ : InnerProductScale κ₂.smoothSections} {σ₃ : InnerProductScale κ₃.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ₁ : IsEquivalentToCoordinateNorm σ₁) (hσ₂ : IsEquivalentToCoordinateNorm σ₂) (hσ₃ : IsEquivalentToCoordinateNorm σ₃)
    (p₁ : W →L[ℝ] W₁) (p₂ : W →L[ℝ] W₂) (p₃ : W →L[ℝ] W₃)
    (i₁ : W₁ →L[ℝ] W) (i₂ : W₂ →L[ℝ] W) (i₃ : W₃ →L[ℝ] W)
    (hp₁ : κ.IsConstantBundleMap κ₁ p₁) (hp₂ : κ.IsConstantBundleMap κ₂ p₂) (hp₃ : κ.IsConstantBundleMap κ₃ p₃)
    (hi₁ : κ₁.IsConstantBundleMap κ i₁) (hi₂ : κ₂.IsConstantBundleMap κ i₂) (hi₃ : κ₃.IsConstantBundleMap κ i₃)
    (hsum : ∀ w, i₁ (p₁ w) + i₂ (p₂ w) + i₃ (p₃ w) = w)
    (h11 : ∀ w, p₁ (i₁ w) = w) (h12 : ∀ w, p₁ (i₂ w) = 0) (h13 : ∀ w, p₁ (i₃ w) = 0)
    (h21 : ∀ w, p₂ (i₁ w) = 0) (h22 : ∀ w, p₂ (i₂ w) = w) (h23 : ∀ w, p₂ (i₃ w) = 0)
    (h31 : ∀ w, p₃ (i₁ w) = 0) (h32 : ∀ w, p₃ (i₂ w) = 0) (h33 : ∀ w, p₃ (i₃ w) = w) :
    ∃ (P₁ : κ.smoothSections →ₗ[ℝ] κ₁.smoothSections) (P₂ : κ.smoothSections →ₗ[ℝ] κ₂.smoothSections) (P₃ : κ.smoothSections →ₗ[ℝ] κ₃.smoothSections)
      (I₁ : κ₁.smoothSections →ₗ[ℝ] κ.smoothSections) (I₂ : κ₂.smoothSections →ₗ[ℝ] κ.smoothSections) (I₃ : κ₃.smoothSections →ₗ[ℝ] κ.smoothSections),
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P₁ u).1 a x = p₁ (u.1 a x)) ∧ (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P₂ u).1 a x = p₂ (u.1 a x)) ∧
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P₃ u).1 a x = p₃ (u.1 a x)) ∧
      ∀ j, ∃ e : σ.CompletedLevel j ≃L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j × σ₃.CompletedLevel j),
        (∀ u, e (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u), σ₃.toCompletedLevel j (P₃ u))) ∧
        ∀ y z w, e (σ.toCompletedLevel j (I₁ y + I₂ z + I₃ w)) = (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z, σ₃.toCompletedLevel j w) := by
  obtain ⟨P₁, hP₁⟩ := exists_sectionMap_of_isConstantBundleMap hκ hκ₁ p₁ hp₁
  obtain ⟨P₂, hP₂⟩ := exists_sectionMap_of_isConstantBundleMap hκ hκ₂ p₂ hp₂
  obtain ⟨P₃, hP₃⟩ := exists_sectionMap_of_isConstantBundleMap hκ hκ₃ p₃ hp₃
  obtain ⟨I₁, hI₁⟩ := exists_sectionMap_of_isConstantBundleMap hκ₁ hκ i₁ hi₁
  obtain ⟨I₂, hI₂⟩ := exists_sectionMap_of_isConstantBundleMap hκ₂ hκ i₂ hi₂
  obtain ⟨I₃, hI₃⟩ := exists_sectionMap_of_isConstantBundleMap hκ₃ hκ i₃ hi₃
  have hIv : ∀ y z w a, ∀ x ∈ 𝒜.chartTarget a, (I₁ y + I₂ z + I₃ w).1 a x = i₁ (y.1 a x) + i₂ (z.1 a x) + i₃ (w.1 a x) :=
    fun y z w a x hx => by
      simp only [Submodule.coe_add, Pi.add_apply, hI₁ y a x hx, hI₂ z a x hx, hI₃ w a x hx]
  have hsum' : ∀ u, I₁ (P₁ u) + I₂ (P₂ u) + I₃ (P₃ u) = u := fun u => smoothSections_ext hκ fun a x hx => by
    rw [hIv _ _ _ a x hx, hP₁ u a x hx, hP₂ u a x hx, hP₃ u a x hx, hsum]
  have hPI : ∀ y z w, P₁ (I₁ y + I₂ z + I₃ w) = y ∧ P₂ (I₁ y + I₂ z + I₃ w) = z ∧
      P₃ (I₁ y + I₂ z + I₃ w) = w := fun y z w =>
    ⟨smoothSections_ext hκ₁ fun a x hx => by rw [hP₁ _ a x hx, hIv _ _ _ a x hx, map_add, map_add, h11, h12, h13, add_zero, add_zero],
     smoothSections_ext hκ₂ fun a x hx => by rw [hP₂ _ a x hx, hIv _ _ _ a x hx, map_add, map_add, h21, h22, h23, zero_add, add_zero],
     smoothSections_ext hκ₃ fun a x hx => by rw [hP₃ _ a x hx, hIv _ _ _ a x hx, map_add, map_add, h31, h32, h33, zero_add, zero_add]⟩
  refine ⟨P₁, P₂, P₃, I₁, I₂, I₃, hP₁, hP₂, hP₃, fun j => ?_⟩
  obtain ⟨T₁, hT₁⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ) (σ' := σ₁) hκ hκ₁ hσ hσ₁ p₁ hp₁ P₁ hP₁ j
  obtain ⟨T₂, hT₂⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ) (σ' := σ₂) hκ hκ₂ hσ hσ₂ p₂ hp₂ P₂ hP₂ j
  obtain ⟨T₃, hT₃⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ) (σ' := σ₃) hκ hκ₃ hσ hσ₃ p₃ hp₃ P₃ hP₃ j
  obtain ⟨R₁, hR₁⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ₁) (σ' := σ) hκ₁ hκ hσ₁ hσ i₁ hi₁ I₁ hI₁ j
  obtain ⟨R₂, hR₂⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ₂) (σ' := σ) hκ₂ hκ hσ₂ hσ i₂ hi₂ I₂ hI₂ j
  obtain ⟨R₃, hR₃⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ₃) (σ' := σ) hκ₃ hκ hσ₃ hσ i₃ hi₃ I₃ hI₃ j
  exact exists_completedLevelEquiv_prod_three_of_extensions σ σ₁ σ₂ σ₃ j P₁ P₂ P₃ I₁ I₂ I₃ hsum' hPI T₁ T₂ T₃ hT₁ hT₂ hT₃ R₁ R₂ R₃ hR₁ hR₂ hR₃

theorem exists_completedLevelEquiv_prod_two_of_fibreSplitting [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂}
    (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) (hκ₂ : κ₂.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ₁ : InnerProductScale κ₁.smoothSections} {σ₂ : InnerProductScale κ₂.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ₁ : IsEquivalentToCoordinateNorm σ₁) (hσ₂ : IsEquivalentToCoordinateNorm σ₂)
    (p₁ : W →L[ℝ] W₁) (p₂ : W →L[ℝ] W₂) (i₁ : W₁ →L[ℝ] W) (i₂ : W₂ →L[ℝ] W)
    (hp₁ : κ.IsConstantBundleMap κ₁ p₁) (hp₂ : κ.IsConstantBundleMap κ₂ p₂) (hi₁ : κ₁.IsConstantBundleMap κ i₁) (hi₂ : κ₂.IsConstantBundleMap κ i₂)
    (hsum : ∀ w, i₁ (p₁ w) + i₂ (p₂ w) = w)
    (h11 : ∀ w, p₁ (i₁ w) = w) (h12 : ∀ w, p₁ (i₂ w) = 0)
    (h21 : ∀ w, p₂ (i₁ w) = 0) (h22 : ∀ w, p₂ (i₂ w) = w) :
    ∃ (P₁ : κ.smoothSections →ₗ[ℝ] κ₁.smoothSections) (P₂ : κ.smoothSections →ₗ[ℝ] κ₂.smoothSections) (I₁ : κ₁.smoothSections →ₗ[ℝ] κ.smoothSections) (I₂ : κ₂.smoothSections →ₗ[ℝ] κ.smoothSections),
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P₁ u).1 a x = p₁ (u.1 a x)) ∧ (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P₂ u).1 a x = p₂ (u.1 a x)) ∧
      ∀ j, ∃ e : σ.CompletedLevel j ≃L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j),
        (∀ u, e (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u))) ∧
        ∀ y z, e (σ.toCompletedLevel j (I₁ y + I₂ z)) = (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z) := by
  obtain ⟨P₁, hP₁⟩ := exists_sectionMap_of_isConstantBundleMap hκ hκ₁ p₁ hp₁
  obtain ⟨P₂, hP₂⟩ := exists_sectionMap_of_isConstantBundleMap hκ hκ₂ p₂ hp₂
  obtain ⟨I₁, hI₁⟩ := exists_sectionMap_of_isConstantBundleMap hκ₁ hκ i₁ hi₁
  obtain ⟨I₂, hI₂⟩ := exists_sectionMap_of_isConstantBundleMap hκ₂ hκ i₂ hi₂
  have hIv : ∀ y z a, ∀ x ∈ 𝒜.chartTarget a, (I₁ y + I₂ z).1 a x = i₁ (y.1 a x) + i₂ (z.1 a x) :=
    fun y z a x hx => by
      simp only [Submodule.coe_add, Pi.add_apply, hI₁ y a x hx, hI₂ z a x hx]
  have hsum' : ∀ u, I₁ (P₁ u) + I₂ (P₂ u) = u := fun u => smoothSections_ext hκ fun a x hx => by
    rw [hIv _ _ a x hx, hP₁ u a x hx, hP₂ u a x hx, hsum]
  have hPI : ∀ y z, P₁ (I₁ y + I₂ z) = y ∧ P₂ (I₁ y + I₂ z) = z := fun y z =>
    ⟨smoothSections_ext hκ₁ fun a x hx => by rw [hP₁ _ a x hx, hIv _ _ a x hx, map_add, h11, h12, add_zero],
     smoothSections_ext hκ₂ fun a x hx => by rw [hP₂ _ a x hx, hIv _ _ a x hx, map_add, h21, h22, zero_add]⟩
  refine ⟨P₁, P₂, I₁, I₂, hP₁, hP₂, fun j => ?_⟩
  obtain ⟨T₁, hT₁⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ) (σ' := σ₁) hκ hκ₁ hσ hσ₁ p₁ hp₁ P₁ hP₁ j
  obtain ⟨T₂, hT₂⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ) (σ' := σ₂) hκ hκ₂ hσ hσ₂ p₂ hp₂ P₂ hP₂ j
  obtain ⟨R₁, hR₁⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ₁) (σ' := σ) hκ₁ hκ hσ₁ hσ i₁ hi₁ I₁ hI₁ j
  obtain ⟨R₂, hR₂⟩ := exists_completedLevel_extension_of_isConstantBundleMap (σ := σ₂) (σ' := σ) hκ₂ hκ hσ₂ hσ i₂ hi₂ I₂ hI₂ j
  exact exists_completedLevelEquiv_prod_two_of_extensions σ σ₁ σ₂ j P₁ P₂ I₁ I₂ hsum' hPI T₁ T₂ hT₁ hT₂ R₁ R₂ hR₁ hR₂
end MonopoleEquations.CompletedSpaceSplitting
