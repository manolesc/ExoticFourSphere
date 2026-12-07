import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumConstantBundleMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.CompletedSpaceSplitting
open MonopoleEquations

section
variable {S S₁ S₂ S₃ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S₂] [Module ℝ S₂] [AddCommGroup S₃] [Module ℝ S₃]

theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  UniformSpace.Completion.denseRange_coe (α := σ.Level k)

theorem exists_completedLevelEquiv_prod_three_of_extensions (σ : InnerProductScale S) (σ₁ : InnerProductScale S₁) (σ₂ : InnerProductScale S₂) (σ₃ : InnerProductScale S₃) (j : ℕ)
    (P₁ : S →ₗ[ℝ] S₁) (P₂ : S →ₗ[ℝ] S₂) (P₃ : S →ₗ[ℝ] S₃)
    (I₁ : S₁ →ₗ[ℝ] S) (I₂ : S₂ →ₗ[ℝ] S) (I₃ : S₃ →ₗ[ℝ] S)
    (hsum : ∀ u, I₁ (P₁ u) + I₂ (P₂ u) + I₃ (P₃ u) = u)
    (hPI : ∀ y z w, P₁ (I₁ y + I₂ z + I₃ w) = y ∧ P₂ (I₁ y + I₂ z + I₃ w) = z ∧ P₃ (I₁ y + I₂ z + I₃ w) = w)
    (T₁ : σ.CompletedLevel j →L[ℝ] σ₁.CompletedLevel j) (T₂ : σ.CompletedLevel j →L[ℝ] σ₂.CompletedLevel j) (T₃ : σ.CompletedLevel j →L[ℝ] σ₃.CompletedLevel j)
    (hT₁ : ∀ u, T₁ (σ.toCompletedLevel j u) = σ₁.toCompletedLevel j (P₁ u)) (hT₂ : ∀ u, T₂ (σ.toCompletedLevel j u) = σ₂.toCompletedLevel j (P₂ u))
    (hT₃ : ∀ u, T₃ (σ.toCompletedLevel j u) = σ₃.toCompletedLevel j (P₃ u))
    (R₁ : σ₁.CompletedLevel j →L[ℝ] σ.CompletedLevel j) (R₂ : σ₂.CompletedLevel j →L[ℝ] σ.CompletedLevel j) (R₃ : σ₃.CompletedLevel j →L[ℝ] σ.CompletedLevel j)
    (hR₁ : ∀ u, R₁ (σ₁.toCompletedLevel j u) = σ.toCompletedLevel j (I₁ u)) (hR₂ : ∀ u, R₂ (σ₂.toCompletedLevel j u) = σ.toCompletedLevel j (I₂ u))
    (hR₃ : ∀ u, R₃ (σ₃.toCompletedLevel j u) = σ.toCompletedLevel j (I₃ u)) :
    ∃ e : σ.CompletedLevel j ≃L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j × σ₃.CompletedLevel j),
      (∀ u, e (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u), σ₃.toCompletedLevel j (P₃ u))) ∧
      ∀ y z w, e (σ.toCompletedLevel j (I₁ y + I₂ z + I₃ w)) = (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z, σ₃.toCompletedLevel j w) := by
  let F : σ.CompletedLevel j →L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j × σ₃.CompletedLevel j) := T₁.prod (T₂.prod T₃)
  let G : (σ₁.CompletedLevel j × σ₂.CompletedLevel j × σ₃.CompletedLevel j) →L[ℝ] σ.CompletedLevel j :=
    R₁ ∘L ContinuousLinearMap.fst ℝ _ _ + R₂ ∘L (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) +
      R₃ ∘L (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
  have hF : ∀ u, F (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u), σ₃.toCompletedLevel j (P₃ u)) := fun u => by
    simp only [F, ContinuousLinearMap.prod_apply, hT₁, hT₂, hT₃]
  have hG : ∀ y z w, G (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z, σ₃.toCompletedLevel j w) = σ.toCompletedLevel j (I₁ y + I₂ z + I₃ w) := fun y z w => by
    simp only [G, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hR₁, hR₂, hR₃, map_add]
  have h1 : Function.LeftInverse G F := by
    have : (fun x => G (F x)) = id := (denseRange_toCompletedLevel σ j).equalizer (G.continuous.comp F.continuous)
      continuous_id (funext fun u => by
        simp only [Function.comp_apply, id, hF, hG, hsum])
    exact fun x => congrFun this x
  have h2 : Function.RightInverse G F := by
    have hd : DenseRange (Prod.map (σ₁.toCompletedLevel j) (Prod.map (σ₂.toCompletedLevel j) (σ₃.toCompletedLevel j))) :=
      (denseRange_toCompletedLevel σ₁ j).prodMap ((denseRange_toCompletedLevel σ₂ j).prodMap (denseRange_toCompletedLevel σ₃ j))
    have : (fun x => F (G x)) = id := hd.equalizer (F.continuous.comp G.continuous)
      continuous_id (funext fun v => by
        obtain ⟨y, z, w⟩ := v
        simp only [Function.comp_apply, id, Prod.map_apply, hG, hF, (hPI y z w).1, (hPI y z w).2.1,
          (hPI y z w).2.2])
    exact fun x => congrFun this x
  refine ⟨ContinuousLinearEquiv.equivOfInverse F G h1 h2, fun u => ?_, fun y z w => ?_⟩
  · exact hF u
  · show F _ = _
    rw [hF, (hPI y z w).1, (hPI y z w).2.1, (hPI y z w).2.2]

theorem exists_completedLevelEquiv_prod_two_of_extensions (σ : InnerProductScale S) (σ₁ : InnerProductScale S₁) (σ₂ : InnerProductScale S₂) (j : ℕ)
    (P₁ : S →ₗ[ℝ] S₁) (P₂ : S →ₗ[ℝ] S₂) (I₁ : S₁ →ₗ[ℝ] S) (I₂ : S₂ →ₗ[ℝ] S)
    (hsum : ∀ u, I₁ (P₁ u) + I₂ (P₂ u) = u)
    (hPI : ∀ y z, P₁ (I₁ y + I₂ z) = y ∧ P₂ (I₁ y + I₂ z) = z)
    (T₁ : σ.CompletedLevel j →L[ℝ] σ₁.CompletedLevel j) (T₂ : σ.CompletedLevel j →L[ℝ] σ₂.CompletedLevel j)
    (hT₁ : ∀ u, T₁ (σ.toCompletedLevel j u) = σ₁.toCompletedLevel j (P₁ u)) (hT₂ : ∀ u, T₂ (σ.toCompletedLevel j u) = σ₂.toCompletedLevel j (P₂ u))
    (R₁ : σ₁.CompletedLevel j →L[ℝ] σ.CompletedLevel j) (R₂ : σ₂.CompletedLevel j →L[ℝ] σ.CompletedLevel j)
    (hR₁ : ∀ u, R₁ (σ₁.toCompletedLevel j u) = σ.toCompletedLevel j (I₁ u)) (hR₂ : ∀ u, R₂ (σ₂.toCompletedLevel j u) = σ.toCompletedLevel j (I₂ u)) :
    ∃ e : σ.CompletedLevel j ≃L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j),
      (∀ u, e (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u))) ∧
      ∀ y z, e (σ.toCompletedLevel j (I₁ y + I₂ z)) = (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z) := by
  let F : σ.CompletedLevel j →L[ℝ] (σ₁.CompletedLevel j × σ₂.CompletedLevel j) := T₁.prod T₂
  let G : (σ₁.CompletedLevel j × σ₂.CompletedLevel j) →L[ℝ] σ.CompletedLevel j :=
    R₁ ∘L ContinuousLinearMap.fst ℝ _ _ + R₂ ∘L ContinuousLinearMap.snd ℝ _ _
  have hF : ∀ u, F (σ.toCompletedLevel j u) = (σ₁.toCompletedLevel j (P₁ u), σ₂.toCompletedLevel j (P₂ u)) := fun u => by
    simp only [F, ContinuousLinearMap.prod_apply, hT₁, hT₂]
  have hG : ∀ y z, G (σ₁.toCompletedLevel j y, σ₂.toCompletedLevel j z) = σ.toCompletedLevel j (I₁ y + I₂ z) := fun y z => by
    simp only [G, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hR₁, hR₂, map_add]
  have h1 : Function.LeftInverse G F := by
    have : (fun x => G (F x)) = id := (denseRange_toCompletedLevel σ j).equalizer (G.continuous.comp F.continuous)
      continuous_id (funext fun u => by
        simp only [Function.comp_apply, id, hF, hG, hsum])
    exact fun x => congrFun this x
  have h2 : Function.RightInverse G F := by
    have hd : DenseRange (Prod.map (σ₁.toCompletedLevel j) (σ₂.toCompletedLevel j)) := (denseRange_toCompletedLevel σ₁ j).prodMap (denseRange_toCompletedLevel σ₂ j)
    have : (fun x => F (G x)) = id := hd.equalizer (F.continuous.comp G.continuous)
      continuous_id (funext fun v => by
        obtain ⟨y, z⟩ := v
        simp only [Function.comp_apply, id, Prod.map_apply, hG, hF, (hPI y z).1, (hPI y z).2])
    exact fun x => congrFun this x
  refine ⟨ContinuousLinearEquiv.equivOfInverse F G h1 h2, fun u => ?_, fun y z => ?_⟩
  · exact hF u
  · show F _ = _
    rw [hF, (hPI y z).1, (hPI y z).2]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem smoothSections_ext [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : κ.smoothSections}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v :=
  ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W κ hκ).1 u v fun a x hx => h a x hx

theorem exists_sectionMap_of_isConstantBundleMap [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (L : W →L[ℝ] W')
    (hL : κ.IsConstantBundleMap κ' L) : ∃ P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = L (u.1 a x) :=
  ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W' κ' hκ').2.2.2.1 L hL

theorem exists_completedLevel_extension_of_isConstantBundleMap [Fact CompletedSpaceExtensionExists] [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (L : W →L[ℝ] W')
    (hL : κ.IsConstantBundleMap κ' L) (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (hP : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = L (u.1 a x))
    (j : ℕ) : ∃ T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel j, ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel j (P u) := by
  obtain ⟨T, hT⟩ := (((Fact.out : CompletedSpaceExtensionExists) X 𝒜 W κ σ hκ hσ).2 W' κ' σ' hκ' hσ').1 L hL j j le_rfl
  refine ⟨T, fun u => ?_⟩
  obtain ⟨v, hv, hTv⟩ := hT u
  rw [hTv, smoothSections_ext hκ' (fun a x hx => (hv a hx).trans (hP u a x hx).symm)]

theorem extendsFibreMap_of_apply_toCompletedLevel {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (L : W → W')
    (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (hP : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = L (u.1 a x)) (j : ℕ)
    (f : σ.CompletedLevel j → σ'.CompletedLevel j) (hf : ∀ u, f (σ.toCompletedLevel j u) = σ'.toCompletedLevel j (P u)) : ExtendsFibreMap σ σ' j j L f := by
  intro u
  refine ⟨P u, ?_, hf u⟩
  intro a x hx
  exact hP u a x hx
end
end MonopoleEquations.CompletedSpaceSplitting
