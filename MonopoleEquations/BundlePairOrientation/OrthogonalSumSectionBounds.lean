import MonopoleEquations.BundlePairOrientation.OrthogonalSumSectionEquiv
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace OrthogonalSumSections

section
variable {S S₁ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]

theorem inner_prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u v : S × S₁) :
    (σ.prod τ).innerForm k u v = σ.innerForm k u.1 v.1 + τ.innerForm k u.2 v.2 := by
  simp [InnerProductScale.prod]

theorem scaleInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u :=
  (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_fst_le_prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    σ.levelNorm k u.1 ≤ (σ.prod τ).levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (scaleInner_self_nonneg τ k u.2))

theorem levelNorm_snd_le_prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    τ.levelNorm k u.2 ≤ (σ.prod τ).levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (scaleInner_self_nonneg σ k u.1))

theorem levelNorm_prod_le_add (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    (σ.prod τ).levelNorm k u ≤ σ.levelNorm k u.1 + τ.levelNorm k u.2 := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  have ha := scaleInner_self_nonneg σ k u.1
  have hb := scaleInner_self_nonneg τ k u.2
  have hsa := Real.sqrt_nonneg (σ.innerForm k u.1 u.1)
  have hsb := Real.sqrt_nonneg (τ.innerForm k u.2 u.2)
  calc √(σ.innerForm k u.1 u.1 + τ.innerForm k u.2 u.2)
      ≤ √((√(σ.innerForm k u.1 u.1) + √(τ.innerForm k u.2 u.2)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg hsa hsb]
    _ = √(σ.innerForm k u.1 u.1) + √(τ.innerForm k u.2 u.2) := Real.sqrt_sq (add_nonneg hsa hsb)

theorem levelNorm_add_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    σ.levelNorm k (u + v) ≤ σ.levelNorm k u + σ.levelNorm k v := by
  have h := fun w => ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 w
  rw [← h, ← h, ← h, map_add]
  exact norm_add_le _ _

theorem exists_nonneg_bound_of_isBoundedLinear {S' : Type} [AddCommGroup S'] [Module ℝ S'] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {k : ℕ}
    {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' k k P) : ∃ C, 0 ≤ C ∧ ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm k u := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun u =>
    (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg σ k u))⟩
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

def inlSections (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) : κ.smoothSections →ₗ[ℝ] (κ.orthogonalSum κ₁).smoothSections :=
  (sectionsEquivProd κ κ₁).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
def inrSections (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) : κ₁.smoothSections →ₗ[ℝ] (κ.orthogonalSum κ₁).smoothSections :=
  (sectionsEquivProd κ κ₁).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
def fstSections (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) : (κ.orthogonalSum κ₁).smoothSections →ₗ[ℝ] κ.smoothSections :=
  LinearMap.fst ℝ _ _ ∘ₗ (sectionsEquivProd κ κ₁).toLinearMap
def sndSections (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) : (κ.orthogonalSum κ₁).smoothSections →ₗ[ℝ] κ₁.smoothSections :=
  LinearMap.snd ℝ _ _ ∘ₗ (sectionsEquivProd κ κ₁).toLinearMap

theorem sectionsEquivProd_symm_eq_inl_add_inr (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁) (p : κ.smoothSections × κ₁.smoothSections) :
    (sectionsEquivProd κ κ₁).symm p = inlSections κ κ₁ p.1 + inrSections κ κ₁ p.2 := by
  rw [inlSections, inrSections, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← map_add]
  congr 1; ext <;> simp

variable (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁)
theorem isPointwiseMultiplication_inlSections : IsPointwiseMultiplication (inlSections κ κ₁) (fun _ _ => orthogonalSumInl W W₁) := fun _ _ _ _ => rfl
theorem isPointwiseMultiplication_inrSections : IsPointwiseMultiplication (inrSections κ κ₁) (fun _ _ => orthogonalSumInr W W₁) := fun _ _ _ _ => rfl
theorem isPointwiseMultiplication_fstSections : IsPointwiseMultiplication (fstSections κ κ₁) (fun _ _ => orthogonalSumFst W W₁) := fun _ _ _ _ => rfl
theorem isPointwiseMultiplication_sndSections : IsPointwiseMultiplication (sndSections κ κ₁) (fun _ _ => orthogonalSumSnd W W₁) := fun _ _ _ _ => rfl

theorem isBundleMorphism_orthogonalSumInl : κ.IsBundleMorphism (κ.orthogonalSum κ₁) (fun _ _ => orthogonalSumInl W W₁) := by
  refine ⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩
  ext v; apply orthogonalSum_ext
  · rfl
  · show (0 : W₁) = κ₁ a b x 0; simp
theorem isBundleMorphism_orthogonalSumInr : κ₁.IsBundleMorphism (κ.orthogonalSum κ₁) (fun _ _ => orthogonalSumInr W W₁) := by
  refine ⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩
  ext v; apply orthogonalSum_ext
  · show (0 : W) = κ a b x 0; simp
  · rfl
theorem isBundleMorphism_orthogonalSumFst : (κ.orthogonalSum κ₁).IsBundleMorphism κ (fun _ _ => orthogonalSumFst W W₁) :=
  ⟨fun a => contDiffOn_const, fun a b x hx => by ext v; rfl⟩
theorem isBundleMorphism_orthogonalSumSnd : (κ.orthogonalSum κ₁).IsBundleMorphism κ₁ (fun _ _ => orthogonalSumSnd W W₁) :=
  ⟨fun a => contDiffOn_const, fun a b x hx => by ext v; rfl⟩
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]

theorem isOrderZeroEquiv_sectionsEquivProd_symm [Fact BundleMapsActOnSections] [Fact ContinuousExtensionProperties] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle)
    (hκ₁ : κ₁.IsOrthogonalCocycle) (hS : (κ.orthogonalSum κ₁).IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {τ : InnerProductScale κ₁.smoothSections}
    {ρ : InnerProductScale (κ.orthogonalSum κ₁).smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hτ : IsEquivalentToCoordinateNorm τ) (hρ : IsEquivalentToCoordinateNorm ρ) :
    (σ.prod τ).IsOrderZeroEquiv ρ (sectionsEquivProd κ κ₁).symm := by
  have hM := (Fact.out : BundleMapsActOnSections)
  have h1 := (hM X 𝒜 G W (OrthogonalSum W W₁) κ (κ.orthogonalSum κ₁) _ hκ hS (isBundleMorphism_orthogonalSumInl κ κ₁)).2.2.1 _ σ ρ
    (isPointwiseMultiplication_inlSections κ κ₁) hσ hρ
  have h2 := (hM X 𝒜 G W₁ (OrthogonalSum W W₁) κ₁ (κ.orthogonalSum κ₁) _ hκ₁ hS (isBundleMorphism_orthogonalSumInr κ κ₁)).2.2.1 _ τ ρ
    (isPointwiseMultiplication_inrSections κ κ₁) hτ hρ
  have h3 := (hM X 𝒜 G (OrthogonalSum W W₁) W (κ.orthogonalSum κ₁) κ _ hS hκ (isBundleMorphism_orthogonalSumFst κ κ₁)).2.2.1 _ ρ σ
    (isPointwiseMultiplication_fstSections κ κ₁) hρ hσ
  have h4 := (hM X 𝒜 G (OrthogonalSum W W₁) W₁ (κ.orthogonalSum κ₁) κ₁ _ hS hκ₁ (isBundleMorphism_orthogonalSumSnd κ κ₁)).2.2.1 _ ρ τ
    (isPointwiseMultiplication_sndSections κ κ₁) hρ hτ
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨C1, hC1, h1k⟩ := exists_nonneg_bound_of_isBoundedLinear (h1 k)
    obtain ⟨C2, hC2, h2k⟩ := exists_nonneg_bound_of_isBoundedLinear (h2 k)
    refine ⟨C1 + C2, fun p => ?_⟩
    show ρ.levelNorm k ((sectionsEquivProd κ κ₁).symm p) ≤ _
    rw [sectionsEquivProd_symm_eq_inl_add_inr]
    refine (levelNorm_add_le ρ k _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (levelNorm_fst_le_prod σ τ k p) hC1
    have := mul_le_mul_of_nonneg_left (levelNorm_snd_le_prod σ τ k p) hC2
    nlinarith [h1k p.1, h2k p.2]
  · obtain ⟨C3, hC3, h3k⟩ := exists_nonneg_bound_of_isBoundedLinear (h3 k)
    obtain ⟨C4, hC4, h4k⟩ := exists_nonneg_bound_of_isBoundedLinear (h4 k)
    refine ⟨C3 + C4, fun u => ?_⟩
    show (σ.prod τ).levelNorm k (sectionsEquivProd κ κ₁ u) ≤ _
    refine (levelNorm_prod_le_add σ τ k _).trans ?_
    have e3 := h3k u
    have e4 := h4k u
    simp only [fstSections, sndSections, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.fst_apply,
      LinearMap.snd_apply] at e3 e4
    linarith
end
end OrthogonalSumSections
end MonopoleEquations
