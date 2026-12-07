import MonopoleEquations.SectionSpacesAndFibreAlgebras.SuperpositionSmoothnessInduction

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem superpositionContDiffOfOrder_forall [Fact SmoothCompositionContinuous] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties]
    [Fact LocalOperatorsExist] (N : ℕ) : SuperpositionContDiffOfOrder 𝒜 N := by
  induction N with
  | zero =>
    intro W W' _ _ _ _ _ _ κ κ' σ σ' n m f _ _ _ _ _ _ hf
    rw [Nat.cast_zero, contDiff_zero]
    exact hf.1
  | succ N ih => exact superpositionProperty_succ N ih

end SuperpositionOperatorSmoothness
open SuperpositionOperatorSmoothness

theorem smoothCompositionDifferentiable_of_facts [Fact SmoothCompositionContinuous] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties]
    [Fact LocalOperatorsExist] : SmoothCompositionDifferentiable := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' σ σ' hσ hσ' n hn m hm
  have hNC := (Fact.out : SmoothCompositionContinuous) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' n hn
  have hex : ∀ k, 8 ≤ k → ∃ f, IsSuperpositionOperator σ σ' k n f := fun k hk => by
    obtain ⟨f, hfc, hfp⟩ := hNC.2 k hk
    exact ⟨f, contDiff_infty.2 fun N =>
      superpositionContDiffOfOrder_forall (𝒜 := 𝒜) N W W' κ κ' σ σ' n k f hκ hκ' hσ hσ' hn hk ⟨hfc, hfp⟩, hfp⟩
  have hnem : ∀ k, 8 ≤ k → IsSuperpositionOperator σ σ' k n (superpositionOperator σ σ' k n) := fun k hk => by
    unfold superpositionOperator
    rw [dif_pos (hex k hk)]
    exact (hex k hk).choose_spec
  refine ⟨hnem m hm, ?_, ?_⟩
  · intro t y
    have h1 := hnem (m + 1) (by omega)
    have h0 := hnem m hm
    have hc1 : Continuous (superpositionOperator σ σ' (m + 1) n t) :=
      h1.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hc0 : Continuous (superpositionOperator σ σ' m n t) :=
      h0.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hd := ((Fact.out : ContinuousExtensionProperties) _ σ _ σ (m + 1) (m + 1)).2.2.1
    have hi := (((Fact.out : ContinuousExtensionProperties) _ σ _ σ (m + 1) m).2.2.2.2.2.1 (by omega)).1
    have hi' := (((Fact.out : ContinuousExtensionProperties) _ σ' _ σ' (m + 1) m).2.2.2.2.2.1 (by omega)).1
    have heq : (fun y => σ'.inclusion (m + 1) m (superpositionOperator σ σ' (m + 1) n t y)) =
        fun y => superpositionOperator σ σ' m n t (σ.inclusion (m + 1) m y) := by
      refine DenseRange.equalizer hd ((σ'.inclusion (m + 1) m).continuous.comp hc1)
        (hc0.comp (σ.inclusion (m + 1) m).continuous) ?_
      funext u
      obtain ⟨u', hu'⟩ := hNC.1 t u
      simp only [Function.comp]
      rw [h1.2 t u u' hu', hi' u', hi u, h0.2 t u u' hu']
    exact congrFun heq y
  · intro t u v v' hv'
    have h0 := hnem m hm
    choose Sx hSx using hNC.1
    obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
    have hSl : ∀ r a, ∀ x ∈ 𝒜.chartTarget a,
        (Sx t (u + r • v)).1 a x = n (t + r * 0) a x (u.1 a x + r • v.1 a x) := by
      intro r a x hx
      rw [hSx _ _ a x hx, mul_zero, add_zero]; rfl
    have hG : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
        v'.1 a x = (0 : ℝ) • timeDerivFamily n t a x (u.1 a x) + fderiv ℝ (n t a x) (u.1 a x) (v.1 a x) := by
      intro a x hx
      rw [hv' a x hx, zero_smul, zero_add]
    have hder := hasDerivAt_toCompletedLevel_along_line hσ' hn K m (fun r => Sx t (u + r • v)) u v t 0 hSl v' hG
    have hfun : (fun r : ℝ => σ'.toCompletedLevel m (Sx t (u + r • v))) =
        fun r : ℝ => superpositionOperator σ σ' m n t (σ.toCompletedLevel m u + r • σ.toCompletedLevel m v) := by
      funext r
      rw [← map_smul, ← map_add, h0.2 t (u + r • v) _ (hSx _ _)]
    have hd : DifferentiableAt ℝ (superpositionOperator σ σ' m n t) (σ.toCompletedLevel m u + (0 : ℝ) • σ.toCompletedLevel m v) := by
      have h2 := (h0.1.differentiable (by simp)) (t, σ.toCompletedLevel m u + (0 : ℝ) • σ.toCompletedLevel m v)
      exact h2.comp (σ.toCompletedLevel m u + (0 : ℝ) • σ.toCompletedLevel m v) (differentiableAt_const _ |>.prodMk differentiableAt_id)
    have hl : HasDerivAt (fun r : ℝ => σ.toCompletedLevel m u + r • σ.toCompletedLevel m v) (σ.toCompletedLevel m v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (σ.toCompletedLevel m v)).const_add (σ.toCompletedLevel m u)
    have hdiff : HasDerivAt (fun r : ℝ => superpositionOperator σ σ' m n t (σ.toCompletedLevel m u + r • σ.toCompletedLevel m v))
        (fderiv ℝ (superpositionOperator σ σ' m n t) (σ.toCompletedLevel m u + (0 : ℝ) • σ.toCompletedLevel m v) (σ.toCompletedLevel m v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => σ.toCompletedLevel m u + r • σ.toCompletedLevel m v) (0 : ℝ) hd.hasFDerivAt hl
    rw [← hfun] at hdiff
    have e := hdiff.unique hder
    simpa using e

instance instFactSmoothCompositionDifferentiable
    [Fact SmoothCompositionContinuous] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] :
    Fact SmoothCompositionDifferentiable := ⟨smoothCompositionDifferentiable_of_facts⟩

end MonopoleEquations
