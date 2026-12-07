import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactManifoldPointEvaluation

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]
theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x
end

theorem inner_self_mono {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) {j k : ℕ} (h : j ≤ k) (u : S) :
    σ.innerForm j u u ≤ σ.innerForm k u u := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (σ.inner_self_le_succ n u)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _

def chartEvaluation (κ : TransitionCocycle 𝒜 W) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : κ.smoothSections →ₗ[ℝ] W where
  toFun u := u.1 a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pointEvaluation_apply_and_norm_le [CompleteSpace W] {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (m : ℕ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (C : ℝ) (hC : 0 ≤ C) (hE : ∀ u, ‖σ.toCompletedLevel m u‖ = σ.levelNorm m u) (hd : DenseRange (σ.toCompletedLevel m))
    (hb : ∀ u : κ.smoothSections, ‖u.1 a x‖ ≤ C * σ.levelNorm m u) :
    (∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x) ∧ ‖pointEvaluation σ m a x‖ ≤ C := by
  have hn : ∀ u, ‖chartEvaluation κ a x u‖ ≤ C * ‖σ.toCompletedLevel m u‖ := fun u => by rw [hE]; exact hb u
  have hex : ∃ T : σ.CompletedLevel m →L[ℝ] W, ∀ u, T (σ.toCompletedLevel m u) = u.1 a x :=
    ⟨(chartEvaluation κ a x).extendOfNorm (σ.toCompletedLevel m), fun u => LinearMap.extendOfNorm_eq hd ⟨C, hn⟩ u⟩
  have hs : ∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x := by
    intro u; unfold pointEvaluation; rw [dif_pos hex]; exact hex.choose_spec u
  have hev : pointEvaluation σ m a x = (chartEvaluation κ a x).extendOfNorm (σ.toCompletedLevel m) :=
    (LinearMap.extendOfNorm_unique hd C hn (pointEvaluation σ m a x) (LinearMap.ext fun u => hs u)).symm
  refine ⟨hs, ?_⟩
  rw [hev]; exact LinearMap.opNorm_extendOfNorm_le hd hC hn

theorem exists_norm_chart_apply_le_levelNorm [Fact ChartJetNormBound] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (σ : InnerProductScale κ.smoothSections) (hco : IsEquivalentToCoordinateNorm σ) (m : ℕ) (hm : 4 ≤ m)
    (K : CompactShrinking 𝒜) : ∃ C, 0 ≤ C ∧ ∀ a x (u : κ.smoothSections), ‖u.1 a x‖ ≤ C * σ.levelNorm m u := by
  have hC := fun b => (Fact.out : ChartJetNormBound) X 𝒜 W κ hκ K b (K.compactPiece b) 0 (K.isCompact b) (K.subset_chartTarget b)
  choose Cb hCb using hC
  obtain ⟨C4, hC4p, hC4⟩ := hco K 4
  set D := ∑ b, max (Cb b) 0 with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨√(D * C4), Real.sqrt_nonneg _, fun a x u => ?_⟩
  by_cases hx : x ∈ 𝒜.chartTarget a
  swap
  · rw [u.2.2 a x hx, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨b, hb1, hb2⟩ := K.exists_mem_interior ((𝒜.chart a).symm x)
  have hov : x ∈ 𝒜.overlap a b := ⟨hx, hb1⟩
  have hy : 𝒜.transition a b x ∈ K.compactPiece b := interior_subset hb2
  have e1 : ‖u.1 a x‖ = ‖u.1 b (𝒜.transition a b x)‖ := by rw [u.2.1.2 a b x hov, hκ.norm_apply_eq a b x hov]
  have hcn : 0 ≤ K.jetNormSq 4 u.1 := compactShrinking_jetNormSq_nonneg _ _ _
  have hip : σ.innerForm 4 u u ≤ σ.innerForm m u u := inner_self_mono σ hm u
  have key : ‖u.1 a x‖ ^ 2 ≤ D * C4 * σ.innerForm m u u := by
    rw [e1, ← jetNormSq_zero]
    calc _ ≤ Cb b * K.jetNormSq 4 u.1 := (hCb b u).2 _ hy
      _ ≤ D * K.jetNormSq 4 u.1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
          (Finset.single_le_sum (f := fun b => max (Cb b) 0) (fun i _ => le_max_right _ _)
            (Finset.mem_univ b))) hcn
      _ ≤ D * (C4 * σ.innerForm 4 u u) := mul_le_mul_of_nonneg_left (hC4 u).2 hD
      _ ≤ D * C4 * σ.innerForm m u u := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hip (mul_nonneg hD hC4p.le)
  calc ‖u.1 a x‖ = √(‖u.1 a x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(D * C4 * σ.innerForm m u u) := Real.sqrt_le_sqrt key
    _ = √(D * C4) * σ.levelNorm m u := by rw [Real.sqrt_mul (mul_nonneg hD hC4p.le)]; rfl

end CompactManifoldPointEvaluation
end MonopoleEquations
