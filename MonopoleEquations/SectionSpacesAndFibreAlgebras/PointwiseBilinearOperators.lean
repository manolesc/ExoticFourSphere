import MonopoleEquations.SectionSpacesAndFibreAlgebras.BilinearJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace BilinearOperatorBounds

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem exists_integralJetNormSq_apply_le_mul_inner (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (K : CompactShrinking 𝒜)
    (a : Fin 𝒜.numCharts) (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (B : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W''))
    (hB : 𝒜.IsSmooth B) (hQ : IsPointwiseBilinearRepresentedBy Q B) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ E, 0 ≤ E ∧ ∀ u v, integralJetNormSq (K.compactPiece a) j ((Q u v).1 a) ≤ E * (σ.innerForm m u u * σ'.innerForm j v v) := by
  have hU := isOpen_chartTarget a
  obtain ⟨C, hCb⟩ := (hJ W W' W'' (K.compactPiece a) (𝒜.chartTarget a) j (K.isCompact a) hU (K.subset_chartTarget a)).2.2.1 (B a) (hB a)
  obtain ⟨D, hD0, hD⟩ := exists_setIntegral_jetNormSq_mul_jetNormSq_le hJ hC hκ hκ' hσ hσ' K a hm hj
  refine ⟨|C| * (((j : ℝ) + 1) * D), by positivity, fun u v => ?_⟩
  have hsu := contDiffOn_smoothSections_apply u a
  have hsv := contDiffOn_smoothSections_apply v a
  have hpt : ∀ x ∈ K.compactPiece a, jetNormSq j ((Q u v).1 a) x ≤
      |C| * ∑ i ∈ Finset.range (j + 1), jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x := by
    intro x hx
    have heq : (Q u v).1 a =ᶠ[𝓝 x] fun y => B a y (u.1 a y) (v.1 a y) :=
      Filter.eventually_of_mem (hU.mem_nhds (K.subset_chartTarget a hx)) fun y hy => hQ u v a y hy
    have hj2 : jetNormSq j ((Q u v).1 a) x = jetNormSq j (fun y => B a y (u.1 a y) (v.1 a y)) x := by
      simp only [jetNormSq]
      exact Finset.sum_congr rfl fun n _ => by rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [hj2]
    exact (hCb (u.1 a) (v.1 a) hsu hsv x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _)))
  have hint : ∀ i ∈ Finset.range (j + 1),
      Integrable (fun x => jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x) (volume.restrict (K.compactPiece a)) :=
    fun i _ => ((continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) i hsu).mul
      (continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) (j - i) hsv)).integrableOn_compact (K.isCompact a)
  calc integralJetNormSq (K.compactPiece a) j ((Q u v).1 a)
      ≤ ∫ x in K.compactPiece a, |C| * ∑ i ∈ Finset.range (j + 1), jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg _ _ _)
          ((integrable_finset_sum _ hint).const_mul _)
          (ae_restrict_of_forall_mem (K.isCompact a).measurableSet hpt)
    _ = |C| * ∑ i ∈ Finset.range (j + 1), ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x := by
        rw [integral_const_mul, integral_finsetSum _ hint]
    _ ≤ |C| * ∑ i ∈ Finset.range (j + 1), D * (σ.innerForm m u u * σ'.innerForm j v v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hD u v i hi) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem isBoundedBilinear_of_isPointwiseBilinearRepresentedBy (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hS : AtlasShrinkingExists) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    (hσ'' : IsEquivalentToCoordinateNorm σ'') (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (B : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W''))
    (hB : 𝒜.IsSmooth B) (hQ : IsPointwiseBilinearRepresentedBy Q B) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    σ.IsBoundedBilinear σ' σ'' m j j Q := by
  obtain ⟨K⟩ := (hS X 𝒜).2.1
  choose E hE0 hE using fun a => exists_integralJetNormSq_apply_le_mul_inner hJ hC hκ hκ' hσ hσ' K a Q B hB hQ hm hj
  obtain ⟨C'', hC''0, h''⟩ := hσ'' K j
  have hF0 : 0 ≤ C'' * ∑ a, E a := mul_nonneg hC''0.le (Finset.sum_nonneg fun a _ => hE0 a)
  refine ⟨Real.sqrt (C'' * ∑ a, E a), fun u v => ?_⟩
  have hip : σ''.innerForm j (Q u v) (Q u v) ≤ (C'' * ∑ a, E a) * (σ.innerForm m u u * σ'.innerForm j v v) := by
    calc σ''.innerForm j (Q u v) (Q u v) ≤ C'' * K.jetNormSq j (Q u v).1 := (h'' _).1
      _ ≤ C'' * ∑ a, E a * (σ.innerForm m u u * σ'.innerForm j v v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hE a u v) hC''0.le
      _ = _ := by rw [← Finset.sum_mul]; ring
  unfold InnerProductScale.levelNorm
  rw [← Real.sqrt_mul hF0, ← Real.sqrt_mul (mul_nonneg hF0 (levelInner_self_nonneg _ _ _))]
  exact Real.sqrt_le_sqrt (hip.trans_eq (by ring))

theorem isPointwiseBilinearRepresentedBy_flip (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (B : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W''))
    (hQ : IsPointwiseBilinearRepresentedBy Q B) : IsPointwiseBilinearRepresentedBy Q.flip (fun a x => (B a x).flip) := fun v u a x hx => by
  rw [LinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hQ u v a x hx

theorem isSmooth_flip (B : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) (hB : 𝒜.IsSmooth B) :
    𝒜.IsSmooth (fun a x => (B a x).flip) := fun a =>
  (ContinuousLinearMap.flipₗᵢ ℝ W W' W'').contDiff.comp_contDiffOn (hB a)

end
end BilinearOperatorBounds
end MonopoleEquations
