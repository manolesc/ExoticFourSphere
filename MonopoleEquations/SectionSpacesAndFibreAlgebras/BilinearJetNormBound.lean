import MonopoleEquations.SectionSpacesAndFibreAlgebras.JointlySmoothSectionPaths
import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormInnerComparison
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

theorem jetNormSq_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (x : RealFourSpace)
    {k k' : ℕ} (h : k ≤ k') : jetNormSq k f x ≤ jetNormSq k' f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => sq_nonneg _)

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (x : RealFourSpace)
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ c) :
    jetNormSq k f x ≤ (k + 1) * c ^ 2 := by
  unfold jetNormSq
  calc ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i f x‖ ^ 2
      ≤ ∑ i ∈ Finset.range (k + 1), c ^ 2 := Finset.sum_le_sum fun i hi =>
        pow_le_pow_left₀ (norm_nonneg _) (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) 2
    _ = (k + 1) * c ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

def innerProductCoordEquiv (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] :
    L ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) :=
  (LinearEquiv.ofFinrankEq L (EuclideanSpace ℝ (Fin (Module.finrank ℝ L))) (by simp)).toContinuousLinearEquiv

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem exists_integralJetNormSq_bilinear_le (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (K : CompactShrinking 𝒜)
    (a : Fin 𝒜.numCharts) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ E, 0 ≤ E ∧ ∀ (R : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (D : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) (c : ℝ),
      (∀ a, ContDiffOn ℝ ∞ (D a) (𝒜.chartTarget a)) → IsPointwiseBilinearRepresentedBy R D → 0 ≤ c →
      (∀ x ∈ K.compactPiece a, ∀ i ≤ j, ‖iteratedFDeriv ℝ i (D a) x‖ ≤ c) →
      ∀ u v, integralJetNormSq (K.compactPiece a) j ((R u v).1 a) ≤ E * c ^ 2 * (σ.innerForm m u u * σ'.innerForm j v v) := by
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  let e1 := innerProductCoordEquiv (W →L[ℝ] W' →L[ℝ] W'')
  let e2 := innerProductCoordEquiv (W' →L[ℝ] W'')
  let b1 := (ContinuousLinearMap.compL ℝ W (W' →L[ℝ] W'') _
    e2.toContinuousLinearMap).comp e1.symm.toContinuousLinearMap
  let b2 := e2.symm.toContinuousLinearMap
  have h1 := fun i => (hJ _ W _ (K.compactPiece a) (𝒜.chartTarget a) i (K.isCompact a) hU (K.subset_chartTarget a)).2.2.1 (fun _ => b1)
    contDiffOn_const
  choose C1 hC1 using h1
  obtain ⟨C2, hC2⟩ := (hJ _ W' W'' (K.compactPiece a) (𝒜.chartTarget a) j (K.isCompact a) hU (K.subset_chartTarget a)).2.2.1 (fun _ => b2)
    contDiffOn_const
  obtain ⟨T, hT0, hT⟩ := exists_setIntegral_jetNormSq_mul_le_mul_inner hJ hC hκ hκ' hσ hσ' K a hm hj
  set A := ∑ i ∈ Finset.range (j + 1), |C1 i| * ((i : ℝ) + 1) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hAi : ∀ i ∈ Finset.range (j + 1), |C1 i| * ((i : ℝ) + 1) ≤ A := fun i hi =>
    Finset.single_le_sum (f := fun i => |C1 i| * ((i : ℝ) + 1)) (fun i _ => by positivity) hi
  set ne := ‖e1.toContinuousLinearMap‖
  refine ⟨|C2| * A * (((j : ℝ) + 1) * ne ^ 2) * (((j : ℝ) + 1) * T), by positivity, ?_⟩
  intro R D c hD hR hc hDc u v
  have hu := smoothSections_contDiffOn u a
  have hv := smoothSections_contDiffOn v a
  have hf : ContDiffOn ℝ ∞ (fun y => e1 (D a y)) (𝒜.chartTarget a) := e1.contDiff.comp_contDiffOn (hD a)
  have hg1 : ContDiffOn ℝ ∞ (fun y => b1 (e1 (D a y)) (u.1 a y)) (𝒜.chartTarget a) :=
    (b1.contDiff.comp_contDiffOn hf).clm_apply hu
  set Mc := ((j : ℝ) + 1) * (ne * c) ^ 2 with hMc
  have hMc0 : 0 ≤ Mc := by positivity
  have hM : ∀ x ∈ K.compactPiece a, jetNormSq j (fun y => e1 (D a y)) x ≤ Mc := fun x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le _ x j (mul_nonneg (norm_nonneg _) hc) fun i hi =>
      (e1.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
        ((hD a).contDiffAt (hU.mem_nhds (K.subset_chartTarget a hx))) (natCast_le_top i)).trans
        (mul_le_mul_of_nonneg_left (hDc x hx i hi) (norm_nonneg _))
  have hg1b : ∀ x ∈ K.compactPiece a, ∀ i ∈ Finset.range (j + 1),
      jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x ≤ |C1 i| * ((i : ℝ) + 1) * Mc * jetNormSq i (u.1 a) x := by
    intro x hx i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hs0 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), jetNormSq i' (fun y => e1 (D a y)) x * jetNormSq (i - i') (u.1 a) x :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _)
    calc jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x
        ≤ C1 i * ∑ i' ∈ Finset.range (i + 1), jetNormSq i' (fun y => e1 (D a y)) x * jetNormSq (i - i') (u.1 a) x :=
          hC1 i _ _ hf hu x hx
      _ ≤ |C1 i| * ∑ i' ∈ Finset.range (i + 1), jetNormSq i' (fun y => e1 (D a y)) x * jetNormSq (i - i') (u.1 a) x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |C1 i| * ∑ i' ∈ Finset.range (i + 1), Mc * jetNormSq i (u.1 a) x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' hi' => ?_) (abs_nonneg _)
          have hi' : i' ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
          exact mul_le_mul ((jetNormSq_mono _ x (hi'.trans hij)).trans (hM x hx))
            (jetNormSq_mono _ x (Nat.sub_le i i')) (jetNormSq_nonneg _ _ _) hMc0
      _ = |C1 i| * ((i : ℝ) + 1) * Mc * jetNormSq i (u.1 a) x := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hpt : ∀ x ∈ K.compactPiece a, jetNormSq j ((R u v).1 a) x ≤
      |C2| * A * Mc * ∑ i ∈ Finset.range (j + 1), jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x := by
    intro x hx
    have heq : (R u v).1 a =ᶠ[𝓝 x] fun y => b2 (b1 (e1 (D a y)) (u.1 a y)) (v.1 a y) :=
      Filter.eventually_of_mem (hU.mem_nhds (K.subset_chartTarget a hx)) fun y hy => by
        rw [hR u v a y hy]; simp [b1, b2]
    have hj2 : jetNormSq j ((R u v).1 a) x = jetNormSq j (fun y => b2 (b1 (e1 (D a y)) (u.1 a y)) (v.1 a y)) x := by
      simp only [jetNormSq]
      exact Finset.sum_congr rfl fun n _ => by rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [hj2]
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (j + 1),
        jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x * jetNormSq (j - i) (v.1 a) x :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _)
    calc jetNormSq j (fun y => b2 (b1 (e1 (D a y)) (u.1 a y)) (v.1 a y)) x
        ≤ C2 * ∑ i ∈ Finset.range (j + 1),
            jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x * jetNormSq (j - i) (v.1 a) x :=
          hC2 _ _ hg1 hv x hx
      _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1),
            jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x * jetNormSq (j - i) (v.1 a) x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1), A * Mc * (jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (abs_nonneg _)
          calc jetNormSq i (fun y => b1 (e1 (D a y)) (u.1 a y)) x * jetNormSq (j - i) (v.1 a) x
              ≤ (|C1 i| * ((i : ℝ) + 1) * Mc * jetNormSq i (u.1 a) x) * jetNormSq (j - i) (v.1 a) x :=
                mul_le_mul_of_nonneg_right (hg1b x hx i hi) (jetNormSq_nonneg _ _ _)
            _ = (|C1 i| * ((i : ℝ) + 1)) * Mc * (jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x) := by ring
            _ ≤ A * Mc * (jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAi i hi) hMc0)
                  (mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _))
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hint : ∀ i ∈ Finset.range (j + 1),
      Integrable (fun x => jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x) (volume.restrict (K.compactPiece a)) :=
    fun i _ => ((continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) i hu).mul
      (continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) (j - i) hv)).integrableOn_compact (K.isCompact a)
  calc integralJetNormSq (K.compactPiece a) j ((R u v).1 a)
      ≤ ∫ x in K.compactPiece a, |C2| * A * Mc * ∑ i ∈ Finset.range (j + 1), jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg _ _ _)
          ((integrable_finset_sum _ hint).const_mul _)
          (ae_restrict_of_forall_mem (K.isCompact a).measurableSet hpt)
    _ = |C2| * A * Mc * ∑ i ∈ Finset.range (j + 1), ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x := by
        rw [integral_const_mul, integral_finsetSum _ hint]
    _ ≤ |C2| * A * Mc * ∑ i ∈ Finset.range (j + 1), T * (σ.innerForm m u u * σ'.innerForm j v v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hT u v i hi) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hMc]; push_cast; ring

end
end SectionAndBilinearPaths
end MonopoleEquations
