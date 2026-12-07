import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

theorem jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ)
    (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f := integral_nonneg fun x => jetNormSq_nonneg k f x

theorem setIntegral_mul_le_mul_setIntegral_of_le {K : Set RealFourSpace} (hK : IsCompact K) {p q : RealFourSpace → ℝ} {A : ℝ}
    (hq : ContinuousOn q K) (hq0 : ∀ x, 0 ≤ q x) (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x ∈ K, p x ≤ A) :
    ∫ x in K, p x * q x ≤ A * ∫ x in K, q x := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hp0 x) (hq0 x))
    ((hq.integrableOn_compact hK).const_mul A) ?_
  exact ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
    mul_le_mul_of_nonneg_right (hp x hx) (hq0 x)

section
variable {S : Type} [AddCommGroup S] [Module ℝ S]
theorem innerProductScale_inner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)
theorem innerProductScale_inner_self_mono (σ : InnerProductScale S) {k k' : ℕ} (h : k ≤ k') (u : S) : σ.innerForm k u u ≤ σ.innerForm k' u u := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (σ.inner_self_le_succ n u)
end

theorem continuousOn_jetNormSq (hJ : LocalJetEstimates) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (k : ℕ)
    {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : ContinuousOn (jetNormSq k f) K :=
  (((hJ W W W K U k hK hU hKU).2.2.2.2 f f hf hf).1).mono hKU

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}


theorem smoothSections_contDiffOn (u : κ.smoothSections) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) :=
  (show κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 from u.2).1.1 a

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _

theorem integralJetNormSq_le_compactShrinking_jetNormSq (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) (a : Fin 𝒜.numCharts) :
    integralJetNormSq (K.compactPiece a) k (u a) ≤ K.jetNormSq k u :=
  Finset.single_le_sum (f := fun b => integralJetNormSq (K.compactPiece b) k (u b)) (fun _ _ => integralJetNormSq_nonneg _ _ _)
    (Finset.mem_univ a)

theorem exists_jetNormSq_le_mul_inner_add_four (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜)
    (a : Fin 𝒜.numCharts) (i : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, ∀ x ∈ K.compactPiece a, jetNormSq i (u.1 a) x ≤ C * σ.innerForm (i + 4) u u := by
  obtain ⟨C1, h1⟩ := hC X 𝒜 W κ hκ K a (K.compactPiece a) i (K.isCompact a) (K.subset_chartTarget a)
  obtain ⟨C2, hC2, h2⟩ := hσ K (i + 4)
  refine ⟨|C1| * C2, mul_nonneg (abs_nonneg _) hC2.le, fun u x hx => ?_⟩
  calc jetNormSq i (u.1 a) x ≤ C1 * K.jetNormSq (i + 4) u.1 := (h1 u).2 x hx
    _ ≤ |C1| * K.jetNormSq (i + 4) u.1 := mul_le_mul_of_nonneg_right (le_abs_self _) (compactShrinking_jetNormSq_nonneg _ _ _)
    _ ≤ |C1| * (C2 * σ.innerForm (i + 4) u u) := mul_le_mul_of_nonneg_left (h2 u).2 (abs_nonneg _)
    _ = _ := by ring

theorem exists_integralJetNormSq_le_mul_inner {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜) (a : Fin 𝒜.numCharts) (i : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, integralJetNormSq (K.compactPiece a) i (u.1 a) ≤ C * σ.innerForm i u u := by
  obtain ⟨C2, hC2, h2⟩ := hσ K i
  exact ⟨C2, hC2.le, fun u => (integralJetNormSq_le_compactShrinking_jetNormSq K i u.1 a).trans (h2 u).2⟩

theorem exists_setIntegral_jetNormSq_mul_le_mul_inner (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (K : CompactShrinking 𝒜)
    (a : Fin 𝒜.numCharts) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ D, 0 ≤ D ∧ ∀ (u : κ.smoothSections) (v : κ'.smoothSections), ∀ i ∈ Finset.range (j + 1),
      ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x ≤ D * (σ.innerForm m u u * σ'.innerForm j v v) := by
  choose Cu1 hCu1 hu1 using exists_jetNormSq_le_mul_inner_add_four hC hκ hσ K a
  choose Cu2 hCu2 hu2 using exists_integralJetNormSq_le_mul_inner hσ K a
  choose Cv1 hCv1 hv1 using exists_jetNormSq_le_mul_inner_add_four hC hκ' hσ' K a
  choose Cv2 hCv2 hv2 using exists_integralJetNormSq_le_mul_inner hσ' K a
  have ht0 : ∀ i, 0 ≤ Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i := fun i =>
    add_nonneg (mul_nonneg (hCu1 i) (hCv2 _)) (mul_nonneg (hCv1 _) (hCu2 i))
  have hterm : ∀ i ∈ Finset.range (j + 1), Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i ≤
      ∑ i ∈ Finset.range (j + 1), (Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i) := fun i hi =>
    Finset.single_le_sum (f := fun i => Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i)
      (fun i _ => ht0 i) hi
  refine ⟨∑ i ∈ Finset.range (j + 1), (Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i),
    Finset.sum_nonneg fun i _ => ht0 i, fun u v i hi => ?_⟩
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hP := mul_nonneg (innerProductScale_inner_self_nonneg σ m u) (innerProductScale_inner_self_nonneg σ' j v)
  have hcu : ContinuousOn (jetNormSq i (u.1 a)) (K.compactPiece a) :=
    continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) i (smoothSections_contDiffOn u a)
  have hcv : ContinuousOn (jetNormSq (j - i) (v.1 a)) (K.compactPiece a) :=
    continuousOn_jetNormSq hJ (K.isCompact a) hU (K.subset_chartTarget a) (j - i) (smoothSections_contDiffOn v a)
  by_cases h4 : i + 4 ≤ m
  · have hp : ∀ x ∈ K.compactPiece a, jetNormSq i (u.1 a) x ≤ Cu1 i * σ.innerForm m u u := fun x hx =>
      (hu1 i u x hx).trans (mul_le_mul_of_nonneg_left (innerProductScale_inner_self_mono σ h4 u) (hCu1 i))
    calc ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x
        ≤ (Cu1 i * σ.innerForm m u u) * ∫ x in K.compactPiece a, jetNormSq (j - i) (v.1 a) x :=
          setIntegral_mul_le_mul_setIntegral_of_le (K.isCompact a) hcv (jetNormSq_nonneg _ _) (jetNormSq_nonneg _ _) hp
      _ ≤ (Cu1 i * σ.innerForm m u u) * (Cv2 (j - i) * σ'.innerForm j v v) :=
          mul_le_mul_of_nonneg_left ((hv2 (j - i) v).trans (mul_le_mul_of_nonneg_left
            (innerProductScale_inner_self_mono σ' (Nat.sub_le j i) v) (hCv2 _))) (mul_nonneg (hCu1 i) (innerProductScale_inner_self_nonneg σ m u))
      _ = (Cu1 i * Cv2 (j - i)) * (σ.innerForm m u u * σ'.innerForm j v v) := by ring
      _ ≤ (Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i) * (σ.innerForm m u u * σ'.innerForm j v v) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (hCv1 _) (hCu2 i))) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right (hterm i hi) hP
  · have h4' : j - i + 4 ≤ j := by omega
    have hp : ∀ x ∈ K.compactPiece a, jetNormSq (j - i) (v.1 a) x ≤ Cv1 (j - i) * σ'.innerForm j v v := fun x hx =>
      (hv1 (j - i) v x hx).trans (mul_le_mul_of_nonneg_left (innerProductScale_inner_self_mono σ' h4' v) (hCv1 _))
    calc ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x * jetNormSq (j - i) (v.1 a) x
        = ∫ x in K.compactPiece a, jetNormSq (j - i) (v.1 a) x * jetNormSq i (u.1 a) x := by
          congr 1; funext x; ring
      _ ≤ (Cv1 (j - i) * σ'.innerForm j v v) * ∫ x in K.compactPiece a, jetNormSq i (u.1 a) x :=
          setIntegral_mul_le_mul_setIntegral_of_le (K.isCompact a) hcu (jetNormSq_nonneg _ _) (jetNormSq_nonneg _ _) hp
      _ ≤ (Cv1 (j - i) * σ'.innerForm j v v) * (Cu2 i * σ.innerForm m u u) :=
          mul_le_mul_of_nonneg_left ((hu2 i u).trans (mul_le_mul_of_nonneg_left
            (innerProductScale_inner_self_mono σ (hij.trans hj) u) (hCu2 i))) (mul_nonneg (hCv1 _) (innerProductScale_inner_self_nonneg σ' j v))
      _ = (Cv1 (j - i) * Cu2 i) * (σ.innerForm m u u * σ'.innerForm j v v) := by ring
      _ ≤ (Cu1 i * Cv2 (j - i) + Cv1 (j - i) * Cu2 i) * (σ.innerForm m u u * σ'.innerForm j v v) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg (hCu1 i) (hCv2 _))) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right (hterm i hi) hP

end
end SectionAndBilinearPaths
end MonopoleEquations
