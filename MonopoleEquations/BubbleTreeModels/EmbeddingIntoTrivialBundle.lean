import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.ChartDeterminantStabilization

section
variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

theorem det_eq_det_mul_det_of_lowerTriangular (D : (M × N) →L[ℝ] (M × N)) (A : M →L[ℝ] M) (B : N →L[ℝ] N)
    (h1 : ∀ a b, (D (a, b)).1 = A a) (h2 : ∀ b, (D (0, b)).2 = B b) : D.det = A.det * B.det := by
  let b1 := Module.finBasis ℝ M
  let b2 := Module.finBasis ℝ N
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (b1.prod b2), ← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b2,
    ← Matrix.det_fromBlocks_zero₁₂ _ (Matrix.toBlocks₂₁
      (LinearMap.toMatrix (b1.prod b2) (b1.prod b2) (D : (M × N) →ₗ[ℝ] (M × N))))]
  congr 1
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, h1, h2, Matrix.toBlocks₂₁]

theorem det_eq_det_mul_det_of_upperTriangular (D : (M × N) →L[ℝ] (M × N)) (A : M →L[ℝ] M) (B : N →L[ℝ] N)
    (h1 : ∀ a b, (D (a, b)).2 = B b) (h2 : ∀ a, (D (a, 0)).1 = A a) : D.det = A.det * B.det := by
  let b1 := Module.finBasis ℝ M
  let b2 := Module.finBasis ℝ N
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (b1.prod b2), ← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b2,
    ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.toBlocks₁₂
      (LinearMap.toMatrix (b1.prod b2) (b1.prod b2) (D : (M × N) →ₗ[ℝ] (M × N))))]
  congr 1
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, h1, h2, Matrix.toBlocks₁₂]

theorem det_one_add_comp_comm (A : M →L[ℝ] N) (B : N →L[ℝ] M) :
    (1 + A ∘L B).det = (1 + B ∘L A).det := by
  let b1 := Module.finBasis ℝ M
  let b2 := Module.finBasis ℝ N
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b2]
  have := Matrix.det_one_add_mul_comm (LinearMap.toMatrix b1 b2 (A : M →ₗ[ℝ] N))
    (LinearMap.toMatrix b2 b1 (B : N →ₗ[ℝ] M))
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_one b1,
    ← LinearMap.toMatrix_one b2, ← map_add, ← map_add] at this
  exact this

theorem det_conj (e : M ≃L[ℝ] N) (D : M →L[ℝ] M) :
    ((e : M →L[ℝ] N) ∘L D ∘L (e.symm : N →L[ℝ] M)).det = D.det :=
  LinearMap.det_conj (D : M →ₗ[ℝ] M) e.toLinearEquiv

theorem det_comp (A B : M →L[ℝ] M) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp (A : M →ₗ[ℝ] M) (B : M →ₗ[ℝ] M)

theorem det_block_embedding_eq (J : M →L[ℝ] N) (Q : N →L[ℝ] M) (h : ∀ v, Q (J v) = v) (A : M →L[ℝ] M)
    (D : (M × N) →L[ℝ] (M × N)) (hD : ∀ a b, D (a, b) = (-Q b, b - J (Q b) + J (A a))) :
    D.det = A.det := by
  let S1 : (M × N) →L[ℝ] (M × N) :=
    (ContinuousLinearMap.fst ℝ M N - Q ∘L ContinuousLinearMap.snd ℝ M N).prod
      (ContinuousLinearMap.snd ℝ M N)
  let S2 : (M × N) →L[ℝ] (M × N) :=
    (ContinuousLinearMap.fst ℝ M N).prod
      (J ∘L ContinuousLinearMap.fst ℝ M N + ContinuousLinearMap.snd ℝ M N)
  have h1 : S1.det = 1 := by
    rw [det_eq_det_mul_det_of_upperTriangular S1 1 1 (by simp [S1]) (by simp [S1])]; simp [ContinuousLinearMap.det]
  have h2 : S2.det = 1 := by
    rw [det_eq_det_mul_det_of_lowerTriangular S2 1 1 (by simp [S2]) (by simp [S2])]; simp [ContinuousLinearMap.det]
  have h3 : (A.prodMap (1 : N →L[ℝ] N)).det = A.det := by
    rw [det_eq_det_mul_det_of_lowerTriangular _ A 1 (by simp) (by simp)]; simp [ContinuousLinearMap.det]
  have : D = S1 ∘L S2 ∘L S1 ∘L A.prodMap (1 : N →L[ℝ] N) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    rw [hD]
    simp [S1, S2, h]
    abel
  rw [this, det_comp, det_comp, det_comp, h1, h2, h3]; ring
end

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

structure EmbeddingIntoTrivial (K : FibredBundleSection r Y) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] where
  region : Set Y
  isOpen : IsOpen region
  embedding : K.chartIndexType → Y → (StandardInnerSpace r →L[ℝ] G)
  leftInverse : K.chartIndexType → Y → (G →L[ℝ] StandardInnerSpace r)
  leftInverse_embedding : ∀ i, ∀ y ∈ (K.chart i).source, y ∈ region → ∀ v, leftInverse i y (embedding i y v) = v
  embedding_transition : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, ∀ v, embedding i y v = embedding j y (K.transition j i y v)
  leftInverse_transition : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, ∀ g, leftInverse i y g = K.transition i j y (leftInverse j y g)
  contDiffOn_embedding : ∀ i, ContDiffOn ℝ ∞ (fun x => embedding i ((K.chart i).symm x)) (K.chart i).target
  contDiffOn_leftInverse_chart : ∀ i, ContDiffOn ℝ ∞ (fun x => leftInverse i ((K.chart i).symm x)) ((K.chart i).target ∩ (K.chart i).symm ⁻¹' region)

theorem contDiffOn_transition_comp_chart_symm (K : FibredBundleSection r Y) (i j : K.chartIndexType) : ContDiffOn ℝ ∞ (fun x => K.transition i j ((K.chart i).symm x))
    ((K.chart i).target ∩ (K.chart i).symm ⁻¹' (K.chart j).source) := by
  refine ((K.contDiffOn_transition i j).comp (K.contDiffOn_chart_trans j i) ?_).congr ?_
  · rintro x ⟨h1, h2⟩
    refine ⟨(K.chart j).map_source h2, ?_⟩
    simp only [mem_preimage, Function.comp]
    rw [(K.chart j).left_inv h2]; exact (K.chart i).map_target h1
  · rintro x ⟨h1, h2⟩
    simp only [Function.comp]
    rw [(K.chart j).left_inv h2]

theorem continuous_of_isSmoothFamily (K : FibredBundleSection r Y) (χ : Y → ℝ) (h : K.IsSmoothFamily fun _ => χ) : Continuous χ := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨i, hi⟩ := K.exists_mem_chart_source y
  have h1 : ContinuousOn ((χ ∘ (K.chart i).symm) ∘ K.chart i) (K.chart i).source :=
    (h i).continuousOn.comp (K.chart i).continuousOn (K.chart i).mapsTo
  exact (h1.congr fun z hz => by simp [(K.chart i).left_inv hz]).continuousAt
    ((K.chart i).open_source.mem_nhds hi)

theorem contDiffOn_smul_comp_chart_symm (K : FibredBundleSection r Y) (χ : Y → ℝ) (h : K.IsSmoothFamily fun _ => χ) (i a : K.chartIndexType)
    (hs : tsupport χ ⊆ (K.chart a).source) (f : ℝ × StandardInnerSpace r → StandardInnerSpaceEnd r)
    (hf : ContDiffOn ℝ ∞ f ((K.chart i).target ∩ (K.chart i).symm ⁻¹' (K.chart a).source)) :
    ContDiffOn ℝ ∞ (fun x => χ ((K.chart i).symm x) • f x) (K.chart i).target := by
  intro x hx
  have hc : ContinuousAt (K.chart i).symm x := (K.chart i).continuousAt_symm hx
  by_cases hy : (K.chart i).symm x ∈ tsupport χ
  · refine (h i x hx).smul (ContDiffAt.contDiffWithinAt (hf.contDiffAt ?_))
    exact inter_mem ((K.chart i).open_target.mem_nhds hx) (hc ((K.chart a).open_source.mem_nhds (hs hy)))
  · refine ContDiffAt.contDiffWithinAt ((contDiffAt_const (c := (0 : StandardInnerSpaceEnd r))).congr_of_eventuallyEq ?_)
    filter_upwards [hc ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

theorem exists_embeddingIntoTrivial_of_isCompact [T2Space Y] (hB : ChartIndependentSignAndContinuity) (hP : ExistsSmoothPartitionOfUnity) (K : FibredBundleSection r Y) (C : Set Y)
    (hC : IsCompact C) : ∃ (n : ℕ) (S : EmbeddingIntoTrivial K (Fin n → StandardInnerSpace r)), C ⊆ S.region := by
  obtain ⟨n, p, χ, h1, -, h3⟩ := hP r Y K C (fun y => (K.chart (K.chartIndexAt y)).source) hC
    (fun y _ => (K.chart _).open_source.mem_nhds (K.exists_mem_chart_source y).choose_spec)
  have hs : ∀ a y, χ a y ≠ 0 → y ∈ (K.chart (K.chartIndexAt (p a))).source := fun a y h =>
    (h1 a).2.2.1 (subset_tsupport _ h)
  have hk := (hB r Y K).2.2.1
  have coc : ∀ i j l y, y ∈ (K.chart i).source → y ∈ (K.chart j).source → y ∈ (K.chart l).source → ∀ v,
      K.transition i j y (K.transition j l y v) = K.transition i l y v := fun i j l y a b c v => by
    rw [← K.transition_mul_transition i j l y ⟨⟨a, b⟩, c⟩]; rfl
  refine ⟨n, 
    { region := {y | ∑ a, χ a y ^ 2 ≠ 0}
      isOpen := ?_
      embedding := fun i y => ContinuousLinearMap.pi fun a => χ a y • K.transition (K.chartIndexAt (p a)) i y
      leftInverse := fun i y => (∑ a, χ a y ^ 2)⁻¹ • ∑ a, (χ a y • K.transition i (K.chartIndexAt (p a)) y) ∘L
        ContinuousLinearMap.proj a
      leftInverse_embedding := ?_, embedding_transition := ?_, leftInverse_transition := ?_, contDiffOn_embedding := ?_, contDiffOn_leftInverse_chart := ?_ }, ?_⟩
  · exact isOpen_ne_fun (continuous_finsetSum _ fun a _ =>
      (continuous_of_isSmoothFamily K _ (h1 a).2.2.2.2).pow 2) continuous_const
  · intro i y hy hO v
    have : ∀ a, χ a y • χ a y • K.transition i (K.chartIndexAt (p a)) y (K.transition (K.chartIndexAt (p a)) i y v) = χ a y ^ 2 • v := by
      intro a
      by_cases h : χ a y = 0
      · simp [h]
      · rw [coc _ _ _ y hy (hs a y h) hy, (hk i y hy).1, smul_smul, sq]; rfl
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
      map_smul, this]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hO, one_smul]
  · rintro i j y ⟨hi, hj⟩ v
    funext a
    by_cases h : χ a y = 0
    · simp [h]
    · simp [coc _ _ _ y (hs a y h) hj hi]
  · rintro i j y ⟨hi, hj⟩ g
    simp only [smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : χ a y = 0
    · simp [h]
    · rw [coc _ _ _ y hi hj (hs a y h)]
  · intro i
    rw [contDiffOn_clm_apply]
    intro v
    rw [contDiffOn_pi]
    intro a
    exact (contDiffOn_smul_comp_chart_symm K _ (h1 a).2.2.2.2 i _ (h1 a).2.2.1 _ (K.contDiffOn_transition _ i)).clm_apply contDiffOn_const
  · intro i
    have a1 : ContDiffOn ℝ ∞ (fun x => ∑ a, χ a ((K.chart i).symm x) ^ 2)
        ((K.chart i).target ∩ (K.chart i).symm ⁻¹' {y | ∑ a, χ a y ^ 2 ≠ 0}) :=
      ContDiffOn.sum fun a _ => (((h1 a).2.2.2.2 i).mono inter_subset_left).pow 2
    have a2 : ContDiffOn ℝ ∞ (fun x => ∑ a, (χ a ((K.chart i).symm x) •
        K.transition i (K.chartIndexAt (p a)) ((K.chart i).symm x)) ∘L
          (ContinuousLinearMap.proj a : (Fin n → StandardInnerSpace r) →L[ℝ] StandardInnerSpace r))
        ((K.chart i).target ∩ (K.chart i).symm ⁻¹' {y | ∑ a, χ a y ^ 2 ≠ 0}) :=
      ContDiffOn.sum fun a _ =>
        ((contDiffOn_smul_comp_chart_symm K _ (h1 a).2.2.2.2 i _ (h1 a).2.2.1 _ (contDiffOn_transition_comp_chart_symm K i _)).mono
          inter_subset_left).clm_comp contDiffOn_const
    exact (a1.inv fun x hx => hx.2).smul a2
  · intro y hy h0
    have := h3.self_of_nhdsSet y hy
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _] at h0
    rw [Finset.sum_eq_zero fun a ha => by simpa using h0 a ha] at this
    exact zero_ne_one this

end MonopoleEquations.ChartDeterminantStabilization
