import MonopoleEquations.WeightedAnalysis.RapidEquivariantFirstOrderOperator
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem isBoundedLinear_of_weightedNormSq_le {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')}
    (hs : IsStandardScale s) (hs' : IsStandardScale s') (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (j k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ u, weightedNormSq k k (P u).1 ≤ D * weightedNormSq j j u.1) : s.IsBoundedLinear s' j k P := by
  obtain ⟨C1, hC1, h1⟩ := hs'.exists_inner_self_comparable_weightedNormSq k
  obtain ⟨C2, hC2, h2⟩ := hs.exists_inner_self_comparable_weightedNormSq j
  refine ⟨√(C1 * D * C2), fun u => ?_⟩
  unfold InnerProductScale.levelNorm
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc s'.innerForm k (P u) (P u) ≤ C1 * weightedNormSq k k (P u).1 := (h1 (P u)).1
    _ ≤ C1 * (D * weightedNormSq j j u.1) := mul_le_mul_of_nonneg_left (h u) hC1.le
    _ ≤ C1 * (D * (C2 * s.innerForm j u u)) := by
        apply mul_le_mul_of_nonneg_left _ hC1.le
        exact mul_le_mul_of_nonneg_left (h2 u).2 hD
    _ = C1 * D * C2 * s.innerForm j u u := by ring

theorem exists_scaledJetNormSq_clm_apply_le [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] {p : ℝ} (B : ℂ → W →L[ℝ] W') (hB : IsScaledDerivBounded p B) (k : ℕ) :
    ∃ E, 0 ≤ E ∧ ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => B w (f w)) z ≤ E * (slowWeight z ^ (2 * p) * scaledJetNormSq k f z) := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) (W →L[ℝ] W') W W' k).2.2.2.1 (ContinuousLinearMap.id ℝ _)
  choose Cf hCf using hB.scaledJetNormSq_le
  refine ⟨|C| * ∑ i ∈ Finset.range (k + 1), |Cf i|, by positivity, fun f hf z hz => ?_⟩
  have h1 := hC B f hB.contDiffOn hf z hz
  simp only [ContinuousLinearMap.id_apply] at h1
  have hs : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z ≤
      (∑ i ∈ Finset.range (k + 1), |Cf i|) * (slowWeight z ^ (2 * p) * scaledJetNormSq k f z) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 := hCf i z hz
    have a2 : scaledJetNormSq (k - i) f z ≤ scaledJetNormSq k f z := scaledJetNormSq_mono (by omega) f z
    have a3 := scaledJetNormSq_nonneg (k - i) f z
    have a4 := scaledJetNormSq_nonneg i B z
    have a5 : 0 ≤ slowWeight z ^ (2 * p) * scaledJetNormSq k f z :=
      mul_nonneg (Real.rpow_nonneg (slowWeight_pos z).le _) (scaledJetNormSq_nonneg k f z)
    calc scaledJetNormSq i B z * scaledJetNormSq (k - i) f z ≤ (Cf i * slowWeight z ^ (2 * p)) * scaledJetNormSq k f z :=
            mul_le_mul a1 a2 a3 (a4.trans a1)
      _ = Cf i * (slowWeight z ^ (2 * p) * scaledJetNormSq k f z) := by ring
      _ ≤ |Cf i| * (slowWeight z ^ (2 * p) * scaledJetNormSq k f z) := mul_le_mul_of_nonneg_right (le_abs_self _) a5
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc scaledJetNormSq k (fun w => B w (f w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z := h1
    _ ≤ |C| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hs0
    _ ≤ |C| * ((∑ i ∈ Finset.range (k + 1), |Cf i|) * (slowWeight z ^ (2 * p) * scaledJetNormSq k f z)) :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by ring

theorem exists_weightedNormIntegrand_clm_apply_le [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] (B : ℂ → W →L[ℝ] W') (d : ℕ) (hB : IsScaledDerivBounded d B) (k : ℕ) :
    ∃ D, 0 ≤ D ∧ ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ g : ℂ → W', (∀ w ∈ originComplement, g w = B w (f w)) →
      ∀ z ∈ originComplement, weightedNormIntegrand k k g z ≤ D * weightedNormIntegrand ((k + d : ℕ) : ℝ) (k + d) f z := by
  obtain ⟨E, hE, hj⟩ := exists_scaledJetNormSq_clm_apply_le B hB k
  refine ⟨E, hE, fun f hf g hg z hz => ?_⟩
  have h1 : scaledJetNormSq k g z ≤ E * (slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) f z) := by
    rw [scaledJetNormSq_congr k hz hg]
    refine (hj f hf z hz).trans (mul_le_mul_of_nonneg_left ?_ hE)
    exact mul_le_mul_of_nonneg_left (scaledJetNormSq_mono (by omega) f z) (Real.rpow_nonneg (slowWeight_pos z).le _)
  have hr : slowWeight z ^ (2 * ((k + d : ℕ) : ℝ)) = slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ (2 * (d : ℝ)) := by
    rw [← Real.rpow_add (slowWeight_pos z)]; push_cast; ring_nf
  have hk := Real.rpow_nonneg (slowWeight_pos z).le (2 * (k : ℝ))
  unfold weightedNormIntegrand
  rw [hr]
  calc slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k g z / lengthScale z ^ 2
      ≤ slowWeight z ^ (2 * (k : ℝ)) * (E * (slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) f z)) / lengthScale z ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by have := lengthScale_pos z; positivity)]
        exact mul_le_mul_of_nonneg_left h1 hk
    _ = E * (slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) f z / lengthScale z ^ 2) := by ring

theorem isBoundedLinear_of_representsMultiplication [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (B : ℂ → W →L[ℝ] W') (d : ℕ) (hK : RepresentsMultiplication K B) (hB : IsScaledDerivBounded d B) (k : ℕ) :
    s.IsBoundedLinear s' (k + d) k K := by
  obtain ⟨D, hD, hw⟩ := exists_weightedNormIntegrand_clm_apply_le B d hB k
  exact isBoundedLinear_of_weightedNormSq_le hs hs' K (k + d) k D hD fun u =>
    weightedNormSq_le_of_forall_le (integrable_weightedNormIntegrand_of_isRapidlyDecaying (rapidEquivariantSubmodule_isRapidlyDecaying (K u)) _ _) (integrable_weightedNormIntegrand_of_isRapidlyDecaying (rapidEquivariantSubmodule_isRapidlyDecaying u) _ _)
      (hw u.1 (rapidEquivariantSubmodule_contDiffOn u) (K u).1 (hK u))

theorem isOrderZeroWithAdjoint_of_representsMultiplication [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (Ks : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ) (B : ℂ → W →L[ℝ] W') (Bs : ℂ → W' →L[ℝ] W)
    (hK : RepresentsMultiplication K B) (hKs : RepresentsMultiplication Ks Bs) (hB : IsScaledDerivBounded 0 B) (hBs : IsScaledDerivBounded 0 Bs)
    (hA : ∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z)) : InnerProductScale.IsOrderZeroWithAdjoint s s' K Ks where
  inner_apply_eq_inner_adjoint u v := by
    rw [hs'.inner_zero_eq_integral, hs.inner_zero_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with z hz
    rw [hK u z hz, hKs v z hz, hA z hz]
  bounded k := isBoundedLinear_of_representsMultiplication hs hs' K B 0 hK (by simpa using hB) k
  adjoint_bounded k := isBoundedLinear_of_representsMultiplication hs' hs Ks Bs 0 hKs (by simpa using hBs) k

end WeightedFirstOrderOperator
end MonopoleEquations
