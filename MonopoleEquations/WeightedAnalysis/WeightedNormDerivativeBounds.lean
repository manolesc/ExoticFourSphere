import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.WeightedAnalysis.WeightedFirstOrderEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderEstimates
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_scaledJetNormSq_clm_apply_le (hJ : ScaledJetCalculus) {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) (k : ℕ) :
    ∃ CB, 0 ≤ CB ∧ ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => B w (f w)) z ≤ CB * scaledJetNormSq k f z := by
  obtain ⟨C, hC⟩ := (hJ (W →L[ℝ] W') W W' k).2.2.2.1 (ContinuousLinearMap.id ℝ (W →L[ℝ] W'))
  obtain ⟨E, hE⟩ := hB.scaledJetNormSq_le k
  refine ⟨max C 0 * ((k + 1) * max E 0), by positivity, fun f hf z hz => ?_⟩
  have h1 : scaledJetNormSq k (fun w => B w (f w)) z ≤ _ := hC B f hB.contDiffOn hf z hz
  have hEz : scaledJetNormSq k B z ≤ max E 0 := le_max_of_le_left (by simpa using hE z hz)
  have h2 : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z ≤
      ∑ _i ∈ Finset.range (k + 1), max E 0 * scaledJetNormSq k f z := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul ((scaledJetNormSq_mono hi' B z).trans hEz) (scaledJetNormSq_mono (Nat.sub_le k i) f z) (scaledJetNormSq_nonneg _ _ _)
      (le_max_right _ _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc scaledJetNormSq k (fun w => B w (f w)) z ≤ max C 0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i B z * scaledJetNormSq (k - i) f z :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)
    _ ≤ max C 0 * (((k : ℝ) + 1) * (max E 0 * scaledJetNormSq k f z)) := by
        push_cast at h2
        exact mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = _ := by ring

theorem firstOrderOperator_zero_eq_sub (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) :
    firstOrderOperator γ 0 f = firstOrderOperator γ B f + (-1 : ℝ) • (fun w => B w (f w)) := by
  funext w; simp [firstOrderOperator]

theorem exists_scaledJetNormSq_firstOrderOperator_zero_le (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'}
    (hB : IsScaledDerivBounded 0 B) (k : ℕ) : ∃ CB, 0 ≤ CB ∧ ∀ f : ℂ → W, IsRapidlyDecaying f → ∀ z ∈ originComplement,
      scaledJetNormSq k (firstOrderOperator γ 0 f) z ≤ 2 * scaledJetNormSq k (firstOrderOperator γ B f) z + 2 * CB * scaledJetNormSq k f z := by
  obtain ⟨CB, hCB0, hCB⟩ := exists_scaledJetNormSq_clm_apply_le hJ hB k
  refine ⟨CB, hCB0, fun f hf z hz => ?_⟩
  have hs : ContDiffOn ℝ ∞ (fun w => B w (f w)) originComplement := hB.contDiffOn.clm_apply (contDiffOn_of_isRapidlyDecaying hf)
  rw [firstOrderOperator_zero_eq_sub γ B f]
  have hs' : ContDiffOn ℝ ∞ ((-1 : ℝ) • fun w => B w (f w)) originComplement := hs.const_smul (-1 : ℝ)
  have h1 := scaledJetNormSq_add_le (contDiffOn_of_isRapidlyDecaying (isRapidlyDecaying_firstOrderOperator hT γ hB hf)) hs' k hz
  rw [scaledJetNormSq_smul hs (-1) k hz] at h1
  have h2 := hCB f (contDiffOn_of_isRapidlyDecaying hf) z hz
  nlinarith

theorem weightedNormIntegrand_le_of_scaledJetNormSq_le {p : ℝ} {k : ℕ} (hW : ScaleFunctionsProperties) {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
    {f : ℂ → A} {g : ℂ → A'} {h : ℂ → A''} {a b : ℝ} {z : ℂ}
    (hz : scaledJetNormSq k f z ≤ a * scaledJetNormSq k g z + b * scaledJetNormSq k h z) :
    weightedNormIntegrand p k f z ≤ a * weightedNormIntegrand p k g z + b * weightedNormIntegrand p k h z := by
  have hq : 0 ≤ slowWeight z ^ (2 * p) / lengthScale z ^ 2 :=
    div_nonneg (Real.rpow_nonneg (slowWeight_pos hW z).le _) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left hz hq
  unfold weightedNormIntegrand
  calc _ = slowWeight z ^ (2 * p) / lengthScale z ^ 2 * scaledJetNormSq k f z := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem exists_weightedNormSq_succ_le (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hC : LocalToGlobalWeightedEstimate) (hL : ScaledInteriorEstimate)
    (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hγ : IsOrthonormalAnticommuting γ) (hB : IsScaledDerivBounded 0 B) (p : ℝ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : ℂ → W, IsRapidlyDecaying f → weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq p k f) := by
  obtain ⟨C0, hC0⟩ := hL W W' γ k hγ
  obtain ⟨C1, hC1⟩ := hC (2 * p)
  obtain ⟨CB, hCB0, hCB⟩ := exists_scaledJetNormSq_firstOrderOperator_zero_le hJ hT γ hB k
  refine ⟨max C1 0 * max C0 0 * (2 * CB + 3), by positivity, fun f hf => ?_⟩
  set D := max C0 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hf0 := isRapidlyDecaying_firstOrderOperator hT γ (IsScaledDerivBounded.zero 0) hf
  have hfB := isRapidlyDecaying_firstOrderOperator hT γ hB hf
  have hsm := contDiffOn_of_isRapidlyDecaying hf
  have hsm0 := contDiffOn_of_isRapidlyDecaying hf0
  have i0 := integrable_weightedNormIntegrand hT hf0 p k
  have iB := integrable_weightedNormIntegrand hT hfB p k
  have iF := integrable_weightedNormIntegrand hT hf p k
  have hint : Integrable (fun z => slowWeight z ^ (2 * p) * (D * (scaledJetNormSq k (firstOrderOperator γ 0 f) z + scaledJetNormSq k f z)) / lengthScale z ^ 2) := by
    refine ((i0.const_mul D).add (iF.const_mul D)).congr (Eventually.of_forall fun z => ?_)
    simp only [weightedNormIntegrand, Pi.add_apply]; ring
  have hball : ∀ z ∈ originComplement, ∫ w in ball z (lengthScale z / 16), scaledJetNormSq (k + 1) f w ≤
      ∫ w in ball z (lengthScale z / 8), D * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w) := by
    intro z hz
    rw [integral_const_mul]
    exact (hC0 f hsm z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun w => add_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)))
  have key := (hC1 (scaledJetNormSq (k + 1) f) (fun w => D * (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w))
    ((hJ W W W (k + 1)).1 f hsm).1
    (continuousOn_const.mul (((hJ W' W' W' k).1 _ hsm0).1.add ((hJ W W W k).1 f hsm).1))
    (fun z _ => ⟨scaledJetNormSq_nonneg _ _ _, mul_nonneg hD0 (add_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))⟩)
    hint hball).2
  have e1 : ∫ z, slowWeight z ^ (2 * p) * (D * (scaledJetNormSq k (firstOrderOperator γ 0 f) z + scaledJetNormSq k f z)) / lengthScale z ^ 2 =
      D * weightedNormSq p k (firstOrderOperator γ 0 f) + D * weightedNormSq p k f := by
    unfold weightedNormSq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul D) (iF.const_mul D)]
    congr 1; funext z; simp only [weightedNormIntegrand]; ring
  have key2 : weightedNormSq p (k + 1) f ≤ C1 * (D * weightedNormSq p k (firstOrderOperator γ 0 f) + D * weightedNormSq p k f) := by
    rw [← e1]; exact key
  have e2 : weightedNormSq p k (firstOrderOperator γ 0 f) ≤ 2 * weightedNormSq p k (firstOrderOperator γ B f) + 2 * CB * weightedNormSq p k f := by
    have : ∫ z, (2 * weightedNormIntegrand p k (firstOrderOperator γ B f) z + 2 * CB * weightedNormIntegrand p k f z) =
        2 * weightedNormSq p k (firstOrderOperator γ B f) + 2 * CB * weightedNormSq p k f := by
      rw [integral_add (iB.const_mul 2) (iF.const_mul (2 * CB)), integral_const_mul, integral_const_mul]
      rfl
    rw [← this]
    refine integral_mono_ae i0 ((iB.const_mul 2).add (iF.const_mul (2 * CB))) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    exact weightedNormIntegrand_le_of_scaledJetNormSq_le hW (hCB f hf z hz)
  have a0 := weightedNormSq_nonneg hW p k (firstOrderOperator γ 0 f)
  have a1 := weightedNormSq_nonneg hW p k (firstOrderOperator γ B f)
  have a2 := weightedNormSq_nonneg hW p k f
  have s1 : 0 ≤ D * weightedNormSq p k (firstOrderOperator γ 0 f) + D * weightedNormSq p k f := by positivity
  calc weightedNormSq p (k + 1) f ≤ max C1 0 * (D * weightedNormSq p k (firstOrderOperator γ 0 f) + D * weightedNormSq p k f) :=
        key2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) s1)
    _ = max C1 0 * D * (weightedNormSq p k (firstOrderOperator γ 0 f) + weightedNormSq p k f) := by ring
    _ ≤ max C1 0 * D * ((2 * CB + 3) * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq p k f)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_right _ _) hD0)
        nlinarith
    _ = _ := by ring

theorem exists_weightedNormSq_succ_le_weightedNormSq_zero (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hC : LocalToGlobalWeightedEstimate) (hL : ScaledInteriorEstimate)
    (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hγ : IsOrthonormalAnticommuting γ) (hB : IsScaledDerivBounded 0 B) (p : ℝ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : ℂ → W, IsRapidlyDecaying f → weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq p 0 f) := by
  induction k with
  | zero => exact exists_weightedNormSq_succ_le hW hJ hT hC hL γ hγ hB p 0
  | succ k ih =>
    obtain ⟨C, hC0, hK⟩ := ih
    obtain ⟨C', hC'0, hC'⟩ := exists_weightedNormSq_succ_le hW hJ hT hC hL γ hγ hB p (k + 1)
    refine ⟨C' * (1 + C), by positivity, fun f hf => ?_⟩
    have a1 := hC' f hf
    have a2 := hK f hf
    have hfB := isRapidlyDecaying_firstOrderOperator hT γ hB hf
    have a3 : weightedNormSq p k (firstOrderOperator γ B f) ≤ weightedNormSq p (k + 1) (firstOrderOperator γ B f) := weightedNormSq_mono hW (by omega) (integrable_weightedNormIntegrand hT hfB p _)
    have b0 := weightedNormSq_nonneg hW p k (firstOrderOperator γ B f)
    have b1 := weightedNormSq_nonneg hW p 0 f
    have b2 : weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p (k + 1) (firstOrderOperator γ B f) + weightedNormSq p 0 f) :=
      a2.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    calc weightedNormSq p (k + 1 + 1) f ≤ C' * (weightedNormSq p (k + 1) (firstOrderOperator γ B f) + weightedNormSq p (k + 1) f) := a1
      _ ≤ C' * (weightedNormSq p (k + 1) (firstOrderOperator γ B f) + C * (weightedNormSq p (k + 1) (firstOrderOperator γ B f) + weightedNormSq p 0 f)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC'0
      _ ≤ C' * (1 + C) * (weightedNormSq p (k + 1) (firstOrderOperator γ B f) + weightedNormSq p 0 f) := by
          have : 0 ≤ C * weightedNormSq p 0 f := mul_nonneg hC0 b1
          nlinarith [mul_nonneg hC'0 b1, mul_nonneg hC'0 this]

end
end WeightedFirstOrderEstimates
end MonopoleEquations
