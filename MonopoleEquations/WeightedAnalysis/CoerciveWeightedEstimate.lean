import MonopoleEquations.WeightedAnalysis.WeightedNormDerivativeBounds
import MonopoleEquations.WeightedAnalysis.ComplementCutoffWeight
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderEstimates
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isScaledDerivBounded_cutoff (hCut : CutoffProperties) (n : ℕ) : IsScaledDerivBounded 0 (exhaustionCutoff n) :=
  ⟨(hCut.1 n).1.contDiffOn, fun k => by
    obtain ⟨C, hC⟩ := hCut.2.1 k
    exact ⟨C, fun z hz => by simpa using (hC n z hz).1⟩⟩

theorem isScaledDerivBounded_one_sub_cutoff (hT : ScaledDerivBoundedCalculus) (hCut : CutoffProperties) (n : ℕ) : IsScaledDerivBounded 0 (fun z => 1 - exhaustionCutoff n z) :=
  (hT ℝ ℝ ℝ).2.2.1 0 _ _ (((hT ℝ ℝ ℝ).1 (1 : ℝ)).add ((isScaledDerivBounded_cutoff hCut n).smul (-1)))
    (fun z _ => by simp [sub_eq_add_neg])

theorem complementCutoffWeight_smul_mem_rapidEquivariantSubmodule (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hCut : CutoffProperties) {σ : W →L[ℝ] W} (n : ℕ) (p : ℝ)
    {f : ℂ → W} (hf : f ∈ rapidEquivariantSubmodule σ) : (fun z => complementCutoffWeight n p z • f z) ∈ rapidEquivariantSubmodule σ := by
  have hf' : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
  obtain ⟨hr, h0, hs⟩ := hf'
  show IsRapidlyDecaying (fun z => complementCutoffWeight n p z • f z) ∧ complementCutoffWeight n p 0 • f 0 = 0 ∧
    ∀ z, complementCutoffWeight n p z • f z = σ (complementCutoffWeight n p (-z) • f (-z))
  refine ⟨fun q => ?_, by simp [h0], fun z => ?_⟩
  · have h1 : IsScaledDerivBounded (p + (q - p)) (fun z => slowWeight z ^ p • f z) :=
      ((hT W W W).2.2.2.1 (q - p) f (hr _)).2.2.2.1 p
    have h2 := (hT ℝ W W).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 (p + (q - p)) _ _
      (isScaledDerivBounded_one_sub_cutoff hT hCut n) h1
    have e : (0 : ℝ) + (p + (q - p)) = q := by ring
    rw [e] at h2
    exact (hT W W W).2.2.1 q _ _ h2 (fun z _ => by
      show ContinuousLinearMap.lsmul ℝ ℝ (1 - exhaustionCutoff n z) (slowWeight z ^ p • f z) = complementCutoffWeight n p z • f z
      rw [ContinuousLinearMap.lsmul_apply, complementCutoffWeight, mul_smul])
  · have hm : complementCutoffWeight n p (-z) = complementCutoffWeight n p z := by
      simp only [complementCutoffWeight, ((hCut.1 n).2.2.2 z).2.2.1, (hW.2.2.1 z).2.2.2.2.2.1]
    rw [hm, map_smul, ← hs z]

theorem lt_slowWeight_of_complementCutoffWeight_smul_ne_zero (hCut : CutoffProperties) {n : ℕ} {p : ℝ} {f : ℂ → W} (h0 : f 0 = 0) {z : ℂ}
    (hz : complementCutoffWeight n p z • f z ≠ 0) : (n : ℝ) + 1 < slowWeight z := by
  rw [smul_ne_zero_iff] at hz
  obtain ⟨hm, hf⟩ := hz
  have hzO : z ∈ originComplement := by
    intro h; rw [Set.mem_singleton_iff] at h; subst h; exact hf h0
  by_contra h
  have := ((hCut.1 n).2.2.2 z).2.2.2.1 hzO (not_lt.1 h)
  apply hm; simp [complementCutoffWeight, this]

theorem exists_weightedNormSq_le_of_isCoercive (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hCut : CutoffProperties) (γ : Fin 2 → W →L[ℝ] W')
    {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) {σ : W →L[ℝ] W} (hco : IsGloballyCoercive σ γ B) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ f ∈ rapidEquivariantSubmodule σ, weightedNormSq p 0 f ≤ C * (weightedNormSq p 0 (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f) := by
  obtain ⟨R, c, hc, hcoer⟩ := hco
  obtain ⟨E, hE0, hE⟩ := exists_norm_sq_firstOrderOperator_weight_smul_le hW hCut γ B p
  refine ⟨2 / c + 2 * E ^ 2 / c + 8 * ((⌈R⌉₊ : ℝ) + 1) ^ 2, by positivity, fun f hf => ?_⟩
  set n := ⌈R⌉₊ with hn
  have hf' : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
  have hg := complementCutoffWeight_smul_mem_rapidEquivariantSubmodule hW hT hCut n p hf
  have hgr : IsRapidlyDecaying (fun z => complementCutoffWeight n p z • f z) := hg.1
  have h1 := hcoer _ hg (fun z hz => ⟨by
    have := lt_slowWeight_of_complementCutoffWeight_smul_ne_zero hCut hf'.2.1 hz
    have := Nat.le_ceil R
    linarith, Set.mem_univ z⟩)
  have iP := integrable_weightedNormIntegrand hT (isRapidlyDecaying_firstOrderOperator hT γ hB hf'.1) p 0
  have iQ := integrable_weightedNormIntegrand hT hf'.1 (p - 1) 0
  have iG := integrable_weightedNormIntegrand hT hgr 0 0
  have hl : ∀ z, 0 < lengthScale z ^ 2 := fun z => pow_pos (hW.2.2.1 z).1 2
  have h2 : weightedNormSq 0 0 (firstOrderOperator γ B fun z => complementCutoffWeight n p z • f z) ≤
      2 * weightedNormSq p 0 (firstOrderOperator γ B f) + 2 * E ^ 2 * weightedNormSq (p - 1) 0 f := by
    have e : ∫ z, (2 * weightedNormIntegrand p 0 (firstOrderOperator γ B f) z + 2 * E ^ 2 * weightedNormIntegrand (p - 1) 0 f z) =
        2 * weightedNormSq p 0 (firstOrderOperator γ B f) + 2 * E ^ 2 * weightedNormSq (p - 1) 0 f := by
      rw [integral_add (iP.const_mul 2) (iQ.const_mul (2 * E ^ 2)), integral_const_mul,
        integral_const_mul]
      rfl
    rw [← e]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW _ _ _ z)
      ((iP.const_mul 2).add (iQ.const_mul (2 * E ^ 2))) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    have h := hE n f (contDiffOn_of_isRapidlyDecaying hf'.1) z hz
    simp only [weightedNormIntegrand, scaledJetNormSq_zero, mul_zero, Real.rpow_zero, one_mul]
    calc ‖firstOrderOperator γ B (fun z => complementCutoffWeight n p z • f z) z‖ ^ 2 / lengthScale z ^ 2
        ≤ (2 * (slowWeight z ^ (2 * p) * ‖firstOrderOperator γ B f z‖ ^ 2) +
            2 * E ^ 2 * (slowWeight z ^ (2 * (p - 1)) * ‖f z‖ ^ 2)) / lengthScale z ^ 2 := by
          gcongr
      _ = _ := by ring
  have h3 : weightedNormSq p 0 f ≤ weightedNormSq 0 0 (fun z => complementCutoffWeight n p z • f z) + 8 * ((n : ℝ) + 1) ^ 2 * weightedNormSq (p - 1) 0 f := by
    have e : ∫ z, (weightedNormIntegrand 0 0 (fun z => complementCutoffWeight n p z • f z) z + 8 * ((n : ℝ) + 1) ^ 2 * weightedNormIntegrand (p - 1) 0 f z) =
        weightedNormSq 0 0 (fun z => complementCutoffWeight n p z • f z) + 8 * ((n : ℝ) + 1) ^ 2 * weightedNormSq (p - 1) 0 f := by
      rw [integral_add iG (iQ.const_mul _), integral_const_mul]
      rfl
    rw [← e]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW _ _ _ z)
      (iG.add (iQ.const_mul _)) (Eventually.of_forall fun z => ?_)
    have h := slowWeight_rpow_mul_norm_sq_le hW hCut p n f z
    simp only [weightedNormIntegrand, scaledJetNormSq_zero, mul_zero, Real.rpow_zero, one_mul]
    calc slowWeight z ^ (2 * p) * ‖f z‖ ^ 2 / lengthScale z ^ 2
        ≤ (‖complementCutoffWeight n p z • f z‖ ^ 2 + 8 * ((n : ℝ) + 1) ^ 2 * (slowWeight z ^ (2 * (p - 1)) * ‖f z‖ ^ 2)) /
            lengthScale z ^ 2 := by gcongr
      _ = _ := by ring
  have P0 := weightedNormSq_nonneg hW p 0 (firstOrderOperator γ B f)
  have Q0 := weightedNormSq_nonneg hW (p - 1) 0 f
  have hG : weightedNormSq 0 0 (fun z => complementCutoffWeight n p z • f z) ≤
      (2 * weightedNormSq p 0 (firstOrderOperator γ B f) + 2 * E ^ 2 * weightedNormSq (p - 1) 0 f) / c := by
    rw [le_div_iff₀ hc]; linarith
  have a1 : 0 ≤ 2 / c := by positivity
  have a2 : 0 ≤ 2 * E ^ 2 / c := by positivity
  have a3 : 0 ≤ 8 * ((n : ℝ) + 1) ^ 2 := by positivity
  calc weightedNormSq p 0 f ≤ (2 * weightedNormSq p 0 (firstOrderOperator γ B f) + 2 * E ^ 2 * weightedNormSq (p - 1) 0 f) / c +
        8 * ((n : ℝ) + 1) ^ 2 * weightedNormSq (p - 1) 0 f := by linarith
    _ = 2 / c * weightedNormSq p 0 (firstOrderOperator γ B f) + 2 * E ^ 2 / c * weightedNormSq (p - 1) 0 f +
        8 * ((n : ℝ) + 1) ^ 2 * weightedNormSq (p - 1) 0 f := by ring
    _ ≤ _ := by nlinarith [mul_nonneg a1 Q0, mul_nonneg a2 P0, mul_nonneg a3 P0]

theorem exists_weightedNormSq_succ_le_of_isCoercive (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hC : LocalToGlobalWeightedEstimate) (hL : ScaledInteriorEstimate) (hCut : CutoffProperties)
    (γ : Fin 2 → W →L[ℝ] W') {B : ℂ → W →L[ℝ] W'} (hγ : IsOrthonormalAnticommuting γ) (hB : IsScaledDerivBounded 0 B)
    {σ : W →L[ℝ] W} (hco : IsGloballyCoercive σ γ B) (p : ℝ) (k : ℕ) :
    ∃ C, ∀ f ∈ rapidEquivariantSubmodule σ, weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f) := by
  obtain ⟨C1, hC10, hC1⟩ := exists_weightedNormSq_succ_le_weightedNormSq_zero hW hJ hT hC hL γ hγ hB p k
  obtain ⟨C2, hC20, hC2⟩ := exists_weightedNormSq_le_of_isCoercive hW hT hCut γ hB hco p
  refine ⟨C1 * (1 + C2), fun f hf => ?_⟩
  have hr : IsRapidlyDecaying f := hf.1
  have a1 := hC1 f hr
  have a2 := hC2 f hf
  have a3 : weightedNormSq p 0 (firstOrderOperator γ B f) ≤ weightedNormSq p k (firstOrderOperator γ B f) :=
    weightedNormSq_mono hW (Nat.zero_le k) (integrable_weightedNormIntegrand hT (isRapidlyDecaying_firstOrderOperator hT γ hB hr) p k)
  have P0 := weightedNormSq_nonneg hW p k (firstOrderOperator γ B f)
  have Q0 := weightedNormSq_nonneg hW (p - 1) 0 f
  have b1 : weightedNormSq p 0 f ≤ C2 * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f) :=
    a2.trans (mul_le_mul_of_nonneg_left (by linarith) hC20)
  calc weightedNormSq p (k + 1) f ≤ C1 * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq p 0 f) := a1
    _ ≤ C1 * (weightedNormSq p k (firstOrderOperator γ B f) + C2 * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC10
    _ ≤ C1 * (1 + C2) * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f) := by
        nlinarith [mul_nonneg hC10 Q0, mul_nonneg hC10 (mul_nonneg hC20 Q0)]

end
end WeightedFirstOrderEstimates
end MonopoleEquations
