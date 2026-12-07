import MonopoleEquations.WeightedAnalysis.BilinearFamilyWeightedNorm
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
open WeightedPuncturedPlane

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}

theorem scaledJetNormSq_mul_le_weightedNorm (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ K, 0 ≤ K ∧ ∀ (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ'), ∀ z ∈ originComplement, ∀ i ∈ Finset.range (j + 1),
      slowWeight z ^ (2 * (j : ℝ)) * (slowWeight z ^ (2 * (7 : ℝ)) * (scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z)) / lengthScale z ^ 2 ≤
        K * (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) := by
  choose Cu hCu using fun i => (hL W i).2 7
  choose Cv hCv using fun i => (hL W' i).2 (j : ℝ)
  set K := ∑ i ∈ Finset.range (j + 1), (|Cu i| + |Cv (j - i)|) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨K, hK0, fun u v z hz i hi => ?_⟩
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hKi : |Cu i| + |Cv (j - i)| ≤ K :=
    Finset.single_le_sum (f := fun i => |Cu i| + |Cv (j - i)|) (fun i _ => by positivity) hi
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := weightedNormSq_nonneg hW (m : ℝ) m u.1
  have hb := weightedNormSq_nonneg hW (j : ℝ) j v.1
  have hx := weightedNormIntegrand_nonneg hW (j : ℝ) j v.1 z
  have hy := weightedNormIntegrand_nonneg hW (m : ℝ) m u.1 z
  have hu0 := scaledJetNormSq_nonneg i u.1 z
  have hv0 := scaledJetNormSq_nonneg (j - i) v.1 z
  have hr14 := slowWeight_rpow_nonneg hW z (2 * (7 : ℝ))
  have hr2j := slowWeight_rpow_nonneg hW z (2 * (j : ℝ))
  have hl2 : 0 < lengthScale z ^ 2 := by have := lengthScale_pos z; positivity
  have hS : 0 ≤ weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKi hS)
  by_cases h4 : i + 4 ≤ m
  · have e1 := hCu i u.1 (contDiffOn_coe_puncturedPlane u) (integrable_weightedNormIntegrand_coe hT u 7 (i + 4)) z hz
    have e2 : weightedNormSq 7 (i + 4) u.1 ≤ weightedNormSq m m u.1 := weightedNormSq_mono hW hm' h4 u.1 (integrable_weightedNormIntegrand_coe hT u m m)
    have e3 : slowWeight z ^ (2 * (7 : ℝ)) * scaledJetNormSq i u.1 z ≤ |Cu i| * weightedNormSq m m u.1 :=
      e1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (weightedNormSq_nonneg hW _ _ _)).trans
        (mul_le_mul_of_nonneg_left e2 (abs_nonneg _)))
    have e4 : weightedNormIntegrand j (j - i) v.1 z ≤ weightedNormIntegrand j j v.1 z := weightedNormIntegrand_mono hW le_rfl (Nat.sub_le j i) v.1 z
    unfold weightedNormIntegrand at e4
    calc slowWeight z ^ (2 * (j : ℝ)) * (slowWeight z ^ (2 * (7 : ℝ)) * (scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z)) / lengthScale z ^ 2
        = (slowWeight z ^ (2 * (7 : ℝ)) * scaledJetNormSq i u.1 z) *
            (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) v.1 z / lengthScale z ^ 2) := by ring
      _ ≤ (|Cu i| * weightedNormSq m m u.1) * weightedNormIntegrand j j v.1 z :=
          mul_le_mul e3 e4 (by positivity) (by positivity)
      _ ≤ (|Cu i| + |Cv (j - i)|) * (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) := by
          nlinarith [abs_nonneg (Cu i), abs_nonneg (Cv (j - i)), mul_nonneg ha hx, mul_nonneg hb hy]
  · have h4' : j - i + 4 ≤ j := by omega
    have e1 := hCv (j - i) v.1 (contDiffOn_coe_puncturedPlane v) (integrable_weightedNormIntegrand_coe hT v j (j - i + 4)) z hz
    have e2 : weightedNormSq j (j - i + 4) v.1 ≤ weightedNormSq j j v.1 := weightedNormSq_mono hW le_rfl h4' v.1 (integrable_weightedNormIntegrand_coe hT v j j)
    have e3 : slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) v.1 z ≤ |Cv (j - i)| * weightedNormSq j j v.1 :=
      e1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (weightedNormSq_nonneg hW _ _ _)).trans
        (mul_le_mul_of_nonneg_left e2 (abs_nonneg _)))
    have e4 : weightedNormIntegrand 7 i u.1 z ≤ weightedNormIntegrand m m u.1 z := weightedNormIntegrand_mono hW hm' (hij.trans hj) u.1 z
    unfold weightedNormIntegrand at e4
    calc slowWeight z ^ (2 * (j : ℝ)) * (slowWeight z ^ (2 * (7 : ℝ)) * (scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z)) / lengthScale z ^ 2
        = (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) v.1 z) *
            (slowWeight z ^ (2 * (7 : ℝ)) * scaledJetNormSq i u.1 z / lengthScale z ^ 2) := by ring
      _ ≤ (|Cv (j - i)| * weightedNormSq j j v.1) * weightedNormIntegrand m m u.1 z :=
          mul_le_mul e3 e4 (by positivity) (by positivity)
      _ ≤ (|Cu i| + |Cv (j - i)|) * (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) := by
          nlinarith [abs_nonneg (Cu i), abs_nonneg (Cv (j - i)), mul_nonneg ha hx, mul_nonneg hb hy]

end

end SmoothFamilyBilinearOperator
end MonopoleEquations
