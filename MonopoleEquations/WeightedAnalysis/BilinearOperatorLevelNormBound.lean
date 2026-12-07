import MonopoleEquations.WeightedAnalysis.BilinearFamilyJetNormBound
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

theorem scaleInner_self_nonneg {S : Type} [AddCommGroup S] [Module ℝ S] (s : InnerProductScale S) (k : ℕ) (u : S) :
    0 ≤ s.innerForm k u u := (s.inner_zero_self_nonneg u).trans (s.inner_zero_le k u)

theorem levelNorm_apply_le_of_scaledJetNormSq_le (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound)
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {s'' : InnerProductScale (rapidEquivariantSubmodule σ'')}
    (hs : IsStandardScale s) (hs' : IsStandardScale s') (hs'' : IsStandardScale s'') {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ C0, 0 ≤ C0 ∧ ∀ (R : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'') (D : ℂ → W →L[ℝ] W' →L[ℝ] W'') (c : ℝ),
      ContDiffOn ℝ ∞ D originComplement → RepresentsBilinearMultiplication R D → 0 ≤ c → (∀ z ∈ originComplement, scaledJetNormSq j D z ≤ c * slowWeight z ^ (2 * (7 : ℝ))) →
      ∀ u v, s''.levelNorm j (R u v) ≤ C0 * √c * s.levelNorm m u * s'.levelNorm j v := by
  obtain ⟨K1, hK10, hK1⟩ := scaledJetNormSq_bilinear_apply_le (W := W) (W' := W') (W'' := W'') hJ j
  obtain ⟨K2, hK20, hK2⟩ := scaledJetNormSq_mul_le_weightedNorm (σ := σ) (σ' := σ') hW hT hL hm hj
  obtain ⟨Cm, hCm0, hCm⟩ := hs.exists_inner_self_comparable_weightedNormSq m
  obtain ⟨Cj, hCj0, hCj⟩ := hs'.exists_inner_self_comparable_weightedNormSq j
  obtain ⟨Cjj, hCjj0, hCjj⟩ := hs''.exists_inner_self_comparable_weightedNormSq j
  set Kc := Cjj * (K1 * ((j : ℝ) + 1) * K2 * 2) * Cm * Cj with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨√Kc, Real.sqrt_nonneg _, fun R D c hD hR hc hDc u v => ?_⟩
  have hpt : ∀ z ∈ originComplement, weightedNormIntegrand j j (R u v).1 z ≤
      K1 * c * (((j : ℝ) + 1) * K2) * (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) := by
    intro z hz
    have heq : scaledJetNormSq j (R u v).1 z = scaledJetNormSq j (fun w => D w (u.1 w) (v.1 w)) z :=
      (hJ W'' W'' W'' j).2.1 _ _ z (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz)
        fun w hw => hR u v w hw)
    have h1 := hK1 D u.1 v.1 z (c * slowWeight z ^ (2 * (7 : ℝ))) hD (contDiffOn_coe_puncturedPlane u) (contDiffOn_coe_puncturedPlane v) hz (hDc z hz)
    have hl2 : 0 < lengthScale z ^ 2 := by have := lengthScale_pos z; positivity
    show slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq j (R u v).1 z / lengthScale z ^ 2 ≤ _
    rw [heq]
    calc slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq j (fun w => D w (u.1 w) (v.1 w)) z / lengthScale z ^ 2
        ≤ slowWeight z ^ (2 * (j : ℝ)) * (K1 * (c * slowWeight z ^ (2 * (7 : ℝ))) *
            ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z) / lengthScale z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (slowWeight_rpow_nonneg hW z _)) hl2.le
      _ = K1 * c * ∑ i ∈ Finset.range (j + 1), slowWeight z ^ (2 * (j : ℝ)) *
            (slowWeight z ^ (2 * (7 : ℝ)) * (scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z)) / lengthScale z ^ 2 := by
          simp only [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ K1 * c * ∑ i ∈ Finset.range (j + 1),
            K2 * (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hK2 u v z hz i hi) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hint : Integrable (fun z => K1 * c * (((j : ℝ) + 1) * K2) *
      (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z)) :=
    (((integrable_weightedNormIntegrand_coe hT v j j).const_mul _).add ((integrable_weightedNormIntegrand_coe hT u m m).const_mul _)).const_mul _
  have hwn : weightedNormSq j j (R u v).1 ≤ K1 * c * (((j : ℝ) + 1) * K2) * (2 * (weightedNormSq m m u.1 * weightedNormSq j j v.1)) := by
    calc weightedNormSq j j (R u v).1 ≤ ∫ z, K1 * c * (((j : ℝ) + 1) * K2) *
          (weightedNormSq m m u.1 * weightedNormIntegrand j j v.1 z + weightedNormSq j j v.1 * weightedNormIntegrand m m u.1 z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW _ _ _ z) hint
            (ae_mem_puncturedPlane.mono fun z hz => hpt z hz)
      _ = _ := by
          rw [integral_const_mul, integral_add ((integrable_weightedNormIntegrand_coe hT v j j).const_mul _)
            ((integrable_weightedNormIntegrand_coe hT u m m).const_mul _), integral_const_mul, integral_const_mul]
          unfold weightedNormSq
          ring
  have hu := (hCm u).2
  have hv := (hCj v).2
  have hw := (hCjj (R u v)).1
  have hip : s''.innerForm j (R u v) (R u v) ≤ Kc * c * (s.innerForm m u u * s'.innerForm j v v) := by
    have a0 := weightedNormSq_nonneg hW (m : ℝ) m u.1
    have b0 := weightedNormSq_nonneg hW (j : ℝ) j v.1
    have e1 : weightedNormSq m m u.1 * weightedNormSq j j v.1 ≤ (Cm * s.innerForm m u u) * (Cj * s'.innerForm j v v) :=
      mul_le_mul hu hv b0 (by positivity [scaleInner_self_nonneg s m u])
    have hc1 : 0 ≤ K1 * c * (((j : ℝ) + 1) * K2) * 2 := by positivity
    calc s''.innerForm j (R u v) (R u v) ≤ Cjj * weightedNormSq j j (R u v).1 := hw
      _ ≤ Cjj * (K1 * c * (((j : ℝ) + 1) * K2) * (2 * (weightedNormSq m m u.1 * weightedNormSq j j v.1))) :=
          mul_le_mul_of_nonneg_left hwn hCjj0.le
      _ = Cjj * (K1 * c * (((j : ℝ) + 1) * K2) * 2) * (weightedNormSq m m u.1 * weightedNormSq j j v.1) := by ring
      _ ≤ Cjj * (K1 * c * (((j : ℝ) + 1) * K2) * 2) * ((Cm * s.innerForm m u u) * (Cj * s'.innerForm j v v)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by rw [hKc]; ring
  unfold InnerProductScale.levelNorm
  calc √(s''.innerForm j (R u v) (R u v)) ≤ √(Kc * c * (s.innerForm m u u * s'.innerForm j v v)) := Real.sqrt_le_sqrt hip
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hKc0 hc), Real.sqrt_mul hKc0, Real.sqrt_mul (scaleInner_self_nonneg s m u)]
      ring
end

end SmoothFamilyBilinearOperator
end MonopoleEquations
