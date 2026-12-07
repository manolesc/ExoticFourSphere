import MonopoleEquations.WeightedAnalysis.BilinearFamilyJointSmoothness
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_mono (f : ℂ → A) (z : ℂ) {k k' : ℕ} (h : k ≤ k') : scaledJetNormSq k f z ≤ scaledJetNormSq k' f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => sq_nonneg _)

theorem one_le_slowWeight (hW : ScaleFunctionsProperties) (z : ℂ) : 1 ≤ slowWeight z := (hW.2.2.1 z).2.2.1

theorem slowWeight_rpow_le_rpow_of_le (hW : ScaleFunctionsProperties) (z : ℂ) {a b : ℝ} (h : a ≤ b) : slowWeight z ^ a ≤ slowWeight z ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_slowWeight hW z) h

theorem slowWeight_rpow_nonneg (hW : ScaleFunctionsProperties) (z : ℂ) (a : ℝ) : 0 ≤ slowWeight z ^ a :=
  Real.rpow_nonneg (by linarith [one_le_slowWeight hW z]) _

theorem weightedNormIntegrand_nonneg (hW : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z :=
  div_nonneg (mul_nonneg (slowWeight_rpow_nonneg hW z _) (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _)

theorem weightedNormIntegrand_mono (hW : ScaleFunctionsProperties) {p p' : ℝ} {k k' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (f : ℂ → A) (z : ℂ) :
    weightedNormIntegrand p k f z ≤ weightedNormIntegrand p' k' f z := by
  unfold weightedNormIntegrand
  exact div_le_div_of_nonneg_right (mul_le_mul (slowWeight_rpow_le_rpow_of_le hW z (by linarith)) (scaledJetNormSq_mono f z hk)
    (scaledJetNormSq_nonneg _ _ _) (slowWeight_rpow_nonneg hW z _)) (sq_nonneg _)

theorem weightedNormSq_mono (hW : ScaleFunctionsProperties) {p p' : ℝ} {k k' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (f : ℂ → A)
    (hi : Integrable (weightedNormIntegrand p' k' f)) : weightedNormSq p k f ≤ weightedNormSq p' k' f :=
  integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW p k f z) hi
    (Eventually.of_forall fun z => weightedNormIntegrand_mono hW hp hk f z)

theorem weightedNormSq_nonneg (hW : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) : 0 ≤ weightedNormSq p k f :=
  integral_nonneg fun z => weightedNormIntegrand_nonneg hW p k f z
end

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  rw [ae_iff]
  exact measure_mono_null (fun z hz => by simpa [originComplement] using hz) (measure_singleton (0 : ℂ))

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W}

theorem isRapidlyDecaying_coe (u : rapidEquivariantSubmodule σ) : IsRapidlyDecaying u.1 :=
  (show IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = σ (u.1 (-z)) from u.2).1
theorem contDiffOn_coe_puncturedPlane (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (isRapidlyDecaying_coe u 0).contDiffOn
theorem integrable_weightedNormIntegrand_coe (hT : ScaledDerivBoundedCalculus) (u : rapidEquivariantSubmodule σ) (q : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand q k u.1) :=
  ((hT W W W).2.2.2.1 (-q - 2) u.1 (isRapidlyDecaying_coe u (-q - 2))).2.2.2.2 q k (by linarith)
end

theorem scaledJetNormSq_bilinear_apply_le (hJ : ScaledJetCalculus) {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W''] (j : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (D : ℂ → W →L[ℝ] W' →L[ℝ] W'') (u : ℂ → W) (v : ℂ → W') (z : ℂ) (B : ℝ),
      ContDiffOn ℝ ∞ D originComplement → ContDiffOn ℝ ∞ u originComplement → ContDiffOn ℝ ∞ v originComplement → z ∈ originComplement → scaledJetNormSq j D z ≤ B →
      scaledJetNormSq j (fun w => D w (u w) (v w)) z ≤
        K * B * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u z * scaledJetNormSq (j - i) v z := by
  have h1 := fun i => (hJ (W →L[ℝ] W' →L[ℝ] W'') W (W' →L[ℝ] W'') i).2.2.2.1
    (ContinuousLinearMap.id ℝ (W →L[ℝ] W' →L[ℝ] W''))
  choose C1 hC1 using h1
  obtain ⟨C2, hC2⟩ := (hJ (W' →L[ℝ] W'') W' W'' j).2.2.2.1 (ContinuousLinearMap.id ℝ (W' →L[ℝ] W''))
  set A := ∑ i ∈ Finset.range (j + 1), |C1 i| * ((i : ℝ) + 1) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hAi : ∀ i ∈ Finset.range (j + 1), |C1 i| * ((i : ℝ) + 1) ≤ A := fun i hi =>
    Finset.single_le_sum (f := fun i => |C1 i| * ((i : ℝ) + 1)) (fun i _ => by positivity) hi
  refine ⟨|C2| * A, by positivity, fun D u v z B hD hu hv hz hB => ?_⟩
  have hB0 : 0 ≤ B := (scaledJetNormSq_nonneg j D z).trans hB
  have hg : ContDiffOn ℝ ∞ (fun w => D w (u w)) originComplement := hD.clm_apply hu
  have hg1 : ∀ i ∈ Finset.range (j + 1),
      scaledJetNormSq i (fun w => D w (u w)) z ≤ |C1 i| * ((i : ℝ) + 1) * B * scaledJetNormSq i u z := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hs0 : 0 ≤ ∑ a ∈ Finset.range (i + 1), scaledJetNormSq a D z * scaledJetNormSq (i - a) u z :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
    calc scaledJetNormSq i (fun w => D w (u w)) z
        ≤ C1 i * ∑ a ∈ Finset.range (i + 1), scaledJetNormSq a D z * scaledJetNormSq (i - a) u z := hC1 i D u hD hu z hz
      _ ≤ |C1 i| * ∑ a ∈ Finset.range (i + 1), scaledJetNormSq a D z * scaledJetNormSq (i - a) u z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |C1 i| * ∑ a ∈ Finset.range (i + 1), B * scaledJetNormSq i u z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (abs_nonneg _)
          have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          exact mul_le_mul ((scaledJetNormSq_mono D z (ha'.trans hij)).trans hB) (scaledJetNormSq_mono u z (Nat.sub_le i a))
            (scaledJetNormSq_nonneg _ _ _) hB0
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i (fun w => D w (u w)) z * scaledJetNormSq (j - i) v z :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc scaledJetNormSq j (fun w => D w (u w) (v w)) z
      ≤ C2 * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i (fun w => D w (u w)) z * scaledJetNormSq (j - i) v z :=
        hC2 _ v hg hv z hz
    _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i (fun w => D w (u w)) z * scaledJetNormSq (j - i) v z :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hs0
    _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1), A * B * (scaledJetNormSq i u z * scaledJetNormSq (j - i) v z) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (abs_nonneg _)
        calc scaledJetNormSq i (fun w => D w (u w)) z * scaledJetNormSq (j - i) v z
            ≤ (|C1 i| * ((i : ℝ) + 1) * B * scaledJetNormSq i u z) * scaledJetNormSq (j - i) v z :=
              mul_le_mul_of_nonneg_right (hg1 i hi) (scaledJetNormSq_nonneg _ _ _)
          _ = (|C1 i| * ((i : ℝ) + 1)) * B * (scaledJetNormSq i u z * scaledJetNormSq (j - i) v z) := by ring
          _ ≤ A * B * (scaledJetNormSq i u z * scaledJetNormSq (j - i) v z) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAi i hi) hB0)
                (mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
    _ = _ := by rw [← Finset.mul_sum]; ring

end SmoothFamilyBilinearOperator
end MonopoleEquations
