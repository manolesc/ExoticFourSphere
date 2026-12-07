import MonopoleEquations.WeightedAnalysis.TimeLinearizationErrorNormBounds
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem scaledJetNormSq_mono {i k : ℕ} (h : i ≤ k) (f : ℂ → A) (z : ℂ) : scaledJetNormSq i f z ≤ scaledJetNormSq k f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
theorem sq_lengthScale_pow_mul_norm_iteratedFDeriv_le {j k : ℕ} (hj : j ≤ k) (f : ℂ → A) (z : ℂ) :
    (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ scaledJetNormSq k f z :=
  Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
theorem scaledJetNormSq_congr {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (k : ℕ) : scaledJetNormSq k f z = scaledJetNormSq k g z := by
  unfold scaledJetNormSq; refine Finset.sum_congr rfl fun j _ => ?_; rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
end

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}

theorem contDiffOn_coe (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (u.2.1 0).contDiffOn

theorem exists_inner_apply_le_of_scaledJetNormSq_le (hG : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')}
    (hs : IsStandardScale s) (hs' : IsStandardScale s') (k d : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (R : ℂ → W →L[ℝ] W') (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ ∞ R originComplement → RepresentsMultiplication K R → (∀ z ∈ originComplement, scaledJetNormSq k R z ≤ M * slowWeight z ^ (2 * (d : ℝ))) →
      ∀ u, s'.innerForm k (K u) (K u) ≤ C * M * s.innerForm (k + d) u u := by
  obtain ⟨C1, hC1, hc1⟩ := hs'.exists_inner_self_comparable_weightedNormSq k
  obtain ⟨C2, hC2, hc2⟩ := hs.exists_inner_self_comparable_weightedNormSq (k + d)
  obtain ⟨CL, hCL⟩ := (hJ (W →L[ℝ] W') W W' k).2.2.2.1 (ContinuousLinearMap.id ℝ (W →L[ℝ] W'))
  set D := max CL 0 * ((k : ℝ) + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C1 * D * C2, by positivity, fun K R M hM hR hK hRM u => ?_⟩
  have hrho : ∀ z, 0 < slowWeight z := fun z => lt_of_lt_of_le one_pos (hG.2.2.1 z).2.2.1
  have hu := contDiffOn_coe u
  have hpt : ∀ z ∈ originComplement, scaledJetNormSq k (K u).1 z ≤ D * M * (slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) u.1 z) := by
    intro z hz
    have he : (K u).1 =ᶠ[𝓝 z] fun w => ContinuousLinearMap.id ℝ (W →L[ℝ] W') (R w) (u.1 w) := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      exact hK u w hw
    rw [scaledJetNormSq_congr he]
    refine (hCL R u.1 hR hu z hz).trans ?_
    have hS : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i R z * scaledJetNormSq (k - i) u.1 z ≤
        ∑ i ∈ Finset.range (k + 1), M * slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) u.1 z :=
      Finset.sum_le_sum fun i hi => mul_le_mul
        ((scaledJetNormSq_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) R z).trans (hRM z hz))
        (scaledJetNormSq_mono (by omega) u.1 z) (scaledJetNormSq_nonneg _ _ _) (by have := hrho z; positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i R z * scaledJetNormSq (k - i) u.1 z :=
      Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
    calc CL * _ ≤ max CL 0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i R z * scaledJetNormSq (k - i) u.1 z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ max CL 0 * (((k + 1 : ℕ) : ℝ) * (M * slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) u.1 z)) :=
          mul_le_mul_of_nonneg_left hS (le_max_right _ _)
      _ = _ := by rw [hD]; push_cast; ring
  have hwd : ∀ z ∈ originComplement, weightedNormIntegrand k k (K u).1 z ≤ D * M * weightedNormIntegrand (↑(k + d)) (k + d) u.1 z := by
    intro z hz
    have hr := hrho z
    have hl : 0 ≤ lengthScale z ^ 2 := sq_nonneg _
    unfold weightedNormIntegrand
    have e : slowWeight z ^ (2 * ((k + d : ℕ) : ℝ)) = slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ (2 * (d : ℝ)) := by
      rw [← Real.rpow_add hr]; push_cast; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_left (hpt z hz) (Real.rpow_nonneg hr.le (2 * (k : ℝ)))
    calc _ ≤ slowWeight z ^ (2 * (k : ℝ)) * (D * M * (slowWeight z ^ (2 * (d : ℝ)) * scaledJetNormSq (k + d) u.1 z)) /
          lengthScale z ^ 2 := div_le_div_of_nonneg_right this hl
      _ = _ := by ring
  have hint : Integrable (weightedNormIntegrand (↑(k + d)) (k + d) u.1) :=
    ((hT W W W).2.2.2.1 _ u.1 (u.2.1 (-2 - ((k + d : ℕ) : ℝ)))).2.2.2.2 _ _ (by linarith)
  have hwn : weightedNormSq k k (K u).1 ≤ D * M * weightedNormSq (↑(k + d)) (k + d) u.1 := by
    unfold weightedNormSq
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hint.const_mul _) ?_
    · have := hrho z
      show 0 ≤ weightedNormIntegrand _ _ _ z
      unfold weightedNormIntegrand
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg this.le _) (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _)
    · filter_upwards [ae_mem_puncturedPlane] with z hz using hwd z hz
  calc s'.innerForm k (K u) (K u) ≤ C1 * weightedNormSq k k (K u).1 := (hc1 (K u)).1
    _ ≤ C1 * (D * M * (C2 * s.innerForm (k + d) u u)) := mul_le_mul_of_nonneg_left
        (hwn.trans (mul_le_mul_of_nonneg_left (hc2 u).2 (by positivity))) hC1.le
    _ = C1 * D * C2 * M * s.innerForm (k + d) u u := by ring

theorem norm_continuousExtension_le_sqrt (hE : ContinuousExtensionProperties) {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {C M : ℝ}
    (hCM : 0 ≤ C * M) {K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {j k : ℕ}
    (h : ∀ u, s'.innerForm k (K u) (K u) ≤ C * M * s.innerForm j u u) : ‖s.continuousExtension s' j k K‖ ≤ √(C * M) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnorm, -⟩ := hE (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ') s' j k
  refine hnorm K _ (Real.sqrt_nonneg _) fun u => ?_
  unfold InnerProductScale.levelNorm
  rw [← Real.sqrt_mul hCM]
  exact Real.sqrt_le_sqrt (h u)
end

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
