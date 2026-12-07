import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AnticommutingFamilyRotation

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem inner_apply_apply_eq_ite {γ : Fin 4 → (W →L[ℝ] W')} (h : IsAnticommutingSymbol γ) (z : W) (i j : Fin 4) :
    ⟪γ i z, γ j z⟫ = if i = j then ‖z‖ ^ 2 else 0 := by
  have h1 := h.inner_add_inner_swap_eq i j z z
  have h2 : ⟪γ j z, γ i z⟫ = ⟪γ i z, γ j z⟫ := real_inner_comm _ _
  rw [h2] at h1
  split_ifs at h1 ⊢ with hij
  · rw [real_inner_self_eq_norm_sq] at h1; linarith
  · linarith

theorem sq_norm_sum_smul_apply {γ : Fin 4 → (W →L[ℝ] W')} (h : IsAnticommutingSymbol γ) (c : Fin 4 → ℝ) (z : W) :
    ‖∑ i, c i • γ i z‖ ^ 2 = (∑ i, c i ^ 2) * ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_apply_apply_eq_ite h]
  simp only [Fin.sum_univ_four]
  simp
  ring

theorem sum_sq_norm_sum_smul_of_orthogonal (c : Fin 4 → Fin 4 → ℝ)
    (hc : ∀ i j, ∑ a, c a i * c a j = if i = j then 1 else 0) (w : Fin 4 → W) :
    ∑ a, ‖∑ i, c a i • w i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  have h : ∀ a, ‖∑ i, c a i • w i‖ ^ 2 = ∑ i, ∑ j, c a i * c a j * ⟪w i, w j⟫ := by
    intro a
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hc]
  simp

theorem sum_sum_smul_apply_sum_smul_of_orthogonal (c : Fin 4 → Fin 4 → ℝ)
    (hc : ∀ i j, ∑ a, c a i * c a j = if i = j then 1 else 0)
    (γ : Fin 4 → (W →L[ℝ] W')) (w : Fin 4 → W) :
    ∑ a, ∑ i, c a i • γ i (∑ j, c a j • w j) = ∑ i, γ i (w i) := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hc]
  simp

theorem sq_norm_sum_smul_le_of_orthogonal {γ : Fin 4 → (W →L[ℝ] W')} (h : IsAnticommutingSymbol γ) (c : Fin 4 → Fin 4 → ℝ)
    (hc : ∀ i j, ∑ a, c a i * c a j = if i = j then 1 else 0)
    (hr : ∀ a, ∑ i, c a i ^ 2 = 1) (w : Fin 4 → W) :
    ‖∑ i, c 0 i • w i‖ ^ 2 ≤ 4 / 5 * ∑ i, ‖w i‖ ^ 2 + 20 * ‖∑ i, γ i (w i)‖ ^ 2 := by
  set u : Fin 4 → W := fun a => ∑ i, c a i • w i with hu
  set T : Fin 4 → W' := fun a => ∑ i, c a i • γ i (u a) with hT
  have hTn : ∀ a, ‖T a‖ = ‖u a‖ := by
    intro a
    have h1 := sq_norm_sum_smul_apply h (c a) (u a)
    rw [hr a, one_mul] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hD : T 0 + T 1 + T 2 + T 3 = ∑ i, γ i (w i) := by
    rw [← sum_sum_smul_apply_sum_smul_of_orthogonal c hc γ w, Fin.sum_univ_four]
  have hS : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    rw [← sum_sq_norm_sum_smul_of_orthogonal c hc w, Fin.sum_univ_four]
  have hle : ‖u 0‖ ≤ ‖∑ i, γ i (w i)‖ + ‖u 1‖ + ‖u 2‖ + ‖u 3‖ := by
    rw [← hTn 0, ← hTn 1, ← hTn 2, ← hTn 3]
    have e : T 0 = (∑ i, γ i (w i)) - T 1 - T 2 - T 3 := by rw [← hD]; abel
    calc ‖T 0‖ = ‖(∑ i, γ i (w i)) - T 1 - T 2 - T 3‖ := by rw [← e]
      _ ≤ ‖(∑ i, γ i (w i)) - T 1 - T 2‖ + ‖T 3‖ := norm_sub_le _ _
      _ ≤ ‖(∑ i, γ i (w i)) - T 1‖ + ‖T 2‖ + ‖T 3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖∑ i, γ i (w i)‖ + ‖T 1‖ + ‖T 2‖ + ‖T 3‖ := by gcongr; exact norm_sub_le _ _
  change ‖u 0‖ ^ 2 ≤ _
  rw [← hS]
  have hd := norm_nonneg (∑ i, γ i (w i))
  have h0 := norm_nonneg (u 0)
  generalize ‖∑ i, γ i (w i)‖ = d at hle hd ⊢
  generalize ‖u 0‖ = X at hle h0 ⊢
  generalize ‖u 1‖ = p at hle ⊢
  generalize ‖u 2‖ = q at hle ⊢
  generalize ‖u 3‖ = t at hle ⊢
  have h1 : X ^ 2 ≤ (d + p + q + t) ^ 2 := pow_le_pow_left₀ h0 hle 2
  have h2 : (d + (p + q + t)) ^ 2 ≤ 4 * d ^ 2 + 4 / 3 * (p + q + t) ^ 2 := by
    nlinarith [sq_nonneg (3 * d - (p + q + t))]
  have h3 : (p + q + t) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + t ^ 2) := by
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - t), sq_nonneg (q - t)]
  have h4 : (d + p + q + t) = d + (p + q + t) := by ring
  rw [h4] at h1
  nlinarith [sq_nonneg d]

end AnticommutingFamilyRotation

open AnticommutingFamilyRotation in
theorem anticommutingSymbolRefinedBound : AnticommutingSymbolRefinedBound := by
  intro W W' _ _ _ _ γ h v w
  set A : RealFourSpace := WithLp.toLp 2 fun i => ⟪v, w i⟫ with hA
  have hAi : ∀ i, A i = ⟪v, w i⟫ := fun i => rfl
  have hN : ∑ i, ⟪v, w i⟫ ^ 2 = ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hAi]
  by_cases hA0 : A = 0
  · rw [hN, hA0, norm_zero]
    have : 0 ≤ ‖v‖ ^ 2 * (4 / 5 * ∑ i, ‖w i‖ ^ 2 + 20 * ‖∑ i, γ i (w i)‖ ^ 2) := by positivity
    simpa using this
  have hNpos : 0 < ‖A‖ := norm_pos_iff.2 hA0
  set ξ : RealFourSpace := ‖A‖⁻¹ • A with hξ
  have hξn : ‖ξ‖ = 1 := by
    rw [hξ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hNpos.ne']
  have hon : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict fun _ : Fin 4 => ξ) := by
    constructor
    · rintro ⟨i, hi⟩
      exact hξn
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 hi).trans
        (Set.mem_singleton_iff.1 hj).symm)) hij
  obtain ⟨η, hη⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hη0 : η 0 = ξ := hη 0 rfl
  have hc : ∀ i j, ∑ a, (η a) i * (η a) j = if i = j then 1 else 0 := by
    intro i j
    have := η.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at this
    simpa [PiLp.single_apply, eq_comm] using this
  have hr : ∀ a, ∑ i, (η a) i ^ 2 = 1 := by
    intro a
    have := EuclideanSpace.norm_sq_eq (η a)
    rw [η.orthonormal.1 a] at this
    simpa using this.symm
  have hk := sq_norm_sum_smul_le_of_orthogonal h (fun a i => (η a) i) hc hr w
  set x : W := ∑ i, (η 0) i • w i with hx
  have hvx : ⟪v, x⟫ = ‖A‖ := by
    rw [hx, inner_sum]
    simp only [real_inner_smul_right, hη0, hξ]
    have e : ∀ i, (‖A‖⁻¹ • A) i * ⟪v, w i⟫ = ‖A‖⁻¹ * ⟪v, w i⟫ ^ 2 := by
      intro i
      simp [hAi, pow_two, mul_assoc]
    simp_rw [e]
    rw [← Finset.mul_sum, hN]
    field_simp
  rw [hN, ← hvx]
  calc ⟪v, x⟫ ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := by
        rw [sq_le_sq]
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖v‖ * ‖x‖)]
        exact abs_real_inner_le_norm v x
    _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

instance instFactAnticommutingSymbolRefinedBound : Fact AnticommutingSymbolRefinedBound := ⟨anticommutingSymbolRefinedBound⟩

end MonopoleEquations
