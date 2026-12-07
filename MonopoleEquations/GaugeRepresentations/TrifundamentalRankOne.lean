import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalRankOneReduction

theorem inner_eq_re_mul_add_im_mul (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]

theorem norm_sq_eq_re_sq_add_im_sq (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_re_mul_add_im_mul]; ring

theorem inner_imaginaryUnits_mul_eq_neg (k : Fin 3) (a b : ℍ) : ⟪imaginaryUnits k * a, b⟫ = -⟪imaginaryUnits k * b, a⟫ := by
  fin_cases k <;> simp [imaginaryUnits, inner_eq_re_mul_add_im_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem inner_imaginaryUnits_mul_self (k : Fin 3) (a : ℍ) : ⟪imaginaryUnits k * a, a⟫ = 0 := by
  have := inner_imaginaryUnits_mul_eq_neg k a a; linarith

theorem norm_sq_smul_eq_inner_smul_add_sum (a b : ℍ) : ‖a‖ ^ 2 • b = ⟪a, b⟫ • a + ∑ k, ⟪imaginaryUnits k * a, b⟫ • (imaginaryUnits k * a) := by
  rw [norm_sq_eq_re_sq_add_im_sq]
  ext <;> simp [Fin.sum_univ_three, imaginaryUnits, inner_eq_re_mul_add_im_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem norm_sq_smul_eq_inner_smul_of_inner_imaginaryUnits_eq_zero (a b : ℍ) (h : ∀ k, ⟪imaginaryUnits k * a, b⟫ = 0) : ‖a‖ ^ 2 • b = ⟪a, b⟫ • a := by
  rw [norm_sq_smul_eq_inner_smul_add_sum]; simp [h]

theorem inner_imaginaryUnits_mul_eq_zero_of_moments_eq_zero (A : Fin 4 → ℍ) (h2 : trifundamentalMomentSecond A = 0) (h3 : trifundamentalMomentThird A = 0) (k : Fin 3) (n m : Fin 4) :
    ⟪imaginaryUnits k * A n, A m⟫ = 0 := by
  have e2 : ∀ j, trifundamentalMomentSecond A k j = 0 := fun j => by rw [h2]; rfl
  have e3 : ∀ j, trifundamentalMomentThird A k j = 0 := fun j => by rw [h3]; rfl
  have a0 := e2 0; have a1 := e2 1; have a2 := e2 2
  have b0 := e3 0; have b1 := e3 1; have b2 := e3 2
  simp only [trifundamentalMomentSecond, trifundamentalMomentThird, Fin.sum_univ_four, quaternionCoords, imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at a0 a1 a2 b0 b1 b2
  norm_num at a0 a1 a2 b0 b1 b2
  simp only [show (![quaternionMk 0 1 0 0, quaternionMk 0 0 1 0, quaternionMk 0 0 0 1] : Fin 3 → ℍ) = imaginaryUnits from rfl] at a0 a1 a2 b0 b1 b2
  have s10 := inner_imaginaryUnits_mul_eq_neg k (A 1) (A 0); have s20 := inner_imaginaryUnits_mul_eq_neg k (A 2) (A 0); have s30 := inner_imaginaryUnits_mul_eq_neg k (A 3) (A 0)
  have s21 := inner_imaginaryUnits_mul_eq_neg k (A 2) (A 1); have s31 := inner_imaginaryUnits_mul_eq_neg k (A 3) (A 1); have s32 := inner_imaginaryUnits_mul_eq_neg k (A 3) (A 2)
  have z0 := inner_imaginaryUnits_mul_self k (A 0); have z1 := inner_imaginaryUnits_mul_self k (A 1)
  have z2 := inner_imaginaryUnits_mul_self k (A 2); have z3 := inner_imaginaryUnits_mul_self k (A 3)
  fin_cases n <;> fin_cases m <;> simp <;> linarith

theorem quaternionMomentMatrix_smul (t : ℝ) (c : ℍ) (k j : Fin 3) : quaternionMomentMatrix (t • c) k j = t ^ 2 * quaternionMomentMatrix c k j := by
  fin_cases k <;> fin_cases j <;> simp [quaternionMomentMatrix, imaginaryUnits, inner_eq_re_mul_add_im_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem quaternionMomentMatrix_zero (k j : Fin 3) : quaternionMomentMatrix 0 k j = 0 := by simp [quaternionMomentMatrix]

theorem normSqSum_nonneg {ι : Type} [Fintype ι] (v : ι → ℍ) : 0 ≤ normSqSum v := by
  unfold normSqSum; positivity

theorem eq_zero_of_normSqSum_eq_zero {ι : Type} [Fintype ι] (v : ι → ℍ) (h : normSqSum v = 0) : v = 0 := by
  unfold normSqSum at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h
  funext i; have := h i (Finset.mem_univ i); simpa using this

end TrifundamentalRankOneReduction
open TrifundamentalRankOneReduction

theorem trifundamentalRankOneOfMomentZero_holds : TrifundamentalRankOneOfMomentZero := by
  intro A h2 h3
  have ho := inner_imaginaryUnits_mul_eq_zero_of_moments_eq_zero A h2 h3
  by_cases hA : ∀ m, A m = 0
  · refine ⟨0, ![1, 0, 0, 0], by simp [Fin.sum_univ_four], fun m => by simp [hA], ?_, ?_⟩
    · funext k j; simp [trifundamentalMomentFirst, hA, quaternionMomentMatrix_zero]
    · simp [normSqSum, hA]
  push Not at hA
  obtain ⟨m0, hm0⟩ := hA
  have ha : 0 < ‖A m0‖ ^ 2 := by have := norm_pos_iff.2 hm0; positivity
  have hc : ∀ m, A m = (⟪A m0, A m⟫ / ‖A m0‖ ^ 2) • A m0 := by
    intro m
    have := norm_sq_smul_eq_inner_smul_of_inner_imaginaryUnits_eq_zero (A m0) (A m) (fun k => ho k m0 m)
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  obtain ⟨a, c, hc', hcm0, hane⟩ : ∃ (a : ℍ) (c : Fin 4 → ℝ), (∀ m, A m = c m • a) ∧ c m0 = 1 ∧ 0 < ‖a‖ ^ 2 :=
    ⟨A m0, fun m => ⟪A m0, A m⟫ / ‖A m0‖ ^ 2, hc, by simp [ha.ne'], ha⟩
  have hS : 1 ≤ ∑ m, c m ^ 2 := by
    have := Finset.single_le_sum (f := fun m => c m ^ 2) (fun i _ => sq_nonneg (c i)) (Finset.mem_univ m0)
    simp only [hcm0] at this; linarith
  have hs : 0 < Real.sqrt (∑ m, c m ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt (∑ m, c m ^ 2) ^ 2 = ∑ m, c m ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt (∑ m, c m ^ 2) • a, fun m => c m / Real.sqrt (∑ m, c m ^ 2), ?_, ?_, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, hs2]; exact div_self (by linarith)
  · intro m; rw [hc' m, smul_smul, div_mul_cancel₀ _ hs.ne']
  · funext k j
    simp only [trifundamentalMomentFirst, hc', quaternionMomentMatrix_smul, ← Finset.sum_mul, hs2]
  · simp only [normSqSum, hc', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hs2]

instance instFactTrifundamentalRankOneOfMomentZero : Fact TrifundamentalRankOneOfMomentZero := ⟨trifundamentalRankOneOfMomentZero_holds⟩

end MonopoleEquations
