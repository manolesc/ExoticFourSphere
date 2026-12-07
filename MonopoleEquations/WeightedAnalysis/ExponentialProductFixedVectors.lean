import Mathlib
noncomputable section
namespace MonopoleEquations
namespace ExponentialProductFixedVectors
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exp_add_of_commute {a b : E →L[ℝ] E} (h : Commute a b) :
    NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

theorem exp_mul_exp_neg (a : E →L[ℝ] E) : NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  rw [← exp_add_of_commute ((Commute.refl a).neg_right), add_neg_cancel, NormedSpace.exp_zero]

theorem exp_smul_of_cube_eq_neg (K : E →L[ℝ] E) (hK : K * K * K = -K) (φ : ℝ) :
    NormedSpace.exp (φ • K) = 1 + Real.sin φ • K + (1 - Real.cos φ) • (K * K) := by
  let Fn : ℝ → E →L[ℝ] E := fun t => 1 + Real.sin t • K + (1 - Real.cos t) • (K * K)
  have hF : ∀ t, HasDerivAt Fn (K * Fn t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_sin t).smul_const K).const_add (1 : E →L[ℝ] E)
    have h2 := ((Real.hasDerivAt_cos t).const_sub 1).smul_const (K * K)
    have e : K * Fn t = Real.cos t • K + Real.sin t • (K * K) := by
      simp only [Fn, mul_add, mul_one, mul_smul_comm]
      rw [← mul_assoc K K K, hK, smul_neg, sub_smul, one_smul]; abel
    refine (h1.add h2).congr_deriv ?_
    rw [e]; simp
  let H : ℝ → E →L[ℝ] E := fun t => NormedSpace.exp (t • -K) * Fn t
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const (-K) t).mul (hF t)
    refine h1.congr_deriv ?_
    have hc : Commute (NormedSpace.exp (t • -K)) K :=
      (((Commute.refl K).neg_left).smul_left t).exp_left.symm.symm
    rw [mul_assoc, neg_mul, mul_neg, ← mul_assoc, add_comm, ← sub_eq_add_neg, sub_eq_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) (fun t => (hH t).deriv) φ 0
  simp only [H, Fn, zero_smul, NormedSpace.exp_zero, one_mul, Real.sin_zero, Real.cos_zero, sub_self,
    add_zero] at hc
  calc NormedSpace.exp (φ • K) = NormedSpace.exp (φ • K) * (NormedSpace.exp (φ • -K) * Fn φ) := by
        simp only [Fn] at hc ⊢; rw [hc, mul_one]
    _ = Fn φ := by rw [← mul_assoc, smul_neg, exp_mul_exp_neg, one_mul]

theorem comp_exp_eq_exp_comp_of_comp_eq (T : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F) (h : T ∘L A = B ∘L T) :
    T ∘L NormedSpace.exp A = NormedSpace.exp B ∘L T := by
  let G : ℝ → E →L[ℝ] F := fun t => NormedSpace.exp (t • -B) ∘L (T ∘L NormedSpace.exp (t • A))
  have hG : ∀ t, HasDerivAt G 0 t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const A t)
    have h2 : HasDerivAt (fun t => T ∘L NormedSpace.exp (t • A)) (T ∘L (NormedSpace.exp (t • A) * A)) t :=
      (hasDerivAt_const t T).clm_comp h1 |>.congr_deriv (by simp)
    have h3 := (hasDerivAt_exp_smul_const (-B) t).clm_comp h2
    refine h3.congr_deriv ?_
    have hc : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
      (((Commute.refl A).smul_left t).exp_left).eq
    rw [hc]
    show (NormedSpace.exp (t • -B) * -B) ∘L (T ∘L NormedSpace.exp (t • A)) +
      NormedSpace.exp (t • -B) ∘L (T ∘L (A ∘L NormedSpace.exp (t • A))) = 0
    rw [← ContinuousLinearMap.comp_assoc T A, h]
    ext x; simp
  have hc := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 0
  simp only [G, one_smul, zero_smul, NormedSpace.exp_zero] at hc
  have e1 : NormedSpace.exp B ∘L (NormedSpace.exp (-B) ∘L (T ∘L NormedSpace.exp A)) =
      T ∘L NormedSpace.exp A := by
    rw [← ContinuousLinearMap.comp_assoc]
    show (NormedSpace.exp B * NormedSpace.exp (-B)) ∘L _ = _
    rw [exp_mul_exp_neg]; rfl
  rw [← e1, hc]; ext x; simp

end ExponentialProductFixedVectors
end MonopoleEquations
