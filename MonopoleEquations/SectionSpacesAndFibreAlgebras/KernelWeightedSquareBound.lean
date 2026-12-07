import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace MollifierCommutatorKernel

theorem sq_le_mul_of_forall_le_add_div {s A Q : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (h : ∀ l : ℝ, 0 < l → s ≤ A * (1 / (2 * l)) + l / 2 * Q) : s ^ 2 ≤ A * Q := by
  rcases hs.lt_or_eq with hs | hs
  · rcases hQ.lt_or_eq with hQ | hQ
    · have h1 := h (s / Q) (div_pos hs hQ)
      have e : A * (1 / (2 * (s / Q))) + s / Q / 2 * Q = A * Q / (2 * s) + s / 2 := by
        field_simp
      rw [e] at h1
      have : s / 2 ≤ A * Q / (2 * s) := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · subst hQ
      have h1 := h ((A + 1) / s) (by positivity)
      have e : A * (1 / (2 * ((A + 1) / s))) + (A + 1) / s / 2 * 0 = s * (A / (2 * (A + 1))) := by
        field_simp; ring
      rw [e] at h1
      have : A / (2 * (A + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
  · subst hs; simp; positivity

theorem sq_integral_mul_le_integral_mul_integral_mul_sq (K g : RealFourSpace → ℝ) (hK : ∀ y, 0 ≤ K y) (hg : ∀ y, 0 ≤ g y) (hKi : Integrable K)
    (hKg : Integrable (fun y => K y * g y)) (hKg2 : Integrable (fun y => K y * g y ^ 2)) :
    (∫ y, K y * g y) ^ 2 ≤ (∫ y, K y) * ∫ y, K y * g y ^ 2 := by
  apply sq_le_mul_of_forall_le_add_div (integral_nonneg fun y => mul_nonneg (hK y) (hg y))
    (integral_nonneg hK) (integral_nonneg fun y => mul_nonneg (hK y) (sq_nonneg _))
  intro l hl
  rw [← integral_mul_const, ← integral_const_mul, ← integral_add (hKi.mul_const _)
    (hKg2.const_mul _)]
  apply integral_mono hKg ((hKi.mul_const _).add (hKg2.const_mul _))
  intro y
  have h1 := mul_nonneg (hK y) (sq_nonneg (l * g y - 1))
  have h2 : K y * g y ≤ (K y * (1 / (2 * l)) + l / 2 * (K y * g y ^ 2)) := by
    rw [← sub_nonneg]
    have : K y * (1 / (2 * l)) + l / 2 * (K y * g y ^ 2) - K y * g y
        = (K y * (l * g y - 1) ^ 2) / (2 * l) := by field_simp; ring
    rw [this]; positivity
  simpa using h2

theorem integral_norm_sq_le_of_le_integral_kernel_mul {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (Kn : RealFourSpace → ℝ) (A : ℝ)
    (hK0 : ∀ z, 0 ≤ Kn z) (hKc : Continuous Kn) (hKs : HasCompactSupport Kn) (hA : ∫ z, Kn z ≤ A)
    (g : RealFourSpace → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (D : RealFourSpace → W') (hD : ∀ x, ‖D x‖ ≤ ∫ y, Kn (x - y) * g y) :
    ∫ x, ‖D x‖ ^ 2 ≤ A ^ 2 * ∫ y, g y ^ 2 := by
  have hA0 : 0 ≤ A := (integral_nonneg hK0).trans hA
  set F : RealFourSpace × RealFourSpace → ℝ := fun p => Kn (p.1 - p.2) * g p.2 ^ 2 with hF
  have hFc : Continuous F :=
    (hKc.comp (continuous_fst.sub continuous_snd)).mul ((hgc.comp continuous_snd).pow 2)
  have hFs : HasCompactSupport F := by
    apply HasCompactSupport.intro ((IsCompact.add hKs hgs).prod hgs)
    intro p hp
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · have : p.1 - p.2 ∉ tsupport Kn ∨ p.2 ∉ tsupport g := by
        by_contra h; simp only [not_or, not_not] at h; exact hp ⟨p.1 - p.2, h.1, p.2, h.2, by simp⟩
      rcases this with h | h
      · simp [F, image_eq_zero_of_notMem_tsupport h]
      · simp [F, image_eq_zero_of_notMem_tsupport h]
    · simp [F, image_eq_zero_of_notMem_tsupport hp]
  have hFi : Integrable F (volume.prod volume) := hFc.integrable_of_hasCompactSupport hFs
  have hKi : Integrable Kn := hKc.integrable_of_hasCompactSupport hKs
  have htr : ∀ x : RealFourSpace, ∫ y, Kn (x - y) = ∫ z, Kn z := fun x => integral_sub_left_eq_self Kn volume x
  have htr' : ∀ y : RealFourSpace, ∫ x, Kn (x - y) = ∫ z, Kn z := fun y => integral_sub_right_eq_self Kn y
  have hsec : ∀ x : RealFourSpace, Integrable (fun y => Kn (x - y) * g y) := fun x =>
    ((hKc.comp (continuous_const.sub continuous_id)).mul hgc).integrable_of_hasCompactSupport
      (hgs.mul_left (f := fun y => Kn (x - y)))
  have hsec2 : ∀ x : RealFourSpace, Integrable (fun y => Kn (x - y) * g y ^ 2) := fun x =>
    ((hKc.comp (continuous_const.sub continuous_id)).mul (hgc.pow 2)).integrable_of_hasCompactSupport
      ((hgs.mono' (fun y hy => by
        apply subset_tsupport; simp only [Function.mem_support] at hy ⊢
        exact fun h => hy (by simp [h]))).mul_left (f := fun y => Kn (x - y)))
  have hH : Integrable (fun x => ∫ y, F (x, y)) := hFi.integral_prod_left
  have step1 : ∫ x, ‖D x‖ ^ 2 ≤ ∫ x, A * ∫ y, F (x, y) := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (hH.const_mul A)
    refine Eventually.of_forall fun x => ?_
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
    have e2 := sq_integral_mul_le_integral_mul_integral_mul_sq (fun y => Kn (x - y)) g (fun y => hK0 _) hg0 (hKi.comp_sub_left x) (hsec x) (hsec2 x)
    rw [htr x] at e2
    have e3 : 0 ≤ ∫ y, F (x, y) := integral_nonneg fun y => mul_nonneg (hK0 _) (sq_nonneg _)
    calc ‖D x‖ ^ 2 ≤ _ := e1
      _ ≤ _ := e2
      _ ≤ A * ∫ y, F (x, y) := mul_le_mul_of_nonneg_right hA e3
  have step2 : ∫ x, ∫ y, F (x, y) = (∫ z, Kn z) * ∫ y, g y ^ 2 := by
    rw [integral_integral_swap (f := fun x y => F (x, y)) hFi, ← integral_const_mul]
    congr 1; funext y
    simp only [F]
    rw [integral_mul_const, htr']
  rw [integral_const_mul, step2] at step1
  have : A * ((∫ z, Kn z) * ∫ y, g y ^ 2) ≤ A * (A * ∫ y, g y ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA
      (integral_nonneg fun y => sq_nonneg _)) hA0
  nlinarith

end MollifierCommutatorKernel
end MonopoleEquations
