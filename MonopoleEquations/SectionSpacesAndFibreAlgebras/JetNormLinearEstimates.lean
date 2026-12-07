import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormCalculus
open scoped Topology ContDiff Nat
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCalculus

variable {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']
  {K U : Set RealFourSpace} (k : ℕ)

theorem exists_jetNormSq_clm_apply_le (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (b : RealFourSpace → W →L[ℝ] W')
    (hb : ContDiffOn ℝ ∞ b U) : ∃ C, ∀ f, ContDiffOn ℝ ∞ f U → ∀ x ∈ K,
      jetNormSq k (fun y => b y (f y)) x ≤ C * jetNormSq k f x := by
  obtain ⟨M, hM, hNb⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hK hU hKU hb k
  refine ⟨(k + 1) * (2 ^ k * M) ^ 2, fun f hf x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le (jetNormSq_nonneg _ _ _) fun j hj => ?_⟩
  have hs := Real.sqrt_nonneg (jetNormSq k f x)
  calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU (hKU hx) hb hf j
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i b x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖) := by simp_rw [mul_assoc]
    _ ≤ 2 ^ j * (M * √(jetNormSq k f x)) := sum_choose_mul_le_two_pow_mul fun i hi =>
          mul_le_mul (hNb x hx i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hM
    _ ≤ 2 ^ k * M * √(jetNormSq k f x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) hM) hs

theorem exists_jetNormSq_firstOrderOp_le (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) : ∃ C, ∀ f, ContDiffOn ℝ ∞ f U → ∀ x ∈ K,
      jetNormSq k (firstOrderOp a b f) x ≤ C * jetNormSq (k + 1) f x := by
  obtain ⟨Ma, hMa, hMab⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hK hU hKU ha k
  obtain ⟨Kb, hNb, hMbb⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hK hU hKU hb k
  refine ⟨(k + 1) * (2 ^ k * (Ma + Kb)) ^ 2, fun f hf x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le (jetNormSq_nonneg _ _ _) fun j hj => ?_⟩
  have hxU := hKU hx
  have hs := Real.sqrt_nonneg (jetNormSq (k + 1) f x)
  have hDf := contDiffOn_fderiv_of_isOpen hU hf
  have e : firstOrderOp a b f = (fun y => a y (fderiv ℝ f y)) + fun y => b y (f y) := rfl
  have h1 : ‖iteratedFDeriv ℝ j (fun y => a y (fderiv ℝ f y)) x‖ ≤
      2 ^ j * (Ma * √(jetNormSq (k + 1) f x)) := by
    calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hxU ha hDf j
      _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (j - i) (fderiv ℝ f) x‖) := by
            simp_rw [mul_assoc]
      _ ≤ _ := sum_choose_mul_le_two_pow_mul fun i hi => by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul (hMab x hx i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hMa
  have h2 : ‖iteratedFDeriv ℝ j (fun y => b y (f y)) x‖ ≤
      2 ^ j * (Kb * √(jetNormSq (k + 1) f x)) := by
    calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hxU hb hf j
      _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i b x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖) := by simp_rw [mul_assoc]
      _ ≤ _ := sum_choose_mul_le_two_pow_mul fun i hi =>
          mul_le_mul (hMbb x hx i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hNb
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  rw [e]
  calc _ ≤ _ := norm_iteratedFDeriv_add_le hU hxU (ha.clm_apply hDf) (hb.clm_apply hf) j
    _ ≤ _ := add_le_add h1 h2
    _ = 2 ^ j * (Ma + Kb) * √(jetNormSq (k + 1) f x) := by ring
    _ ≤ 2 ^ k * (Ma + Kb) * √(jetNormSq (k + 1) f x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j (by positivity)) hs

theorem norm_mul_norm_iteratedFDeriv_le_sqrt_sum {f : RealFourSpace → W} {g : RealFourSpace → W'} {x : RealFourSpace} {c d : ℕ} (h : c + d ≤ k) :
    ‖iteratedFDeriv ℝ c f x‖ * ‖iteratedFDeriv ℝ d g x‖ ≤
      √(∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x) := by
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow]
  calc _ ≤ jetNormSq c f x * jetNormSq (k - c) g x :=
        mul_le_mul (sq_norm_iteratedFDeriv_le_jetNormSq le_rfl f x) (sq_norm_iteratedFDeriv_le_jetNormSq (by omega) g x) (sq_nonneg _)
          (jetNormSq_nonneg _ _ _)
    _ ≤ _ := Finset.single_le_sum (f := fun i => jetNormSq i f x * jetNormSq (k - i) g x)
        (fun i _ => mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _))
        (Finset.mem_range.2 (by omega))

end JetNormCalculus
end MonopoleEquations
