import MonopoleEquations.ThinTubeGluing.ModelSolutionData
open scoped ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace ProductJetBounds

variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem norm_iteratedFDeriv_le_sqrt_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ Real.sqrt (jetNormSq k f x) := by
  apply Real.le_sqrt_of_sq_le
  unfold jetNormSq
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2)
    (fun i _ => by positivity) (Finset.mem_range.2 (by omega))

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_iteratedFDeriv_clm_apply_le_two_pow_mul {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {c : RealFourSpace → A →L[ℝ] A'}
    {g : RealFourSpace → A} (hc : ContDiffOn ℝ ∞ c U) (hg : ContDiffOn ℝ ∞ g U) {M S : ℝ} (hM : 0 ≤ M)
    (hS : 0 ≤ S) (j : ℕ) (hcM : ∀ i ≤ j, ‖iteratedFDeriv ℝ i c x‖ ≤ M)
    (hgS : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ S) :
    ‖iteratedFDeriv ℝ j (fun y => c y (g y)) x‖ ≤ 2 ^ j * (M * S) := by
  have h := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (n := j) (N := ∞) hc hg hU.uniqueDiffOn hx
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at h
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * (M * S)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by have := Finset.mem_range.1 hi; omega
        rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hcM i hi') (hgS _ (by omega)) (norm_nonneg _) hM) (by positivity)
    _ = 2 ^ j * (M * S) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {k : ℕ} {h : RealFourSpace → A} {x : RealFourSpace} {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x‖ ≤ 2 ^ (j + 1) * T) :
    jetNormSq k h x ≤ ((k + 1) * 4 ^ (k + 1) : ℝ) * T ^ 2 := by
  unfold jetNormSq
  calc _ ≤ ∑ _j ∈ Finset.range (k + 1), ((4 : ℝ) ^ (k + 1) * T ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ k := by have := Finset.mem_range.1 hj; omega
        calc ‖iteratedFDeriv ℝ j h x‖ ^ 2 ≤ (2 ^ (j + 1) * T) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hb j hj') 2
          _ = (4 : ℝ) ^ (j + 1) * T ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
          _ ≤ _ := by
              gcongr
              norm_num
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end ProductJetBounds
open ProductJetBounds

theorem jetProductRuleBound_holds : JetProductRuleBound := by
  intro W _ _ _ W' _ _ _ k
  refine ⟨(k + 1) * 4 ^ (k + 1), by positivity, ?_⟩
  intro U M f x hU hx hf
  refine ⟨fun b hb hbM => ?_, fun a b ha hb habM => ?_⟩
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hbM 0 (Nat.zero_le _))
    have hS := Real.sqrt_nonneg (jetNormSq k f x)
    have h := jetNormSq_le_of_norm_iteratedFDeriv_le (k := k) (h := fun y => b y (f y)) (x := x)
      (mul_nonneg hM hS) (fun j hj => by
        have := norm_iteratedFDeriv_clm_apply_le_two_pow_mul hU hx hb hf hM hS j (fun i hi => hbM i (by omega))
          (fun i hi => norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
        refine this.trans ?_
        have h0 := mul_nonneg hM hS
        rw [pow_succ]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j, mul_nonneg (pow_pos (two_pos : (0 : ℝ) < 2) j).le h0])
    rw [mul_pow, Real.sq_sqrt (jetNormSq_nonneg k f x)] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · have hM : 0 ≤ M := (norm_nonneg _).trans (habM 0 (Nat.zero_le _)).1
    have hS := Real.sqrt_nonneg (jetNormSq (k + 1) f x)
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by simp)
    have hF : ContDiffOn ℝ ∞ (fun y => a y (fderiv ℝ f y)) U := ha.clm_apply hdf
    have hG : ContDiffOn ℝ ∞ (fun y => b y (f y)) U := hb.clm_apply hf
    have hUx := hU.mem_nhds hx
    have h := jetNormSq_le_of_norm_iteratedFDeriv_le (k := k) (h := firstOrderOp a b f) (x := x)
      (mul_nonneg hM hS) (fun j hj => by
        have e : firstOrderOp a b f = (fun y => a y (fderiv ℝ f y)) + (fun y => b y (f y)) := rfl
        have hjN : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
        rw [e, iteratedFDeriv_add_apply ((hF.contDiffAt hUx).of_le hjN)
          ((hG.contDiffAt hUx).of_le hjN)]
        have h1 := norm_iteratedFDeriv_clm_apply_le_two_pow_mul hU hx ha hdf hM hS j (fun i hi => (habM i (by omega)).1)
          (fun i hi => by
            rw [norm_iteratedFDeriv_fderiv]
            exact norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
        have h2 := norm_iteratedFDeriv_clm_apply_le_two_pow_mul hU hx hb hf hM hS j (fun i hi => (habM i (by omega)).2)
          (fun i hi => norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
        refine (norm_add_le _ _).trans ?_
        rw [pow_succ]
        linarith)
    rw [mul_pow, Real.sq_sqrt (jetNormSq_nonneg (k + 1) f x)] at h
    calc _ ≤ _ := h
      _ = _ := by ring

instance instFactJetProductRuleBound : Fact JetProductRuleBound := ⟨jetProductRuleBound_holds⟩

end MonopoleEquations
