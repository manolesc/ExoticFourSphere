import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology ContDiff
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace OperatorPathDifferentiability

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem le_sqrt_of_sq_le {a y : ℝ} (h : a ^ 2 ≤ y) : a ≤ √y :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem norm_iteratedFDeriv_le_sqrt_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ √(jetNormSq k f x) :=
  le_sqrt_of_sq_le (sq_norm_iteratedFDeriv_le_jetNormSq hj f x)

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {x : RealFourSpace} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ c * √J) : jetNormSq k F x ≤ ((k + 1) * c ^ 2) * J := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j F x‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (n : ℕ) (f : RealFourSpace → A) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hU hx

theorem continuousOn_iteratedFDeriv_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx j f).symm

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U := by
  show ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2) U
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_contDiffOn hU hf j).norm).pow 2

theorem norm_iteratedFDeriv_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    {f : RealFourSpace → B →L[ℝ] A} {g : RealFourSpace → B} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have := norm_iteratedFDerivWithin_clm_apply hf hg hU.uniqueDiffOn hx (n := n) (mod_cast le_top)
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx] at this
  exact this

theorem norm_iteratedFDeriv_add_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {f g : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n (f + g), ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n f, ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n g,
    iteratedFDerivWithin_add_apply ((hf x hx).of_le (mod_cast le_top))
      ((hg x hx).of_le (mod_cast le_top)) hU.uniqueDiffOn hx]
  exact norm_add_le _ _

theorem sum_choose_mul_le_two_pow_mul {n : ℕ} {t : ℕ → ℝ} {X : ℝ} (ht : ∀ i ≤ n, t i ≤ X) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t i ≤ 2 ^ n * X := by
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * X := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (ht i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            (Nat.cast_nonneg _)
    _ = 2 ^ n * X := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

theorem contDiffOn_fderiv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

theorem jetNormSq_congr {U : Set RealFourSpace} {f g : RealFourSpace → A} (hU : IsOpen U) (h : Set.EqOn f g U) {x : RealFourSpace}
    (hx : x ∈ U) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]

theorem integralJetNormSq_le_of_jetNormSq_le {K : Set RealFourSpace} {f : RealFourSpace → A} {g : RealFourSpace → B} {C : ℝ} {j k : ℕ} (hK : IsCompact K)
    (hf : ContinuousOn (jetNormSq k f) K) (hg : ContinuousOn (jetNormSq j g) K)
    (h : ∀ x ∈ K, jetNormSq k f x ≤ C * jetNormSq j g x) : integralJetNormSq K k f ≤ C * integralJetNormSq K j g := by
  unfold integralJetNormSq
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hf.integrableOn_compact hK) ((hg.integrableOn_compact hK).const_mul C)
    hK.measurableSet h
end

section
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {U : Set RealFourSpace} {x : RealFourSpace} (k : ℕ)

theorem jetNormSq_clm_apply_le (hU : IsOpen U) (hx : x ∈ U) {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W}
    (hb : ContDiffOn ℝ ∞ b U) (hf : ContDiffOn ℝ ∞ f U) {M : ℝ} (hM : 0 ≤ M)
    (hbBound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j b x‖ ≤ M) :
    jetNormSq k (fun y => b y (f y)) x ≤ ((k + 1) * (2 ^ k * M) ^ 2) * jetNormSq k f x := by
  refine jetNormSq_le_of_norm_iteratedFDeriv_le (jetNormSq_nonneg _ _ _) fun j hj => ?_
  have hs := Real.sqrt_nonneg (jetNormSq k f x)
  calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hx hb hf j
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i b x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖) := by simp_rw [mul_assoc]
    _ ≤ 2 ^ j * (M * √(jetNormSq k f x)) := sum_choose_mul_le_two_pow_mul fun i hi =>
          mul_le_mul (hbBound i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hM
    _ ≤ 2 ^ k * M * √(jetNormSq k f x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) hM) hs

theorem jetNormSq_firstOrderOp_le (hU : IsOpen U) (hx : x ∈ U) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hf : ContDiffOn ℝ ∞ f U) {M : ℝ} (hM : 0 ≤ M)
    (hMa : ∀ j ≤ k, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (hbBound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j b x‖ ≤ M) :
    jetNormSq k (firstOrderOp a b f) x ≤ ((k + 1) * (2 ^ k * (M + M)) ^ 2) * jetNormSq (k + 1) f x := by
  refine jetNormSq_le_of_norm_iteratedFDeriv_le (jetNormSq_nonneg _ _ _) fun j hj => ?_
  have hs := Real.sqrt_nonneg (jetNormSq (k + 1) f x)
  have hDf := contDiffOn_fderiv_of_isOpen hU hf
  have e : firstOrderOp a b f = (fun y => a y (fderiv ℝ f y)) + fun y => b y (f y) := rfl
  have h1 : ‖iteratedFDeriv ℝ j (fun y => a y (fderiv ℝ f y)) x‖ ≤
      2 ^ j * (M * √(jetNormSq (k + 1) f x)) := by
    calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hx ha hDf j
      _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (j - i) (fderiv ℝ f) x‖) := by
            simp_rw [mul_assoc]
      _ ≤ _ := sum_choose_mul_le_two_pow_mul fun i hi => by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul (hMa i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hM
  have h2 : ‖iteratedFDeriv ℝ j (fun y => b y (f y)) x‖ ≤
      2 ^ j * (M * √(jetNormSq (k + 1) f x)) := by
    calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hx hb hf j
      _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i b x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖) := by simp_rw [mul_assoc]
      _ ≤ _ := sum_choose_mul_le_two_pow_mul fun i hi =>
          mul_le_mul (hbBound i (hi.trans hj)) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hM
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  rw [e]
  calc _ ≤ _ := norm_iteratedFDeriv_add_le hU hx (ha.clm_apply hDf) (hb.clm_apply hf) j
    _ ≤ _ := add_le_add h1 h2
    _ = 2 ^ j * (M + M) * √(jetNormSq (k + 1) f x) := by ring
    _ ≤ 2 ^ k * (M + M) * √(jetNormSq (k + 1) f x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j (by positivity)) hs

theorem jetNormSq_firstOrderOp_le_of_level (hU : IsOpen U) (hx : x ∈ U) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hf : ContDiffOn ℝ ∞ f U) {M : ℝ} (hM : 0 ≤ M)
    (hMa : ∀ j ≤ k, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (hbBound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j b x‖ ≤ M)
    {l : ℕ} (hl : l = k + 1 ∨ (l = k ∧ ∀ y, a y = 0)) :
    jetNormSq k (firstOrderOp a b f) x ≤ ((k + 1) * (2 ^ k * (M + M)) ^ 2) * jetNormSq l f x := by
  rcases hl with hl | ⟨hl, h0⟩ <;> rw [hl]
  · exact jetNormSq_firstOrderOp_le k hU hx ha hb hf hM hMa hbBound
  · have e : firstOrderOp a b f = fun y => b y (f y) := funext fun y => by simp [firstOrderOp, h0]
    rw [e]
    refine (jetNormSq_clm_apply_le k hU hx hb hf hM hbBound).trans (mul_le_mul_of_nonneg_right ?_ (jetNormSq_nonneg _ _ _))
    gcongr
    linarith
end

end OperatorPathDifferentiability
end MonopoleEquations
