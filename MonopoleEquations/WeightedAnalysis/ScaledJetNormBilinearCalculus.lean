import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff Nat
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledJetNormCalculus
open WeightedPuncturedPlane

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by simp [lengthScale, diskCutoff, norm_neg]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq l f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem lengthScale_pow_mul_norm_iteratedFDeriv_nonneg (j : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ :=
  mul_nonneg (pow_nonneg (lengthScale_pos z).le j) (norm_nonneg _)

theorem sq_lengthScale_pow_mul_norm_iteratedFDeriv_le_scaledJetNormSq {k j : ℕ} (hj : j ≤ k) (f : ℂ → A) (z : ℂ) :
    (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ scaledJetNormSq k f z :=
  Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem le_sqrt_of_sq_le {a y : ℝ} (h : a ^ 2 ≤ y) : a ≤ √y :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem scaledJetNormSq_le_of_forall_le_mul_sqrt {F : ℂ → A} {k : ℕ} {z : ℂ} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, lengthScale z ^ j * ‖iteratedFDeriv ℝ j F z‖ ≤ c * √J) :
    scaledJetNormSq k F z ≤ ((k + 1) * c ^ 2) * J := by
  unfold scaledJetNormSq
  calc ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j F z‖) ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (lengthScale_pow_mul_norm_iteratedFDeriv_nonneg _ _ _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem scaledJetNormSq_congr_of_eventuallyEq (k : ℕ) {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : scaledJetNormSq k f z = scaledJetNormSq k g z := by
  unfold scaledJetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem scaledJetNormSq_comp_neg (k : ℕ) (f : ℂ → A) (z : ℂ) : scaledJetNormSq k (fun w => f (-w)) z = scaledJetNormSq k f (-z) := by
  unfold scaledJetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (LinearIsometryEquiv.neg ℝ (E := ℂ)).norm_iteratedFDeriv_comp_right f z j
  have e : (f ∘ (LinearIsometryEquiv.neg ℝ (E := ℂ))) = fun w => f (-w) := rfl
  rw [e] at h
  rw [h, lengthScale_neg]
  rfl

theorem iteratedFDerivWithin_puncturedPlane_eq {z : ℂ} (hz : z ∈ originComplement) (n : ℕ) (f : ℂ → A) :
    iteratedFDerivWithin ℝ n f originComplement z = iteratedFDeriv ℝ n f z :=
  iteratedFDerivWithin_of_isOpen n isOpen_puncturedPlane hz

theorem continuousOn_iteratedFDeriv {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) originComplement :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) isOpen_puncturedPlane.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_puncturedPlane_eq hx j f).symm

theorem continuousOn_scaledJetNormSq (hell : ContinuousOn lengthScale originComplement) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement)
    (k : ℕ) : ContinuousOn (scaledJetNormSq k f) originComplement := by
  show ContinuousOn (fun z => ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2) originComplement
  exact continuousOn_finsetSum _ fun j _ => ((hell.pow j).mul (continuousOn_iteratedFDeriv hf j).norm).pow 2

theorem sum_choose_mul_le_two_pow_mul {n : ℕ} {t : ℕ → ℝ} {X : ℝ} (ht : ∀ i ≤ n, t i ≤ X) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t i ≤ 2 ^ n * X := by
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * X := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (ht i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            (Nat.cast_nonneg _)
    _ = 2 ^ n * X := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

theorem mul_le_sqrt_sum_scaledJetNormSq_mul (k : ℕ) {f : ℂ → A} {g : ℂ → A'} {z : ℂ} {c d : ℕ} (h : c + d ≤ k) :
    (lengthScale z ^ c * ‖iteratedFDeriv ℝ c f z‖) * (lengthScale z ^ d * ‖iteratedFDeriv ℝ d g z‖) ≤
      √(∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z) := by
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow]
  calc _ ≤ scaledJetNormSq c f z * scaledJetNormSq (k - c) g z :=
        mul_le_mul (sq_lengthScale_pow_mul_norm_iteratedFDeriv_le_scaledJetNormSq le_rfl f z) (sq_lengthScale_pow_mul_norm_iteratedFDeriv_le_scaledJetNormSq (by omega) g z) (sq_nonneg _) (scaledJetNormSq_nonneg _ _ _)
    _ ≤ _ := Finset.single_le_sum (f := fun i => scaledJetNormSq i f z * scaledJetNormSq (k - i) g z)
        (fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)) (Finset.mem_range.2 (by omega))

theorem norm_iteratedFDeriv_bilinear_le (L : A →L[ℝ] A' →L[ℝ] A'') {f : ℂ → A} {g : ℂ → A'}
    (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement) {z : ℂ} (hz : z ∈ originComplement) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => L (f w) (g w)) z‖ ≤ ‖L‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) g z‖ := by
  have := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg isOpen_puncturedPlane.uniqueDiffOn hz (n := n)
    (mod_cast le_top)
  simp only [iteratedFDerivWithin_puncturedPlane_eq hz] at this
  exact this

theorem exists_scaledJetNormSq_bilinear_le (k : ℕ) (L : A →L[ℝ] A' →L[ℝ] A'') : ∃ C, ∀ (f : ℂ → A) (g : ℂ → A'),
    ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z := by
  refine ⟨(k + 1) * (‖L‖ * 2 ^ k) ^ 2, fun f g hf hg z hz => scaledJetNormSq_le_of_forall_le_mul_sqrt
    (Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)) fun j hj => ?_⟩
  set S := ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z
  have hS := Real.sqrt_nonneg S
  have hl := pow_nonneg (lengthScale_pos z).le j
  calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => L (f w) (g w)) z‖
      ≤ lengthScale z ^ j * (‖L‖ * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_bilinear_le L hf hg hz j) hl
    _ = ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ((lengthScale z ^ i * ‖iteratedFDeriv ℝ i f z‖) * (lengthScale z ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) g z‖)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have e : lengthScale z ^ j = lengthScale z ^ i * lengthScale z ^ (j - i) := by rw [← pow_add]; congr 1; omega
        rw [e]; ring
    _ ≤ ‖L‖ * (2 ^ j * √S) := mul_le_mul_of_nonneg_left
        (sum_choose_mul_le_two_pow_mul fun i hi => mul_le_sqrt_sum_scaledJetNormSq_mul k (by omega)) (norm_nonneg _)
    _ ≤ ‖L‖ * 2 ^ k * √S := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hj) (norm_nonneg _)) hS

theorem scaledJetNormSq_map_le (k : ℕ) (L : A →L[ℝ] A') (f : ℂ → A) (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ}
    (hz : z ∈ originComplement) : scaledJetNormSq k (fun w => L (f w)) z ≤ ‖L‖ ^ 2 * scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hfa : ContDiffAt ℝ (∞ : ℕ∞ω) f z := hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)
  have h := L.norm_iteratedFDeriv_comp_left hfa (n := j) (mod_cast le_top)
  have e : (L ∘ f) = fun w => L (f w) := rfl
  rw [e] at h
  have hl := pow_nonneg (lengthScale_pos z).le j
  calc (lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => L (f w)) z‖) ^ 2
      ≤ (‖L‖ * (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖)) ^ 2 := by
        refine pow_le_pow_left₀ (lengthScale_pow_mul_norm_iteratedFDeriv_nonneg _ _ _) ?_ 2
        calc _ ≤ lengthScale z ^ j * (‖L‖ * ‖iteratedFDeriv ℝ j f z‖) := mul_le_mul_of_nonneg_left h hl
          _ = _ := by ring
    _ = _ := by ring

end ScaledJetNormCalculus
end MonopoleEquations
