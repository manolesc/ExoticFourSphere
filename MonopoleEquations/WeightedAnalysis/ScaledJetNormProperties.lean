import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {i k : ℕ} (h : i ≤ k) (f : ℂ → A) (z : ℂ) : scaledJetNormSq i f z ≤ scaledJetNormSq k f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _

theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem scaledJetNormSq_const (k : ℕ) (c : A) (z : ℂ) : scaledJetNormSq k (fun _ => c) z = ‖c‖ ^ 2 := by
  unfold scaledJetNormSq
  rw [Finset.sum_range_succ']
  simp [iteratedFDeriv_const_of_ne, norm_iteratedFDeriv_zero]

theorem scaledJetNormSq_sum_le {ι : Type} (s : Finset ι) (f : ι → ℂ → A) (hf : ∀ l ∈ s, ContDiffOn ℝ ∞ (f l) originComplement)
    (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (fun w => ∑ l ∈ s, f l w) z ≤ 2 ^ s.card * ∑ l ∈ s, scaledJetNormSq k (f l) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scaledJetNormSq_const]
  | insert a s ha ih =>
    have hs : ∀ l ∈ s, ContDiffOn ℝ ∞ (f l) originComplement := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have h1 : (fun w => ∑ l ∈ insert a s, f l w) = f a + fun w => ∑ l ∈ s, f l w := by
      funext w; simp [Finset.sum_insert ha]
    rw [h1, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsm : ContDiffOn ℝ ∞ (fun w => ∑ l ∈ s, f l w) originComplement := ContDiffOn.sum fun l hl => hs l hl
    have e1 := scaledJetNormSq_add_le (hf a (Finset.mem_insert_self a s)) hsm k hz
    have e2 := ih hs
    have h0 := scaledJetNormSq_nonneg k (f a) z
    have h2 : (0:ℝ) ≤ ∑ l ∈ s, scaledJetNormSq k (f l) z := Finset.sum_nonneg fun l _ => scaledJetNormSq_nonneg k (f l) z
    have h3 : (1:ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
end

section
variable [Fact ScaleFunctionsProperties]

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem lengthScale_le_one (z : ℂ) : lengthScale z ≤ 1 := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.1
theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_pos (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)
theorem isWeight_lengthScale : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem cutoff_spec (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0) :=
  (Fact.out : ScaleFunctionsProperties).2.1 z

theorem two_mul_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : 2 * z ∈ originComplement := by
  simp only [originComplement, Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
  exact mul_ne_zero two_ne_zero hz

theorem norm_two_mul (z : ℂ) : ‖2 * z‖ = 2 * ‖z‖ := by simp

theorem lengthScale_le_lengthScale_two_mul {z : ℂ} (hz : z ∈ originComplement) : lengthScale z ≤ lengthScale (2 * z) := by
  have h1 := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).1
  have h2 := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 (2 * z) (two_mul_mem_puncturedPlane hz)).2.1
  rw [norm_two_mul] at h2
  exact le_trans (le_min h1 (lengthScale_le_one z)) h2

theorem neg_cutoff_mul_log_norm_nonneg (z : ℂ) : 0 ≤ -(diskCutoff z * Real.log ‖z‖) := by
  obtain ⟨h0, h1, -, h3⟩ := cutoff_spec z
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [h3 h]; simp
  · have : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h.le
    nlinarith

theorem log_lengthScale (z : ℂ) : Real.log (lengthScale z) = diskCutoff z * Real.log ‖z‖ := by
  simp [lengthScale, Real.log_exp]

theorem abs_log_lengthScale_le_slowWeight (z : ℂ) : |Real.log (lengthScale z)| ≤ slowWeight z := by
  rw [log_lengthScale, abs_of_nonpos (by linarith [neg_cutoff_mul_log_norm_nonneg z])]
  unfold slowWeight
  have := Real.sqrt_nonneg (1 + ‖z‖ ^ 2); linarith

theorem slowWeight_two_mul_le (z : ℂ) : slowWeight (2 * z) ≤ 2 * slowWeight z := by
  have hs : √(1 + ‖2 * z‖ ^ 2) ≤ 2 * √(1 + ‖z‖ ^ 2) := by
    rw [norm_two_mul]
    have e : 2 * √(1 + ‖z‖ ^ 2) = √(4 * (1 + ‖z‖ ^ 2)) := by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z‖])
  have key : -(diskCutoff (2 * z) * Real.log ‖2 * z‖) ≤ -(diskCutoff z * Real.log ‖z‖) := by
    obtain ⟨a0, a1, -, -⟩ := cutoff_spec (2 * z)
    rcases le_or_gt 1 ‖2 * z‖ with h | h
    · have : 0 ≤ Real.log ‖2 * z‖ := Real.log_nonneg h
      have := neg_cutoff_mul_log_norm_nonneg z
      nlinarith
    · rw [norm_two_mul] at h ⊢
      have hz2 : ‖z‖ ≤ 1 / 2 := by linarith
      rw [(cutoff_spec z).2.2.1 hz2, one_mul]
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
      · rw [← h0]; simp
      · have hl : Real.log (2 * ‖z‖) < 0 := Real.log_neg (by positivity) h
        have hm : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
          Real.log_mul (by norm_num) h0.ne'
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (neg_nonneg.2 hl.le)]
  unfold slowWeight
  linarith [neg_cutoff_mul_log_norm_nonneg z]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_comp_two_mul_le {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (fun w => f (2 * w)) z ≤ 4 ^ k * scaledJetNormSq k f (2 * z) := by
  set g : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ 2 with hg
  have hgz : ∀ w, g w = 2 * w := fun w => rfl
  have hgn : ‖g‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    rw [hgz, norm_mul]; simp
  have hO : IsOpen (g ⁻¹' originComplement) := isOpen_puncturedPlane.preimage g.continuous
  have hzg : z ∈ g ⁻¹' originComplement := by
    show g z ∈ originComplement
    rw [hgz]; exact two_mul_mem_puncturedPlane hz
  have hD : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (fun w => f (2 * w)) z‖ ≤
      ‖iteratedFDeriv ℝ j f (2 * z)‖ * 2 ^ j := by
    intro j
    have e1 := g.iteratedFDerivWithin_comp_right hf isOpen_puncturedPlane.uniqueDiffOn hO.uniqueDiffOn hzg
      (i := j) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hO hzg, iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hzg] at e1
    have : (fun w => f (2 * w)) = f ∘ g := rfl
    rw [this, e1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hgz]
    gcongr
  unfold scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hp : lengthScale z ^ j ≤ lengthScale (2 * z) ^ j := pow_le_pow_left₀ (lengthScale_pos z).le (lengthScale_le_lengthScale_two_mul hz) j
  have h4 : (4:ℝ) ^ j ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hjk
  have a1 : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => f (2 * w)) z‖ :=
    mul_nonneg (pow_nonneg (lengthScale_pos z).le j) (norm_nonneg _)
  have a2 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => f (2 * w)) z‖ ≤
      2 ^ j * (lengthScale (2 * z) ^ j * ‖iteratedFDeriv ℝ j f (2 * z)‖) := by
    calc _ ≤ lengthScale (2 * z) ^ j * (‖iteratedFDeriv ℝ j f (2 * z)‖ * 2 ^ j) :=
          mul_le_mul hp (hD j) (norm_nonneg _) (pow_nonneg (lengthScale_pos _).le _)
      _ = _ := by ring
  have e4 : ((2:ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (lengthScale z ^ j * ‖iteratedFDeriv ℝ j (fun w => f (2 * w)) z‖) ^ 2
      ≤ (2 ^ j * (lengthScale (2 * z) ^ j * ‖iteratedFDeriv ℝ j f (2 * z)‖)) ^ 2 := pow_le_pow_left₀ a1 a2 2
    _ = 4 ^ j * (lengthScale (2 * z) ^ j * ‖iteratedFDeriv ℝ j f (2 * z)‖) ^ 2 := by rw [mul_pow, e4]
    _ ≤ 4 ^ k * (lengthScale (2 * z) ^ j * ‖iteratedFDeriv ℝ j f (2 * z)‖) ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
end

section
variable [Fact ScaledJetCalculus]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_congr {f g : ℂ → A} (h : Set.EqOn f g originComplement) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k f z = scaledJetNormSq k g z :=
  ((Fact.out : ScaledJetCalculus) A A A k).2.1 f g z (Filter.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) h)

theorem exists_scaledJetNormSq_mul_le (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f g : ℂ → ℝ, ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement →
    ∀ z ∈ originComplement, scaledJetNormSq k (fun w => f w * g w) z ≤ C * (scaledJetNormSq k f z * scaledJetNormSq k g z) := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.1 (ContinuousLinearMap.mul ℝ ℝ)
  refine ⟨|C| * (k + 1), by positivity, fun f g hf hg z hz => ?_⟩
  have h1 := hC f g hf hg z hz
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have hS : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z ≤ (k + 1) * (scaledJetNormSq k f z * scaledJetNormSq k g z) := by
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq k f z * scaledJetNormSq k g z :=
          Finset.sum_le_sum fun i hi => mul_le_mul (scaledJetNormSq_mono (by simp at hi; omega) f z)
            (scaledJetNormSq_mono (by omega) g z) (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
      _ = _ := by simp
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc _ ≤ C * _ := h1
    _ ≤ |C| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hS0
    _ ≤ |C| * ((k + 1) * (scaledJetNormSq k f z * scaledJetNormSq k g z)) := mul_le_mul_of_nonneg_left hS (abs_nonneg C)
    _ = _ := by ring
end

end WeightCalculus
end MonopoleEquations
