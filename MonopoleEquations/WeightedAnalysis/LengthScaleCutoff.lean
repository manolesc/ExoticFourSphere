import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricWeights
open WeightedPuncturedPlane

theorem scaledJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (c : A) (z : ℂ) :
    scaledJetNormSq k (fun _ => c) z = ‖c‖ ^ 2 := by
  unfold scaledJetNormSq
  rw [Finset.sum_range_succ']
  simp [iteratedFDeriv_const_of_ne, norm_iteratedFDeriv_zero]

theorem exists_nonneg_bound_abs_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ t, |t| ≤ T → |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|M|, abs_nonneg _, fun t ht => ?_⟩
  have := hM t ⟨(abs_le.1 ht).1, (abs_le.1 ht).2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_abs_self M)

section
variable [Fact ScaleFunctionsProperties]
theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem cutoff_mem_unitInterval_and_eq_one_or_zero (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0) :=
  (Fact.out : ScaleFunctionsProperties).2.1 z
theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem lengthScale_le_one (z : ℂ) : lengthScale z ≤ 1 := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.1
theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_pos (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)
theorem cutoff_neg (z : ℂ) : diskCutoff (-z) = diskCutoff z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.1
theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.1
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.1
theorem lengthScale_eq_one_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : lengthScale z = 1 := (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 h).1
theorem lengthScale_eq_norm_of_norm_le_half {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ ≤ 1 / 2) : lengthScale z = ‖z‖ :=
  (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 h).1
theorem isWeight_lengthScale : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isWeight_slowWeight : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1

theorem exists_scaledJetNormSq_le_of_hasCompactSupport {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ z, scaledJetNormSq k h z ≤ K := by
  have hb : ∀ j : ℕ, ∃ B, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ B := by
    intro j
    have hcj := hc.iteratedFDeriv (𝕜 := ℝ) j
    have hcont : Continuous (iteratedFDeriv ℝ j h) :=
      hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨B, hB⟩ := hcj.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨|B|, abs_nonneg _, fun z => ?_⟩
    by_cases hz : z ∈ tsupport (iteratedFDeriv ℝ j h)
    · exact (hB z hz).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact abs_nonneg _
  choose B hB0 hB using hb
  refine ⟨∑ j ∈ Finset.range (k + 1), B j ^ 2, Finset.sum_nonneg fun j _ => sq_nonneg _, fun z => ?_⟩
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have he0 : 0 ≤ lengthScale z ^ j := pow_nonneg (lengthScale_pos z).le j
  have he1 : lengthScale z ^ j ≤ 1 := pow_le_one₀ (lengthScale_pos z).le (lengthScale_le_one z)
  have h1 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j h z‖ ≤ B j := by
    calc _ ≤ 1 * B j := mul_le_mul he1 (hB j z) (norm_nonneg _) zero_le_one
      _ = B j := one_mul _
  exact pow_le_pow_left₀ (by positivity) h1 2
end

theorem iteratedDeriv_const_sub_mul (f : ℂ → ℝ) (b : ℝ → ℝ) (h : ℂ → ℝ) (i : ℕ) (t : ℝ) (w : ℂ) :
    iteratedDeriv i (fun s => f w - b s * h w) t =
      (if i = 0 then f w else 0) + -(iteratedDeriv i b t) * h w := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; simp; ring
  · rw [iteratedDeriv_const_sub hi, if_neg hi.ne']
    rw [zero_add]
    have e : (-fun s => b s * h w) = fun s => -(b s * h w) := rfl
    rw [e, iteratedDeriv_fun_neg, iteratedDeriv_mul_const_field]
    ring

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

theorem isWeightFamily_sub_mul {f : ℂ → ℝ} {b : ℝ → ℝ} {h : ℂ → ℝ} (hf : IsWeight f)
    (hb : ContDiff ℝ ∞ b) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hpos : ∀ t z, 1 ≤ f z - b t * h z) {c : ℝ} (hdom : ∀ t z, f z ≤ c * (f z - b t * h z)) :
    IsWeightFamily fun t z => f z - b t * h z := by
  refine ⟨(hf.contDiffOn.comp contDiffOn_snd (fun q hq => hq.2)).sub
    (((hb.comp contDiff_fst).mul (hh.comp contDiff_snd)).contDiffOn),
    fun t z _ => lt_of_lt_of_le one_pos (hpos t z), fun i k T => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.scaledJetNormSq_le_sq k
  obtain ⟨K, hK0, hK⟩ := exists_scaledJetNormSq_le_of_hasCompactSupport hh hc k
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_abs_of_continuous (hb.continuous_iteratedDeriv i (by exact_mod_cast le_top)) T
  refine ⟨2 * |Cf| * c ^ 2 + 2 * M ^ 2 * K, fun t ht z hz => ?_⟩
  set g0 : ℂ → ℝ := if i = 0 then f else 0 with hg0
  set d := iteratedDeriv i b t with hd
  have e : (fun w => iteratedDeriv i (fun s => f w - b s * h w) t) = g0 + (-d) • h := by
    funext w
    rw [iteratedDeriv_const_sub_mul]
    by_cases hi : i = 0
    · subst hi; simp [hg0, smul_eq_mul, hd]
    · simp only [hg0, hi, if_false, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_add]
      rw [hd]
  rw [e]
  have hg0s : ContDiffOn ℝ ∞ g0 originComplement := by
    by_cases hi : i = 0
    · rw [hg0, if_pos hi]; exact hf.contDiffOn
    · rw [hg0, if_neg hi]; exact contDiffOn_const
  have hhs : ContDiffOn ℝ ∞ h originComplement := hh.contDiffOn
  have hs2 : ContDiffOn ℝ ∞ ((-d) • h) originComplement := hhs.const_smul (-d)
  have j1 := scaledJetNormSq_add_le hg0s hs2 k hz
  rw [scaledJetNormSq_smul hhs (-d) k hz] at j1
  have jg : scaledJetNormSq k g0 z ≤ |Cf| * f z ^ 2 := by
    by_cases hi : i = 0
    · rw [hg0, if_pos hi]
      exact (hCf z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    · rw [hg0, if_neg hi]
      have : scaledJetNormSq k (0 : ℂ → ℝ) z = 0 := by
        rw [show (0 : ℂ → ℝ) = fun _ => (0:ℝ) from rfl, scaledJetNormSq_const]; simp
      rw [this]; positivity
  set P := f z - b t * h z with hP
  have hP1 : 1 ≤ P := hpos t z
  have hf0 : 0 < f z := hf.pos z hz
  have hfP : f z ^ 2 ≤ c ^ 2 * P ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hf0.le (hdom t z) 2
  have hdM : d ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM t ht) 2
  have hX : 1 ≤ slowWeight z ^ (2 * i) := one_le_pow₀ (one_le_slowWeight z)
  have hY : 1 ≤ P ^ 2 := by nlinarith
  have hjK := hK z
  have hjn := scaledJetNormSq_nonneg k h z
  have hc0 : 0 ≤ |Cf| := abs_nonneg _
  have a1 : |Cf| * f z ^ 2 ≤ |Cf| * c ^ 2 * (slowWeight z ^ (2 * i) * P ^ 2) := by
    have : f z ^ 2 ≤ c ^ 2 * (slowWeight z ^ (2 * i) * P ^ 2) := by
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hX) hc2]
    calc _ ≤ |Cf| * (c ^ 2 * (slowWeight z ^ (2 * i) * P ^ 2)) := mul_le_mul_of_nonneg_left this hc0
      _ = _ := by ring
  have a2 : (-d) ^ 2 * scaledJetNormSq k h z ≤ M ^ 2 * K * (slowWeight z ^ (2 * i) * P ^ 2) := by
    rw [neg_sq]
    have hXY : 1 ≤ slowWeight z ^ (2 * i) * P ^ 2 := by nlinarith
    calc d ^ 2 * scaledJetNormSq k h z ≤ M ^ 2 * K := mul_le_mul hdM hjK hjn (sq_nonneg _)
      _ ≤ M ^ 2 * K * (slowWeight z ^ (2 * i) * P ^ 2) := le_mul_of_one_le_right (by positivity) hXY
  show scaledJetNormSq k (g0 + (-d) • h) z ≤ (2 * |Cf| * c ^ 2 + 2 * M ^ 2 * K) * slowWeight z ^ (2 * i) * P ^ 2
  nlinarith
end

end WarpedMetricWeights
end MonopoleEquations
