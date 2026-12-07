import MonopoleEquations.WeightedAnalysis.ParametrizedWeightFamilies
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

theorem exists_iteratedDeriv_exp_mul_eq_sum (H : ℂ → ℝ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (i : ℕ) :
    ∃ c : ℕ → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (c l)) ∧ ∀ z,
      iteratedDeriv i (fun s => Real.exp (a s * H z)) =
        fun t => ∑ l ∈ Finset.range (i + 1), c l t * H z ^ l * Real.exp (a t * H z) := by
  induction i with
  | zero =>
    refine ⟨fun l _ => if l = 0 then 1 else 0, fun l => contDiff_const, fun z => ?_⟩
    funext t; simp
  | succ i ih =>
    obtain ⟨c, hc, hf⟩ := ih
    refine ⟨fun l t => (if l < i + 1 then deriv (c l) t else 0) +
      (if l = 0 then 0 else deriv a t * c (l - 1) t), fun l => ?_, fun z => ?_⟩
    · have h1 : ContDiff ℝ ∞ (fun t => if l < i + 1 then deriv (c l) t else 0) := by
        by_cases h : l < i + 1
        · simp only [h, if_true]; exact (contDiff_infty_iff_deriv.1 (hc l)).2
        · simp only [h, if_false]; exact contDiff_const
      have h2 : ContDiff ℝ ∞ (fun t => if l = 0 then 0 else deriv a t * c (l - 1) t) := by
        by_cases h : l = 0
        · simp only [h, if_true]; exact contDiff_const
        · simp only [h, if_false]; exact (contDiff_infty_iff_deriv.1 ha).2.mul (hc _)
      exact h1.add h2
    · rw [iteratedDeriv_succ, hf z]
      funext t
      have hd : ∀ l, HasDerivAt (fun t => c l t * H z ^ l * Real.exp (a t * H z))
          (deriv (c l) t * H z ^ l * Real.exp (a t * H z) +
            c l t * H z ^ l * (Real.exp (a t * H z) * (deriv a t * H z))) t := by
        intro l
        have h1 : HasDerivAt (c l) (deriv (c l) t) t :=
          ((hc l).differentiable (by simp) t).hasDerivAt
        have h2 : HasDerivAt a (deriv a t) t := (ha.differentiable (by simp) t).hasDerivAt
        have h3 : HasDerivAt (fun t => Real.exp (a t * H z))
            (Real.exp (a t * H z) * (deriv a t * H z)) t := (h2.mul_const (H z)).exp
        exact (h1.mul_const (H z ^ l)).mul h3
      refine ((HasDerivAt.fun_sum (u := Finset.range (i + 1)) fun l _ => hd l).deriv).trans ?_
      beta_reduce
      have eA : ∑ l ∈ Finset.range (i + 1 + 1), (if l < i + 1 then deriv (c l) t else 0) *
          H z ^ l * Real.exp (a t * H z) =
          ∑ l ∈ Finset.range (i + 1), deriv (c l) t * H z ^ l * Real.exp (a t * H z) := by
        rw [Finset.sum_range_succ, if_neg (lt_irrefl _), zero_mul, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun l hl => by rw [if_pos (Finset.mem_range.1 hl)]
      have eB : ∑ l ∈ Finset.range (i + 1 + 1), (if l = 0 then 0 else deriv a t * c (l - 1) t) *
          H z ^ l * Real.exp (a t * H z) =
          ∑ l ∈ Finset.range (i + 1), c l t * H z ^ l * (Real.exp (a t * H z) * (deriv a t * H z)) := by
        rw [Finset.sum_range_succ', if_pos rfl, zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel]
        ring
      simp only [add_mul, Finset.sum_add_distrib]
      rw [eA, eB]

theorem exists_abs_le_of_continuous_of_abs_le {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ t, |t| ≤ T → |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|M|, abs_nonneg _, fun t ht => ?_⟩
  have := hM t ⟨(abs_le.1 ht).1, (abs_le.1 ht).2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_abs_self M)

variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

section
variable {H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H originComplement) (hHr : ∀ z ∈ originComplement, |H z| ≤ slowWeight z)
  (hb : ∀ k, ∃ B, ∀ i, ∀ z ∈ originComplement, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ H w (coordDirection i)) z ≤ B)
include hH hHr hb

theorem exists_scaledJetNormSq_le_slowWeight_sq (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ z ∈ originComplement, scaledJetNormSq k H z ≤ K * slowWeight z ^ 2 := by
  obtain ⟨Cd, hCd⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.1
  obtain ⟨B, hB⟩ := hb k
  refine ⟨|Cd| * (1 + 2 * |B|), by positivity, fun z hz => ?_⟩
  have h1 := scaledJetNormSq_mono (Nat.le_succ k) H z
  have h2 := (hCd H hH z hz).2.2
  rw [Fin.sum_univ_two, Real.norm_eq_abs] at h2
  have hr := one_le_slowWeight z
  have hH2 : |H z| ^ 2 ≤ slowWeight z ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hHr z hz) 2
  set J0 := scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ H w (coordDirection 0)) z
  set J1 := scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ H w (coordDirection 1)) z
  have b0 : J0 ≤ |B| := (hB 0 z hz).trans (le_abs_self B)
  have b1 : J1 ≤ |B| := (hB 1 z hz).trans (le_abs_self B)
  have j0 : 0 ≤ J0 := scaledJetNormSq_nonneg _ _ _
  have j1 : 0 ≤ J1 := scaledJetNormSq_nonneg _ _ _
  have hr2 : 1 ≤ slowWeight z ^ 2 := by nlinarith
  have hX : |H z| ^ 2 + (J0 + J1) ≤ (1 + 2 * |B|) * slowWeight z ^ 2 := by
    nlinarith [mul_nonneg (abs_nonneg B) (sub_nonneg.2 hr2)]
  calc scaledJetNormSq k H z ≤ scaledJetNormSq (k + 1) H z := h1
    _ ≤ Cd * (|H z| ^ 2 + (J0 + J1)) := h2
    _ ≤ |Cd| * (|H z| ^ 2 + (J0 + J1)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |Cd| * ((1 + 2 * |B|) * slowWeight z ^ 2) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    _ = _ := by ring

theorem exists_scaledJetNormSq_pow_le_slowWeight_pow (k : ℕ) : ∀ l : ℕ, ∃ K, 0 ≤ K ∧ ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => H w ^ l) z ≤ K * slowWeight z ^ (2 * l) := by
  obtain ⟨K1, hK10, hK1⟩ := exists_scaledJetNormSq_le_slowWeight_sq hH hHr hb k
  obtain ⟨Cm, hCm0, hCm⟩ := exists_scaledJetNormSq_mul_le k
  intro l
  induction l with
  | zero => exact ⟨1, zero_le_one, fun z hz => by simp [scaledJetNormSq_const]⟩
  | succ l ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨Cm * (K1 * K), by positivity, fun z hz => ?_⟩
    have e : (fun w => H w ^ (l + 1)) = fun w => H w * H w ^ l := by funext w; ring
    rw [e]
    calc _ ≤ Cm * (scaledJetNormSq k H z * scaledJetNormSq k (fun w => H w ^ l) z) := hCm H _ hH (hH.pow l) z hz
      _ ≤ Cm * ((K1 * slowWeight z ^ 2) * (K * slowWeight z ^ (2 * l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hK1 z hz) (hK z hz) (scaledJetNormSq_nonneg _ _ _)
          (mul_nonneg hK10 (sq_nonneg _))) hCm0
      _ = _ := by rw [show 2 * (l + 1) = 2 + 2 * l by ring, pow_add]; ring

theorem isWeightFamily_exp_mul {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : IsWeightFamily fun t z => Real.exp (a t * H z) := by
  refine ⟨((ha.comp contDiff_fst).contDiffOn.mul (hH.comp contDiffOn_snd fun q hq => hq.2)).exp,
    fun t z _ => Real.exp_pos _, fun i k T => ?_⟩
  obtain ⟨c, hc, hf⟩ := exists_iteratedDeriv_exp_mul_eq_sum H ha i
  obtain ⟨A, hA0, hA⟩ := exists_abs_le_of_continuous_of_abs_le ha.continuous T
  obtain ⟨CE, hCE0, hCE⟩ := exists_scaledJetNormSq_exp_mul_le_sq hH hb A k
  obtain ⟨Cm, hCm0, hCm⟩ := exists_scaledJetNormSq_mul_le k
  choose KH hKH0 hKH using exists_scaledJetNormSq_pow_le_slowWeight_pow hH hHr hb k
  choose Mc hMc0 hMc using fun l => exists_abs_le_of_continuous_of_abs_le (hc l).continuous T
  refine ⟨2 ^ (i + 1) * ∑ l ∈ Finset.range (i + 1), Mc l ^ 2 * (Cm * (KH l * CE)),
    fun t ht z hz => ?_⟩
  show scaledJetNormSq k (fun w => iteratedDeriv i (fun s => Real.exp (a s * H w)) t) z ≤
    _ * slowWeight z ^ (2 * i) * Real.exp (a t * H z) ^ 2
  have e : (fun w => iteratedDeriv i (fun s => Real.exp (a s * H w)) t) = fun w =>
      ∑ l ∈ Finset.range (i + 1), c l t * H w ^ l * Real.exp (a t * H w) := by
    funext w; rw [hf w]
  rw [e]
  have hE : ContDiffOn ℝ ∞ (fun w => Real.exp (a t * H w)) originComplement := (contDiffOn_const.mul hH).exp
  have hsm : ∀ l, ContDiffOn ℝ ∞ (fun w => H w ^ l * Real.exp (a t * H w)) originComplement :=
    fun l => (hH.pow l).mul hE
  have hterm : ∀ l ∈ Finset.range (i + 1),
      scaledJetNormSq k (fun w => c l t * H w ^ l * Real.exp (a t * H w)) z ≤
      Mc l ^ 2 * (Cm * (KH l * CE)) * (slowWeight z ^ (2 * i) * Real.exp (a t * H z) ^ 2) := by
    intro l hl
    have hli : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have e2 : (fun w => c l t * H w ^ l * Real.exp (a t * H w)) =
        c l t • fun w => H w ^ l * Real.exp (a t * H w) := by
      funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e2, scaledJetNormSq_smul (hsm l) _ k hz]
    have a1 := hCm _ _ (hH.pow l) hE z hz
    have a2 := hKH l z hz
    have a3 := hCE (a t) (hA t ht) z hz
    have hc2 : c l t ^ 2 ≤ Mc l ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMc l t ht) 2
    have hr : slowWeight z ^ (2 * l) ≤ slowWeight z ^ (2 * i) := pow_le_pow_right₀ (one_le_slowWeight z) (by omega)
    have a4 : scaledJetNormSq k (fun w => H w ^ l * Real.exp (a t * H w)) z ≤
        Cm * (KH l * CE) * (slowWeight z ^ (2 * i) * Real.exp (a t * H z) ^ 2) := by
      calc _ ≤ Cm * (scaledJetNormSq k (fun w => H w ^ l) z * scaledJetNormSq k (fun w => Real.exp (a t * H w)) z) := a1
        _ ≤ Cm * ((KH l * slowWeight z ^ (2 * i)) * (CE * Real.exp (a t * H z) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (a2.trans (mul_le_mul_of_nonneg_left hr (hKH0 l)))
            a3 (scaledJetNormSq_nonneg _ _ _) (mul_nonneg (hKH0 l) (pow_nonneg (slowWeight_pos z).le _))) hCm0
        _ = _ := by ring
    calc _ ≤ Mc l ^ 2 * (Cm * (KH l * CE) * (slowWeight z ^ (2 * i) * Real.exp (a t * H z) ^ 2)) :=
          mul_le_mul hc2 a4 (scaledJetNormSq_nonneg _ _ _) (sq_nonneg _)
      _ = _ := by ring
  calc _ ≤ 2 ^ (Finset.range (i + 1)).card * ∑ l ∈ Finset.range (i + 1),
        scaledJetNormSq k (fun w => c l t * H w ^ l * Real.exp (a t * H w)) z :=
        scaledJetNormSq_sum_le _ (fun l w => c l t * H w ^ l * Real.exp (a t * H w))
          (fun l _ => (contDiffOn_const.mul (hH.pow l)).mul hE) k hz
    _ ≤ 2 ^ (i + 1) * ∑ l ∈ Finset.range (i + 1), Mc l ^ 2 * (Cm * (KH l * CE)) *
          (slowWeight z ^ (2 * i) * Real.exp (a t * H z) ^ 2) := by
        rw [Finset.card_range]; gcongr with l hl; exact hterm l hl
    _ = _ := by rw [← Finset.sum_mul]; ring
end

theorem isWeightFamily_lengthScale_rpow {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : IsWeightFamily fun t z => lengthScale z ^ a t := by
  have hH : ContDiffOn ℝ ∞ (fun w => Real.log (lengthScale w)) originComplement :=
    isWeight_lengthScale.contDiffOn.log fun w _ => (lengthScale_pos w).ne'
  have e : (fun t z => lengthScale z ^ a t) = fun t z => Real.exp (a t * Real.log (lengthScale z)) := by
    funext t z; rw [Real.rpow_def_of_pos (lengthScale_pos z), mul_comm]
  rw [e]
  exact isWeightFamily_exp_mul hH (fun z _ => abs_log_lengthScale_le_slowWeight z) (exists_scaledJetNormSq_scaledDeriv_log_le isWeight_lengthScale) ha

theorem isWeightFamily_lengthScale_two_mul_rpow {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsWeightFamily fun t z => lengthScale (2 * z) ^ a t :=
  isWeightFamily_comp_two_mul (isWeightFamily_lengthScale_rpow ha)

end WeightCalculus
end MonopoleEquations
