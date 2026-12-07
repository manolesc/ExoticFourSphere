import MonopoleEquations.WeightedAnalysis.HyperbolicWeights
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

theorem contDiff_eval_of_contDiffOn_prod {F : ℝ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2) (Set.univ ×ˢ originComplement)) {w : ℂ} (hw : w ∈ originComplement) :
    ContDiff ℝ ∞ (fun s => F s w) := by
  rw [← contDiffOn_univ]
  exact hF.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun s _ => ⟨Set.mem_univ _, hw⟩)

theorem contDiffOn_of_contDiffOn_prod {F : ℝ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2) (Set.univ ×ˢ originComplement)) (t : ℝ) :
    ContDiffOn ℝ ∞ (F t) originComplement :=
  hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun w hw => ⟨Set.mem_univ _, hw⟩)

theorem contDiffOn_iteratedDeriv_param_of_contDiffOn_prod (j : ℕ) : ∀ {F : ℝ → ℂ → ℝ},
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2) (Set.univ ×ˢ originComplement) →
    ∀ t, ContDiffOn ℝ ∞ (fun w => iteratedDeriv j (fun s => F s w) t) originComplement := by
  induction j with
  | zero => intro F hF t; simpa using contDiffOn_of_contDiffOn_prod hF t
  | succ j ih =>
    intro F hF t
    have hO : IsOpen (Set.univ ×ˢ originComplement : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_puncturedPlane
    let G : ℝ × ℂ → ℝ := fun q => F q.1 q.2
    let F' : ℝ → ℂ → ℝ := fun s w => fderiv ℝ G (s, w) ((1 : ℝ), (0 : ℂ))
    have hF' : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => F' q.1 q.2) (Set.univ ×ˢ originComplement) :=
      (hF.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    refine (ih hF' t).congr fun w hw => ?_
    rw [iteratedDeriv_succ']
    congr 1
    funext s
    have hmem : (s, w) ∈ (Set.univ ×ˢ originComplement : Set (ℝ × ℂ)) := ⟨Set.mem_univ _, hw⟩
    have hd : DifferentiableAt ℝ G (s, w) :=
      (hF.differentiableOn (by simp) _ hmem).differentiableAt (hO.mem_nhds hmem)
    have hp : HasDerivAt (fun s : ℝ => (s, w)) ((1 : ℝ), (0 : ℂ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
    exact (hd.hasFDerivAt.comp_hasDerivAt s hp).deriv

variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

theorem isWeightFamily_const {m : ℂ → ℝ} (hm : IsWeight m) : IsWeightFamily fun _ => m := by
  refine ⟨hm.contDiffOn.comp contDiffOn_snd (fun q hq => hq.2), fun _ z hz => hm.pos z hz, fun i k T => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_scaledJetNormSq_le_sq_of_isWeight hm k
  refine ⟨C, fun t _ z hz => ?_⟩
  by_cases h : i = 0
  · subst h
    have e : (fun w => iteratedDeriv 0 (fun _ : ℝ => m w) t) = m := by funext w; simp
    rw [e, Nat.mul_zero, pow_zero, mul_one]; exact hC z hz
  · have e : (fun w => iteratedDeriv i (fun _ : ℝ => m w) t) = fun _ => (0:ℝ) := by
      funext w; rw [iteratedDeriv_const, if_neg h]
    rw [e, scaledJetNormSq_const, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg hC0 (pow_nonneg (slowWeight_pos z).le _)) (sq_nonneg _)

theorem isWeight_of_isWeightFamily {m : ℝ → ℂ → ℝ} (hm : IsWeightFamily m) (t : ℝ) : IsWeight (m t) := by
  refine ⟨contDiffOn_of_contDiffOn_prod hm.contDiffOn t, hm.pos t, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hm.scaledJetNormSq_iteratedDeriv_le 0 k |t|
  refine ⟨C, fun z hz => ?_⟩
  have := hC t le_rfl z hz
  simpa using this

theorem isWeightFamily_mul {m m' : ℝ → ℂ → ℝ} (hm : IsWeightFamily m) (hm' : IsWeightFamily m') :
    IsWeightFamily fun t z => m t z * m' t z := by
  refine ⟨hm.contDiffOn.mul hm'.contDiffOn, fun t z hz => mul_pos (hm.pos t z hz) (hm'.pos t z hz),
    fun i k T => ?_⟩
  choose C1 hC1 using fun j => hm.scaledJetNormSq_iteratedDeriv_le j k T
  choose C2 hC2 using fun j => hm'.scaledJetNormSq_iteratedDeriv_le j k T
  obtain ⟨Cm, hCm0, hCm⟩ := exists_scaledJetNormSq_mul_le k
  refine ⟨2 ^ (i + 1) * ∑ j ∈ Finset.range (i + 1),
    ((i.choose j : ℝ) ^ 2 * (Cm * (|C1 j| * |C2 (i - j)|))), fun t ht z hz => ?_⟩
  show scaledJetNormSq k (fun w => iteratedDeriv i (fun s => m s w * m' s w) t) z ≤ _ * slowWeight z ^ (2 * i) *
    (m t z * m' t z) ^ 2
  have hL : ∀ w ∈ originComplement, iteratedDeriv i (fun s => m s w * m' s w) t = ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * iteratedDeriv j (fun s => m s w) t * iteratedDeriv (i - j) (fun s => m' s w) t := by
    intro w hw
    exact iteratedDeriv_fun_mul ((contDiff_eval_of_contDiffOn_prod hm.contDiffOn hw).contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_eval_of_contDiffOn_prod hm'.contDiffOn hw).contDiffAt.of_le (by exact_mod_cast le_top))
  have hD1 : ∀ j, ContDiffOn ℝ ∞ (fun w => iteratedDeriv j (fun s => m s w) t) originComplement :=
    fun j => contDiffOn_iteratedDeriv_param_of_contDiffOn_prod j hm.contDiffOn t
  have hD2 : ∀ j, ContDiffOn ℝ ∞ (fun w => iteratedDeriv j (fun s => m' s w) t) originComplement :=
    fun j => contDiffOn_iteratedDeriv_param_of_contDiffOn_prod j hm'.contDiffOn t
  rw [scaledJetNormSq_congr (g := fun w => ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
    iteratedDeriv j (fun s => m s w) t * iteratedDeriv (i - j) (fun s => m' s w) t)
    (fun w hw => hL w hw) k hz]
  have hterm : ∀ j ∈ Finset.range (i + 1), scaledJetNormSq k (fun w => (i.choose j : ℝ) *
      iteratedDeriv j (fun s => m s w) t * iteratedDeriv (i - j) (fun s => m' s w) t) z ≤
      ((i.choose j : ℝ) ^ 2 * (Cm * (|C1 j| * |C2 (i - j)|))) *
        (slowWeight z ^ (2 * i) * (m t z * m' t z) ^ 2) := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e : (fun w => (i.choose j : ℝ) * iteratedDeriv j (fun s => m s w) t *
        iteratedDeriv (i - j) (fun s => m' s w) t) = (i.choose j : ℝ) • fun w =>
        iteratedDeriv j (fun s => m s w) t * iteratedDeriv (i - j) (fun s => m' s w) t := by
      funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, scaledJetNormSq_smul ((hD1 j).mul (hD2 (i - j))) _ k hz]
    have a1 := hCm _ _ (hD1 j) (hD2 (i - j)) z hz
    have hr0 : ∀ n : ℕ, 0 ≤ slowWeight z ^ n := fun n => pow_nonneg (slowWeight_pos z).le n
    have b1 : scaledJetNormSq k (fun w => iteratedDeriv j (fun s => m s w) t) z ≤
        |C1 j| * slowWeight z ^ (2 * j) * m t z ^ 2 := (hC1 j t ht z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hr0 _)) (sq_nonneg _))
    have b2 : scaledJetNormSq k (fun w => iteratedDeriv (i - j) (fun s => m' s w) t) z ≤
        |C2 (i - j)| * slowWeight z ^ (2 * (i - j)) * m' t z ^ 2 := (hC2 (i - j) t ht z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hr0 _)) (sq_nonneg _))
    have hr : slowWeight z ^ (2 * j) * slowWeight z ^ (2 * (i - j)) = slowWeight z ^ (2 * i) := by
      rw [← pow_add]; congr 1; omega
    have a2 : scaledJetNormSq k (fun w => iteratedDeriv j (fun s => m s w) t *
        iteratedDeriv (i - j) (fun s => m' s w) t) z ≤
        Cm * (|C1 j| * |C2 (i - j)|) * (slowWeight z ^ (2 * i) * (m t z * m' t z) ^ 2) := by
      calc _ ≤ _ := a1
        _ ≤ Cm * ((|C1 j| * slowWeight z ^ (2 * j) * m t z ^ 2) *
              (|C2 (i - j)| * slowWeight z ^ (2 * (i - j)) * m' t z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (scaledJetNormSq_nonneg _ _ _)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (hr0 _)) (sq_nonneg _))) hCm0
        _ = Cm * (|C1 j| * |C2 (i - j)|) *
              ((slowWeight z ^ (2 * j) * slowWeight z ^ (2 * (i - j))) * (m t z * m' t z) ^ 2) := by ring
        _ = _ := by rw [hr]
    calc _ ≤ (i.choose j : ℝ) ^ 2 * (Cm * (|C1 j| * |C2 (i - j)|) *
          (slowWeight z ^ (2 * i) * (m t z * m' t z) ^ 2)) := mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ = _ := by ring
  calc _ ≤ 2 ^ (Finset.range (i + 1)).card * ∑ j ∈ Finset.range (i + 1),
        scaledJetNormSq k (fun w => (i.choose j : ℝ) * iteratedDeriv j (fun s => m s w) t *
          iteratedDeriv (i - j) (fun s => m' s w) t) z :=
        scaledJetNormSq_sum_le _ (fun j w => (i.choose j : ℝ) * iteratedDeriv j (fun s => m s w) t *
          iteratedDeriv (i - j) (fun s => m' s w) t)
          (fun j _ => (contDiffOn_const.mul (hD1 j)).mul (hD2 (i - j))) k hz
    _ ≤ 2 ^ (i + 1) * ∑ j ∈ Finset.range (i + 1), ((i.choose j : ℝ) ^ 2 *
          (Cm * (|C1 j| * |C2 (i - j)|))) * (slowWeight z ^ (2 * i) * (m t z * m' t z) ^ 2) := by
        rw [Finset.card_range]; gcongr with j hj; exact hterm j hj
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem isWeightFamily_comp_two_mul {m : ℝ → ℂ → ℝ} (hm : IsWeightFamily m) : IsWeightFamily fun t z => m t (2 * z) := by
  have hmap : Set.MapsTo (fun q : ℝ × ℂ => (q.1, 2 * q.2)) (Set.univ ×ˢ originComplement) (Set.univ ×ˢ originComplement) :=
    fun q hq => ⟨Set.mem_univ _, two_mul_mem_puncturedPlane hq.2⟩
  refine ⟨hm.contDiffOn.comp ((contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn) hmap,
    fun t z hz => hm.pos t _ (two_mul_mem_puncturedPlane hz), fun i k T => ?_⟩
  obtain ⟨C, hC⟩ := hm.scaledJetNormSq_iteratedDeriv_le i k T
  refine ⟨4 ^ k * (|C| * 4 ^ i), fun t ht z hz => ?_⟩
  show scaledJetNormSq k (fun w => iteratedDeriv i (fun s => m s (2 * w)) t) z ≤
    4 ^ k * (|C| * 4 ^ i) * slowWeight z ^ (2 * i) * m t (2 * z) ^ 2
  have h1 := scaledJetNormSq_comp_two_mul_le (contDiffOn_iteratedDeriv_param_of_contDiffOn_prod i hm.contDiffOn t) k hz
  have h2 := (hC t ht (2 * z) (two_mul_mem_puncturedPlane hz)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (slowWeight_pos _).le _)) (sq_nonneg _))
  have h3 : slowWeight (2 * z) ^ (2 * i) ≤ 4 ^ i * slowWeight z ^ (2 * i) := by
    calc slowWeight (2 * z) ^ (2 * i) ≤ (2 * slowWeight z) ^ (2 * i) :=
          pow_le_pow_left₀ (slowWeight_pos _).le (slowWeight_two_mul_le z) _
      _ = _ := by rw [mul_pow, pow_mul]; norm_num
  calc _ ≤ 4 ^ k * scaledJetNormSq k (fun w => iteratedDeriv i (fun s => m s w) t) (2 * z) := h1
    _ ≤ 4 ^ k * (|C| * slowWeight (2 * z) ^ (2 * i) * m t (2 * z) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 ^ k * (|C| * (4 ^ i * slowWeight z ^ (2 * i)) * m t (2 * z) ^ 2) := by gcongr
    _ = _ := by ring

end WeightCalculus
end MonopoleEquations
