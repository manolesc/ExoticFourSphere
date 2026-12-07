import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleCutoff

def rescaledBump (b : ContDiffBump (0 : RealFourSpace)) (t : ℝ) (a y : RealFourSpace) : ℝ := b (t⁻¹ • (y - a))

theorem contDiff_rescaledBump (b : ContDiffBump (0 : RealFourSpace)) (t : ℝ) (a : RealFourSpace) :
    ContDiff ℝ ∞ (rescaledBump b t a) := by
  unfold rescaledBump
  exact b.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun y : RealFourSpace => t⁻¹ • (y - a))

theorem rescaledBump_mem_Icc (b : ContDiffBump (0 : RealFourSpace)) (t : ℝ) (a y : RealFourSpace) :
    0 ≤ rescaledBump b t a y ∧ rescaledBump b t a y ≤ 1 := ⟨b.nonneg, b.le_one⟩

theorem fderiv_rescaledBump (b : ContDiffBump (0 : RealFourSpace)) (t : ℝ) (a y : RealFourSpace) :
    fderiv ℝ (rescaledBump b t a) y = t⁻¹ • fderiv ℝ b (t⁻¹ • (y - a)) := by
  have h1 : HasFDerivAt (fun y : RealFourSpace => t⁻¹ • (y - a)) (t⁻¹ • ContinuousLinearMap.id ℝ RealFourSpace) y :=
    ((hasFDerivAt_id y).sub_const a).const_smul t⁻¹
  have h2 : HasFDerivAt b (fderiv ℝ b (t⁻¹ • (y - a))) (t⁻¹ • (y - a)) :=
    ((b.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp y h1
  have : rescaledBump b t a = b ∘ fun y : RealFourSpace => t⁻¹ • (y - a) := rfl
  rw [this, h3.fderiv]
  ext v
  simp

theorem norm_fderiv_rescaledBump_pow_four (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) (a y : RealFourSpace) :
    ‖fderiv ℝ (rescaledBump b t a) y‖ ^ 4 = (t ^ 4)⁻¹ * ‖fderiv ℝ b (t⁻¹ • (y - a))‖ ^ 4 := by
  rw [fderiv_rescaledBump, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow, inv_pow]

theorem dist_smul_sub_zero {t : ℝ} (ht : 0 < t) (a y : RealFourSpace) :
    dist (t⁻¹ • (y - a)) (0 : RealFourSpace) = t⁻¹ * dist y a := by
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), dist_eq_norm]

theorem rescaledBump_eq_zero_of_le_dist (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) {a y : RealFourSpace}
    (h : t * b.rOut ≤ dist y a) : rescaledBump b t a y = 0 := by
  refine b.zero_of_le_dist ?_
  rw [dist_smul_sub_zero ht, inv_mul_eq_div, le_div_iff₀ ht]
  linarith

theorem rescaledBump_eq_one_of_dist_le (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) {a y : RealFourSpace}
    (h : dist y a ≤ t * b.rIn) : rescaledBump b t a y = 1 := by
  refine b.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_smul_sub_zero ht, inv_mul_eq_div, div_le_iff₀ ht]
  linarith

theorem hasCompactSupport_rescaledBump (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) (a : RealFourSpace) :
    HasCompactSupport (rescaledBump b t a) := by
  refine HasCompactSupport.intro (isCompact_closedBall a (t * b.rOut)) fun y hy => ?_
  exact rescaledBump_eq_zero_of_le_dist b ht (not_le.1 (by simpa [mem_closedBall] using hy)).le

theorem integrable_norm_fderiv_rescaledBump_pow_four (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) (a : RealFourSpace) :
    Integrable fun y => ‖fderiv ℝ (rescaledBump b t a) y‖ ^ 4 := by
  have hc : Continuous fun y => ‖fderiv ℝ (rescaledBump b t a) y‖ ^ 4 :=
    (((contDiff_rescaledBump b t a).continuous_fderiv (by simp)).norm).pow 4
  refine hc.integrable_of_hasCompactSupport ?_
  exact ((hasCompactSupport_rescaledBump b ht a).fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 4) (by simp)

theorem integral_norm_fderiv_rescaledBump_pow_four (b : ContDiffBump (0 : RealFourSpace)) {t : ℝ} (ht : 0 < t) (a : RealFourSpace) :
    ∫ y, ‖fderiv ℝ (rescaledBump b t a) y‖ ^ 4 = ∫ y, ‖fderiv ℝ b y‖ ^ 4 := by
  simp_rw [norm_fderiv_rescaledBump_pow_four b ht a]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : RealFourSpace => ‖fderiv ℝ b (t⁻¹ • y)‖ ^ 4) a,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun y : RealFourSpace => ‖fderiv ℝ b y‖ ^ 4) ht.le]
  have : Module.finrank ℝ RealFourSpace = 4 := by simp
  rw [this, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem norm_fderiv_prod_le_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → RealFourSpace → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ ∞ (g i)) (h01 : ∀ i ∈ s, ∀ y, 0 ≤ g i y ∧ g i y ≤ 1) (y : RealFourSpace) :
    ‖fderiv ℝ (fun y => ∏ i ∈ s, g i y) y‖ ≤ ∑ i ∈ s, ‖fderiv ℝ (g i) y‖ := by
  rw [fderiv_finsetProd fun i hi => ((hg i hi).differentiable (by simp) y)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul]
  have h1 : ‖∏ j ∈ s.erase i, g j y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j hj => (h01 j (Finset.mem_of_mem_erase hj) y).1)]
    exact Finset.prod_le_one (fun j hj => (h01 j (Finset.mem_of_mem_erase hj) y).1)
      fun j hj => (h01 j (Finset.mem_of_mem_erase hj) y).2
  exact mul_le_of_le_one_left (norm_nonneg _) h1

def cutoffFactor (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) : Option RealFourSpace → RealFourSpace → ℝ
  | none => rescaledBump b R 0
  | some w => fun y => 1 - rescaledBump b ρ w y

theorem contDiff_cutoffFactor (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (i : Option RealFourSpace) :
    ContDiff ℝ ∞ (cutoffFactor b R ρ i) := by
  cases i with
  | none => exact contDiff_rescaledBump b R 0
  | some w => exact contDiff_const.sub (contDiff_rescaledBump b ρ w)

theorem cutoffFactor_mem_Icc (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (i : Option RealFourSpace) (y : RealFourSpace) :
    0 ≤ cutoffFactor b R ρ i y ∧ cutoffFactor b R ρ i y ≤ 1 := by
  cases i with
  | none => exact rescaledBump_mem_Icc b R 0 y
  | some w =>
    have := rescaledBump_mem_Icc b ρ w y
    simp only [cutoffFactor]
    constructor <;> linarith [this.1, this.2]

theorem norm_fderiv_cutoffFactor_some (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (w y : RealFourSpace) :
    ‖fderiv ℝ (cutoffFactor b R ρ (some w)) y‖ = ‖fderiv ℝ (rescaledBump b ρ w) y‖ := by
  have : cutoffFactor b R ρ (some w) = fun y => 1 - rescaledBump b ρ w y := rfl
  rw [this, fderiv_const_sub, norm_neg]

theorem integrable_norm_fderiv_cutoffFactor_pow_four (b : ContDiffBump (0 : RealFourSpace)) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (i : Option RealFourSpace) : Integrable fun y => ‖fderiv ℝ (cutoffFactor b R ρ i) y‖ ^ 4 := by
  cases i with
  | none => exact integrable_norm_fderiv_rescaledBump_pow_four b hR 0
  | some w =>
    simp_rw [norm_fderiv_cutoffFactor_some]
    exact integrable_norm_fderiv_rescaledBump_pow_four b hρ w

theorem integral_norm_fderiv_cutoffFactor_pow_four (b : ContDiffBump (0 : RealFourSpace)) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (i : Option RealFourSpace) : ∫ y, ‖fderiv ℝ (cutoffFactor b R ρ i) y‖ ^ 4 = ∫ y, ‖fderiv ℝ b y‖ ^ 4 := by
  cases i with
  | none => exact integral_norm_fderiv_rescaledBump_pow_four b hR 0
  | some w =>
    simp_rw [norm_fderiv_cutoffFactor_some]
    exact integral_norm_fderiv_rescaledBump_pow_four b hρ w

def bubbleCutoff (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (S : Finset RealFourSpace) (y : RealFourSpace) : ℝ :=
  ∏ i ∈ S.insertNone, cutoffFactor b R ρ i y

theorem contDiff_bubbleCutoff (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (S : Finset RealFourSpace) :
    ContDiff ℝ ∞ (bubbleCutoff b R ρ S) :=
  contDiff_prod fun i _ => contDiff_cutoffFactor b R ρ i

theorem bubbleCutoff_mem_Icc (b : ContDiffBump (0 : RealFourSpace)) (R ρ : ℝ) (S : Finset RealFourSpace) (y : RealFourSpace) :
    0 ≤ bubbleCutoff b R ρ S y ∧ bubbleCutoff b R ρ S y ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (cutoffFactor_mem_Icc b R ρ i y).1,
    Finset.prod_le_one (fun i _ => (cutoffFactor_mem_Icc b R ρ i y).1) fun i _ => (cutoffFactor_mem_Icc b R ρ i y).2⟩

theorem sum_pow_four_le_card_pow_three_mul {ι : Type} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := pow_sum_div_card_le_sum_pow (s := s) (f := a) ha 3
  rw [div_le_iff₀' (by have := hs.card_pos; positivity)] at h
  exact h

theorem integral_norm_fderiv_bubbleCutoff_pow_four_le (b : ContDiffBump (0 : RealFourSpace)) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (S : Finset RealFourSpace) :
    ∫ y, ‖fderiv ℝ (bubbleCutoff b R ρ S) y‖ ^ 4 ≤ ((S.card : ℝ) + 1) ^ 4 * ∫ y, ‖fderiv ℝ b y‖ ^ 4 := by
  classical
  set s := S.insertNone with hs
  have hcard : (s.card : ℝ) = (S.card : ℝ) + 1 := by simp [hs]
  have hpt : ∀ y, ‖fderiv ℝ (bubbleCutoff b R ρ S) y‖ ^ 4 ≤
      (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖fderiv ℝ (cutoffFactor b R ρ i) y‖ ^ 4 := by
    intro y
    have h1 := norm_fderiv_prod_le_sum s (cutoffFactor b R ρ) (fun i _ => contDiff_cutoffFactor b R ρ i)
      (fun i _ => cutoffFactor_mem_Icc b R ρ i) y
    have h2 := sum_pow_four_le_card_pow_three_mul s (fun i => ‖fderiv ℝ (cutoffFactor b R ρ i) y‖) (fun i _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans h2
  have hint : Integrable fun y => (s.card : ℝ) ^ 3 * ∑ i ∈ s, ‖fderiv ℝ (cutoffFactor b R ρ i) y‖ ^ 4 :=
    (integrable_finsetSum _ fun i _ => integrable_norm_fderiv_cutoffFactor_pow_four b hR hρ i).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) hint
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_norm_fderiv_cutoffFactor_pow_four b hR hρ i]
  simp_rw [integral_norm_fderiv_cutoffFactor_pow_four b hR hρ]
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  ring

def excludedSet (S : Finset RealFourSpace) (n : ℕ) : Set RealFourSpace :=
  (ball 0 ((n : ℝ) + 1))ᶜ ∪ ⋃ w ∈ S, closedBall w (((n : ℝ) + 1)⁻¹ * 2)

theorem isClosed_excludedSet (S : Finset RealFourSpace) (n : ℕ) : IsClosed (excludedSet S n) :=
  isOpen_ball.isClosed_compl.union
    (S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall)

theorem antitone_excludedSet (S : Finset RealFourSpace) : Antitone (excludedSet S) := by
  intro m n hmn
  have h1 : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have h2 : ((n : ℝ) + 1)⁻¹ * 2 ≤ ((m : ℝ) + 1)⁻¹ * 2 := by
    have := inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) h1
    linarith
  refine union_subset_union (compl_subset_compl.2 (ball_subset_ball h1)) ?_
  exact iUnion₂_mono fun w _ => closedBall_subset_closedBall h2

theorem iInter_excludedSet_subset (S : Finset RealFourSpace) : ⋂ n, excludedSet S n ⊆ (S : Set RealFourSpace) := by
  intro y hy
  by_contra hyS
  have hρ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 2
    simpa [one_div] using this
  have ev1 : ∀ᶠ n : ℕ in atTop, ‖y‖ < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ‖y‖
  have ev2 : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, ((n : ℝ) + 1)⁻¹ * 2 < dist y w :=
    (Filter.eventually_all_finset S).2 fun w hw =>
      hρ.eventually_lt_const (dist_pos.2 fun h => hyS (h ▸ hw))
  obtain ⟨n, h1, h2⟩ := (ev1.and ev2).exists
  rcases mem_iInter.1 hy n with h | h
  · exact h (by rw [mem_ball, dist_zero_right]; linarith)
  · simp only [mem_iUnion, mem_closedBall] at h
    obtain ⟨w, hw, hd⟩ := h
    exact absurd hd (not_le.2 (h2 w hw))

end BubbleCutoff

open BubbleCutoff in
theorem existsBubbleCutoff_holds : ExistsBubbleCutoff := by
  intro K hK
  classical
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, by norm_num⟩
  have hrIn : b.rIn = 1 := rfl
  have hrOut : b.rOut = 2 := rfl
  set S := hK.toFinset with hS
  refine ⟨((S.card : ℝ) + 1) ^ 4 * ∫ y, ‖fderiv ℝ b y‖ ^ 4, fun f hf hf0 η hη => ?_⟩
  have hlim := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (fun n => (isClosed_excludedSet S n).measurableSet) (antitone_excludedSet S) ⟨0, hf.integrableOn⟩
  have hz : ∫ x in ⋂ n, excludedSet S n, f x = 0 :=
    setIntegral_measure_zero _ (measure_mono_null (iInter_excludedSet_subset S) (S.finite_toSet.measure_zero _))
  rw [hz] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hη).exists
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  set R : ℝ := (n : ℝ) + 1 with hRdef
  set ρ : ℝ := ((n : ℝ) + 1)⁻¹ with hρdef
  have hone : ∀ y ∉ excludedSet S n, bubbleCutoff b R ρ S y = 1 := by
    intro y hy
    have hy1 : y ∈ ball (0 : RealFourSpace) R := by
      by_contra h
      exact hy (Or.inl h)
    have hy2 : ∀ w ∈ S, ρ * 2 < dist y w := by
      intro w hw
      by_contra h
      exact hy (Or.inr (mem_iUnion₂.2 ⟨w, hw, not_lt.1 h⟩))
    refine Finset.prod_eq_one fun i hi => ?_
    cases i with
    | none =>
      refine rescaledBump_eq_one_of_dist_le b hR ?_
      rw [hrIn, mul_one]
      exact (mem_ball.1 hy1).le
    | some w =>
      have hw : w ∈ S := by simpa using hi
      have : rescaledBump b ρ w y = 0 := rescaledBump_eq_zero_of_le_dist b hρ (by rw [hrOut]; exact (hy2 w hw).le)
      simp [cutoffFactor, this]
  have hsub : {y | bubbleCutoff b R ρ S y = 1}ᶜ ∪ tsupport (fderiv ℝ (bubbleCutoff b R ρ S)) ⊆ excludedSet S n := by
    refine union_subset (fun y hy => ?_) ?_
    · by_contra h
      exact hy (hone y h)
    · refine closure_minimal (fun y hy => ?_) (isClosed_excludedSet S n)
      by_contra h
      have hev : bubbleCutoff b R ρ S =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [(isClosed_excludedSet S n).isOpen_compl.mem_nhds h] with x hx using hone x hx
      exact hy (by rw [hev.fderiv_eq]; simp)
  refine ⟨bubbleCutoff b R ρ S, contDiff_bubbleCutoff b R ρ S, ?_, ?_, bubbleCutoff_mem_Icc b R ρ S, integral_norm_fderiv_bubbleCutoff_pow_four_le b hR hρ S, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) (R * b.rOut)) fun y hy => ?_
    refine Finset.prod_eq_zero (Finset.none_mem_insertNone) ?_
    exact rescaledBump_eq_zero_of_le_dist b hR (not_le.1 (by simpa [mem_closedBall] using hy)).le
  · intro w hw hwK
    have hwS : w ∈ S := by simpa [hS] using hwK
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hw
    filter_upwards [ball_mem_nhds w hρ] with y hy
    refine Finset.prod_eq_zero (Finset.some_mem_insertNone.2 hwS) ?_
    have : rescaledBump b ρ w y = 1 := rescaledBump_eq_one_of_dist_le b hρ (by rw [hrIn, mul_one]; exact (mem_ball.1 hy).le)
    simp [cutoffFactor, this]
  · refine (setIntegral_mono_set hf.integrableOn ?_ (Eventually.of_forall hsub)).trans hn.le
    exact Eventually.of_forall hf0

instance instFactExistsBubbleCutoff : Fact ExistsBubbleCutoff := ⟨existsBubbleCutoff_holds⟩

end MonopoleEquations
