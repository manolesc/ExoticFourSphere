import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExtensionAtZero
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def extendAtZero (f : ℂ → A) : ℂ → A := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)

def AllDerivsConstPlusBigO (β ρ : ℝ) (f : ℂ → A) : Prop := ∀ j, DerivsConstPlusBigOUpTo β ρ j f

def extendAtZeroFDeriv (f : ℂ → A) (z : ℂ) : ℂ →L[ℝ] A :=
  Complex.reCLM.smulRight (extendAtZero (derivAlongReal f) z) + Complex.imCLM.smulRight (extendAtZero (derivAlongImag f) z)

variable {β ρ : ℝ}

lemma extendAtZero_of_ne (f : ℂ → A) {z : ℂ} (hz : z ≠ 0) : extendAtZero f z = f z := by
  simp [extendAtZero, hz]

lemma extendAtZero_eventuallyEq (f : ℂ → A) {z : ℂ} (hz : z ≠ 0) : extendAtZero f =ᶠ[𝓝 z] f := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using extendAtZero_of_ne f hw

lemma isOpen_puncturedDisc (r : ℝ) : IsOpen (puncturedDisc r) := isOpen_ball.sdiff isClosed_singleton

lemma exists_norm_le_mul_rpow {g : ℂ → A} (h : ScaledDerivBigONearOrigin β ρ g) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖g z‖ ≤ C * ‖z‖ ^ β := by
  obtain ⟨C, hC⟩ := h.2 0
  refine ⟨max C 0, le_max_right _ _, fun z hz hzr => ?_⟩
  have h1 := hC z hz hzr
  simp only [iteratedFDerivNorm, pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))

lemma tendsto_mul_norm_rpow_zero (hβ : 0 < β) (K : ℝ) :
    Tendsto (fun z : ℂ => K * ‖z‖ ^ β) (𝓝 0) (𝓝 0) := by
  have : Tendsto (fun z : ℂ => K * ‖z‖ ^ β) (𝓝 0) (𝓝 (K * ‖(0 : ℂ)‖ ^ β)) :=
    ((continuous_norm.tendsto 0).rpow_const (Or.inr hβ.le)).const_mul K
  rwa [norm_zero, Real.zero_rpow hβ.ne', mul_zero] at this

lemma tendsto_of_scaledDerivBigONearOrigin_sub (hβ : 0 < β) (hρ : 0 < ρ) {f : ℂ → A} {c : A}
    (h : ScaledDerivBigONearOrigin β ρ fun z => f z - c) : Tendsto f (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_mul_rpow h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_mul_norm_rpow_zero hβ C).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) hρ)]
    with z hz hzr
  exact hC z hz (by simpa using hzr)

lemma extendAtZero_zero (hβ : 0 < β) (hρ : 0 < ρ) {f : ℂ → A} {c : A}
    (h : ScaledDerivBigONearOrigin β ρ fun z => f z - c) : extendAtZero f 0 = c := by
  simp [extendAtZero, (tendsto_of_scaledDerivBigONearOrigin_sub hβ hρ h).limUnder_eq]

namespace AllDerivsConstPlusBigO
variable {f : ℂ → A}
lemma exists_sub_const (h : AllDerivsConstPlusBigO β ρ f) : ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c := h 0
lemma realPartialDeriv (h : AllDerivsConstPlusBigO β ρ f) : AllDerivsConstPlusBigO β ρ (derivAlongReal f) := fun j => (h (j + 1)).2.1
lemma imagPartialDeriv (h : AllDerivsConstPlusBigO β ρ f) : AllDerivsConstPlusBigO β ρ (derivAlongImag f) := fun j => (h (j + 1)).2.2
lemma contDiffOn (h : AllDerivsConstPlusBigO β ρ f) : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) := by
  obtain ⟨c, hc⟩ := h.exists_sub_const
  have := hc.1.add (contDiffOn_const (c := c))
  simpa using this
end AllDerivsConstPlusBigO

variable {f : ℂ → A}

lemma continuousAt_extendAtZero_zero (hβ : 0 < β) (hρ : 0 < ρ) (h : AllDerivsConstPlusBigO β ρ f) : ContinuousAt (extendAtZero f) 0 := by
  obtain ⟨c, hc⟩ := h.exists_sub_const
  have t := tendsto_of_scaledDerivBigONearOrigin_sub hβ hρ hc
  unfold extendAtZero
  rw [continuousAt_update_same, t.limUnder_eq]
  exact t

lemma hasFDerivAt_extendAtZero (h : AllDerivsConstPlusBigO β ρ f) {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) :
    HasFDerivAt (extendAtZero f) (fderiv ℝ f z) z :=
  ((h.contDiffOn.differentiableOn (by simp)).differentiableAt
    ((isOpen_puncturedDisc _).mem_nhds hz)).hasFDerivAt.congr_of_eventuallyEq (extendAtZero_eventuallyEq f hz.2)

lemma continuousAt_extendAtZero_of_mem_ball (hβ : 0 < β) (hρ : 0 < ρ) (h : AllDerivsConstPlusBigO β ρ f) :
    ∀ z ∈ ball (0 : ℂ) (2 * ρ), ContinuousAt (extendAtZero f) z := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact continuousAt_extendAtZero_zero hβ hρ h
  · exact (hasFDerivAt_extendAtZero h ⟨hz, h0⟩).continuousAt

lemma clm_apply_eq_re_smul_add_im_smul (L : ℂ →L[ℝ] A) (w : ℂ) : L w = w.re • L 1 + w.im • L Complex.I := by
  conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]

lemma extendAtZeroFDeriv_of_ne (f : ℂ → A) {z : ℂ} (hz : z ≠ 0) : extendAtZeroFDeriv f z = fderiv ℝ f z := by
  ext1 w
  rw [clm_apply_eq_re_smul_add_im_smul (fderiv ℝ f z) w]
  simp [extendAtZeroFDeriv, extendAtZero_of_ne _ hz, derivAlongReal, derivAlongImag]

lemma norm_one_sub_smul_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) : ‖(1 - s) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  nlinarith [hs.1, norm_nonneg z]

lemma exists_norm_extendAtZero_sub_sub_le (hβ : 0 < β) (hρ : 0 < ρ) (h : AllDerivsConstPlusBigO β ρ f) :
    ∃ K, ∀ z : ℂ, ‖z‖ ≤ ρ → ‖extendAtZero f z - extendAtZero f 0 - extendAtZeroFDeriv f 0 z‖ ≤ K * ‖z‖ ^ β * ‖z‖ := by
  obtain ⟨c1, hc1⟩ := h.realPartialDeriv.exists_sub_const
  obtain ⟨c2, hc2⟩ := h.imagPartialDeriv.exists_sub_const
  obtain ⟨C1, hC1, b1⟩ := exists_norm_le_mul_rpow hc1
  obtain ⟨C2, hC2, b2⟩ := exists_norm_le_mul_rpow hc2
  have e1 : extendAtZero (derivAlongReal f) 0 = c1 := extendAtZero_zero hβ hρ hc1
  have e2 : extendAtZero (derivAlongImag f) 0 = c2 := extendAtZero_zero hβ hρ hc2
  refine ⟨C1 + C2, fun z hzr => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  set L := extendAtZeroFDeriv f 0 with hL
  let φ : ℝ → A := fun s => extendAtZero f ((1 - s) • z) - (1 - s) • L z
  let d : ℝ → A := fun s => fderiv ℝ f ((1 - s) • z) ((-1 : ℝ) • z) - (-1 : ℝ) • L z
  have hcont : ContinuousOn φ (Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hw : (1 - s) • z ∈ ball (0 : ℂ) (2 * ρ) := by
      rw [mem_ball_zero_iff]; linarith [norm_one_sub_smul_le hs z]
    have hp : ContinuousAt (fun s : ℝ => (1 - s) • z) s := by fun_prop
    exact ContinuousAt.sub (ContinuousAt.comp (f := fun s : ℝ => (1 - s) • z) (continuousAt_extendAtZero_of_mem_ball hβ hρ h _ hw) hp)
      (by fun_prop)
  have hder : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ (d s) (Ici s) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hw0 : (1 - s) • z ≠ 0 := smul_ne_zero hs1.ne' hz
    have hwb : (1 - s) • z ∈ puncturedDisc (2 * ρ) :=
      ⟨by rw [mem_ball_zero_iff]; linarith [norm_one_sub_smul_le (Ico_subset_Icc_self hs) z], hw0⟩
    have hp : HasDerivAt (fun s : ℝ => (1 - s) • z) ((-1 : ℝ) • z) s :=
      ((hasDerivAt_id s).const_sub 1).smul_const z
    have hq : HasDerivAt (fun s : ℝ => (1 - s) • L z) ((-1 : ℝ) • L z) s :=
      ((hasDerivAt_id s).const_sub 1).smul_const (L z)
    exact (((hasFDerivAt_extendAtZero h hwb).comp_hasDerivAt s hp).sub hq).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) 1, ‖d s‖ ≤ (C1 + C2) * ‖z‖ ^ β * ‖z‖ := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hw0 : (1 - s) • z ≠ 0 := smul_ne_zero hs1.ne' hz
    have hwn : ‖(1 - s) • z‖ ≤ ‖z‖ := norm_one_sub_smul_le (Ico_subset_Icc_self hs) z
    have hwr : ‖(1 - s) • z‖ ≤ ρ := hwn.trans hzr
    have hpw : ‖(1 - s) • z‖ ^ β ≤ ‖z‖ ^ β := Real.rpow_le_rpow (norm_nonneg _) hwn hβ.le
    have k1 : ‖derivAlongReal f ((1 - s) • z) - c1‖ ≤ C1 * ‖(1 - s) • z‖ ^ β := b1 _ hw0 hwr
    have k2 : ‖derivAlongImag f ((1 - s) • z) - c2‖ ≤ C2 * ‖(1 - s) • z‖ ^ β := b2 _ hw0 hwr
    have hid : d s = -(z.re • (derivAlongReal f ((1 - s) • z) - c1) + z.im • (derivAlongImag f ((1 - s) • z) - c2)) := by
      simp only [d, map_smul]
      rw [clm_apply_eq_re_smul_add_im_smul (fderiv ℝ f ((1 - s) • z)) z]
      simp only [hL, extendAtZeroFDeriv, e1, e2, add_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, derivAlongReal, derivAlongImag]
      module
    rw [hid, norm_neg]
    calc ‖z.re • (derivAlongReal f ((1 - s) • z) - c1) + z.im • (derivAlongImag f ((1 - s) • z) - c2)‖
        ≤ ‖z.re • (derivAlongReal f ((1 - s) • z) - c1)‖ + ‖z.im • (derivAlongImag f ((1 - s) • z) - c2)‖ := norm_add_le _ _
      _ = |z.re| * ‖derivAlongReal f ((1 - s) • z) - c1‖ + |z.im| * ‖derivAlongImag f ((1 - s) • z) - c2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖z‖ * (C1 * ‖z‖ ^ β) + ‖z‖ * (C2 * ‖z‖ ^ β) := by
          apply add_le_add
          · exact mul_le_mul (Complex.abs_re_le_norm z)
              (k1.trans (mul_le_mul_of_nonneg_left hpw hC1)) (norm_nonneg _) (norm_nonneg _)
          · exact mul_le_mul (Complex.abs_im_le_norm z)
              (k2.trans (mul_le_mul_of_nonneg_left hpw hC2)) (norm_nonneg _) (norm_nonneg _)
      _ = (C1 + C2) * ‖z‖ ^ β * ‖z‖ := by ring
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hbd 1 (by simp)
  have e : extendAtZero f z - extendAtZero f 0 - L z = -(φ 1 - φ 0) := by
    simp only [φ, sub_self, zero_smul, sub_zero, one_smul]
    abel
  rw [e, norm_neg]
  simpa using key

lemma hasFDerivAt_extendAtZero_zero (hβ : 0 < β) (hρ : 0 < ρ) (h : AllDerivsConstPlusBigO β ρ f) : HasFDerivAt (extendAtZero f) (extendAtZeroFDeriv f 0) 0 := by
  obtain ⟨K, hK⟩ := exists_norm_extendAtZero_sub_sub_le hβ hρ h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have t := (tendsto_order.1 (tendsto_mul_norm_rpow_zero hβ K)).2 ε hε
  filter_upwards [t, closedBall_mem_nhds (0 : ℂ) hρ] with z h1 h2
  rw [zero_add]
  calc _ ≤ K * ‖z‖ ^ β * ‖z‖ := hK z (by simpa using h2)
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)

lemma hasFDerivAt_extendAtZero_of_mem_ball (hβ : 0 < β) (hρ : 0 < ρ) (h : AllDerivsConstPlusBigO β ρ f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (2 * ρ)) :
    HasFDerivAt (extendAtZero f) (extendAtZeroFDeriv f z) z := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact hasFDerivAt_extendAtZero_zero hβ hρ h
  · rw [extendAtZeroFDeriv_of_ne f h0]; exact hasFDerivAt_extendAtZero h ⟨hz, h0⟩

theorem contDiffOn_extendAtZero_ball (hβ : 0 < β) (hρ : 0 < ρ) (n : ℕ) :
    ∀ f : ℂ → A, AllDerivsConstPlusBigO β ρ f → ContDiffOn ℝ n (extendAtZero f) (ball 0 (2 * ρ)) := by
  induction n with
  | zero =>
    intro f h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (continuousAt_extendAtZero_of_mem_ball hβ hρ h z hz).continuousWithinAt
  | succ n ih =>
    intro f h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hasFDerivAt_extendAtZero_of_mem_ball hβ hρ h hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have e : EqOn (fderiv ℝ (extendAtZero f)) (extendAtZeroFDeriv f) (ball 0 (2 * ρ)) := fun z hz =>
      (hasFDerivAt_extendAtZero_of_mem_ball hβ hρ h hz).fderiv
    refine ContDiffOn.congr (f := extendAtZeroFDeriv f) ?_ e
    show ContDiffOn ℝ n (fun z => Complex.reCLM.smulRight (extendAtZero (derivAlongReal f) z) +
      Complex.imCLM.smulRight (extendAtZero (derivAlongImag f) z)) _
    exact (contDiffOn_const.smulRight (ih _ h.realPartialDeriv)).add (contDiffOn_const.smulRight (ih _ h.imagPartialDeriv))

end ExtensionAtZero

open PlanarFieldEquations in
theorem extendsSmoothlyOfDerivsConstPlusBigO_holds : ExtendsSmoothlyOfDerivsConstPlusBigO := by
  intro A _ _ _ β ρ hβ _ hρ f hf
  exact ⟨ExtensionAtZero.extendAtZero f, contDiffOn_infty.2 fun n => ExtensionAtZero.contDiffOn_extendAtZero_ball hβ hρ n f hf,
    fun z hz => ExtensionAtZero.extendAtZero_of_ne f hz.2⟩

instance instFactSmoothExtensionAtOrigin : Fact ExtendsSmoothlyOfDerivsConstPlusBigO := ⟨extendsSmoothlyOfDerivsConstPlusBigO_holds⟩

end MonopoleEquations
