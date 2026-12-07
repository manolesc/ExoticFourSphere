import MonopoleEquations.WeightedAnalysis.SlowWeightDerivative
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SlowWeightCutoff
open WeightedPuncturedPlane

def cutoffProfile (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem contDiff_cutoffProfile : ContDiff ℝ ∞ cutoffProfile := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem deriv_cutoffProfile_eq_zero {x : ℝ} (hx : x ∉ Icc (1 : ℝ) 2) : deriv cutoffProfile x = 0 := by
  rcases lt_or_gt_of_ne (show x ≠ 1 ∧ True from ⟨fun h => hx ⟨h.ge, by rw [h]; norm_num⟩, trivial⟩).1
    with h | h
  · have : cutoffProfile =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le (by simp only [mem_Iio] at hy; linarith)
    rw [this.deriv_eq, deriv_const]
  · have h2 : 2 < x := by
      by_contra h'
      exact hx ⟨h.le, not_lt.1 h'⟩
    have : cutoffProfile =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h2] with y hy
      exact Real.smoothTransition.zero_of_nonpos (by simp only [mem_Ioi] at hy; linarith)
    rw [this.deriv_eq, deriv_const]

theorem isSmoothBoundedWithCompactDeriv_cutoffProfile : IsSmoothBoundedWithCompactDeriv cutoffProfile := by
  refine ⟨contDiff_cutoffProfile, HasCompactSupport.intro isCompact_Icc fun x hx => deriv_cutoffProfile_eq_zero hx, 1, fun s => ?_⟩
  rw [abs_le]
  exact ⟨by linarith [Real.smoothTransition.nonneg (2 - s), show cutoffProfile s = Real.smoothTransition (2 - s) from rfl], Real.smoothTransition.le_one _⟩

theorem isSmoothBoundedWithCompactDeriv_one_sub {g : ℝ → ℝ} (h : IsSmoothBoundedWithCompactDeriv g) : IsSmoothBoundedWithCompactDeriv (fun s => 1 - g s) := by
  obtain ⟨M, hM⟩ := h.2.2
  have hd : deriv (fun s => 1 - g s) = fun s => -deriv g s := by
    funext s; exact deriv_const_sub 1
  refine ⟨contDiff_const.sub h.1, ?_, 1 + M, fun s => ?_⟩
  · rw [hd]; exact h.2.1.neg
  · have := hM s
    rw [abs_le] at this ⊢
    constructor <;> linarith

def cutoffDerivProfile (s : ℝ) : ℝ := s * deriv cutoffProfile s

theorem isSmoothBoundedWithCompactDeriv_cutoffDerivProfile : IsSmoothBoundedWithCompactDeriv cutoffDerivProfile := by
  have hc : ContDiff ℝ ∞ (deriv cutoffProfile) := (contDiff_infty_iff_deriv.mp contDiff_cutoffProfile).2
  have hs : HasCompactSupport cutoffDerivProfile := by
    have : HasCompactSupport ((fun s : ℝ => s) * deriv cutoffProfile) := isSmoothBoundedWithCompactDeriv_cutoffProfile.2.1.mul_left
    exact this
  have hcd : ContDiff ℝ ∞ cutoffDerivProfile := contDiff_id.mul hc
  refine ⟨hcd, hs.deriv, ?_⟩
  obtain ⟨C, hC⟩ := hcd.continuous.bounded_above_of_compact_support hs
  exact ⟨C, fun s => by simpa [Real.norm_eq_abs] using hC s⟩

theorem cutoff_eq_cutoffProfile (n : ℕ) {z : ℂ} (hz : z ∈ originComplement) : exhaustionCutoff n z = cutoffProfile (slowWeight z / ((n : ℝ) + 1)) := by
  have : z ≠ 0 := hz
  simp [exhaustionCutoff, this, cutoffProfile]

theorem cutoff_eq_zero_of_le_slowWeight (n : ℕ) {z : ℂ} (h : 2 * ((n : ℝ) + 1) ≤ slowWeight z) : exhaustionCutoff n z = 0 := by
  by_cases hz : z = 0
  · simp [exhaustionCutoff, hz]
  · have hn : (0 : ℝ) < n + 1 := by positivity
    simp only [exhaustionCutoff, hz, if_false]
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ hn]
    linarith

theorem cutoff_eq_one_of_slowWeight_le (n : ℕ) {z : ℂ} (hz : z ∈ originComplement) (h : slowWeight z ≤ (n : ℝ) + 1) : exhaustionCutoff n z = 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [cutoff_eq_cutoffProfile n hz, cutoffProfile]
  apply Real.smoothTransition.one_of_one_le
  have : slowWeight z / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 h
  linarith

theorem cutoff_nonneg (n : ℕ) (z : ℂ) : 0 ≤ exhaustionCutoff n z := by
  unfold exhaustionCutoff; split_ifs
  · exact le_rfl
  · exact Real.smoothTransition.nonneg _

theorem cutoff_le_one (n : ℕ) (z : ℂ) : exhaustionCutoff n z ≤ 1 := by
  unfold exhaustionCutoff; split_ifs
  · exact zero_le_one
  · exact Real.smoothTransition.le_one _

theorem cutoff_neg (n : ℕ) (z : ℂ) : exhaustionCutoff n (-z) = exhaustionCutoff n z := by
  simp [exhaustionCutoff, slowWeight_neg, neg_eq_zero]

def cutoffSupport (n : ℕ) : Set ℂ := {z | z ∈ originComplement ∧ slowWeight z ≤ 2 * ((n : ℝ) + 1)}

theorem support_cutoff_subset [Fact ScaleFunctionsProperties] (n : ℕ) : Function.support (exhaustionCutoff n) ⊆ cutoffSupport n := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h; apply hz; simp [exhaustionCutoff, h]
  refine ⟨hz0, ?_⟩
  by_contra h
  exact hz (cutoff_eq_zero_of_le_slowWeight n (not_le.1 h).le)

theorem cutoff_eq_zero_of_not_mem_cutoffSupport [Fact ScaleFunctionsProperties] (n : ℕ) {z : ℂ} (hz : z ∉ cutoffSupport n) : exhaustionCutoff n z = 0 := by
  by_contra h
  exact hz (support_cutoff_subset n h)

theorem isCompact_cutoffSupport [Fact ScaleFunctionsProperties] (n : ℕ) : IsCompact (cutoffSupport n) := isCompact_setOf_mem_puncturedPlane_slowWeight_le _

theorem contDiff_cutoff [Fact ScaleFunctionsProperties] (n : ℕ) : ContDiff ℝ ∞ (exhaustionCutoff n) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · have h0 : z ∈ (cutoffSupport n)ᶜ := fun h => h.1 hz
    have : exhaustionCutoff n =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isCompact_cutoffSupport n).isClosed.isOpen_compl.mem_nhds h0] with w hw
      exact cutoff_eq_zero_of_not_mem_cutoffSupport n hw
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hzO : z ∈ originComplement := hz
    have : exhaustionCutoff n =ᶠ[𝓝 z] fun w => cutoffProfile (slowWeight w / ((n : ℝ) + 1)) := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hzO] with w hw
      exact cutoff_eq_cutoffProfile n hw
    exact ((contDiffOn_comp_slowWeight_div contDiff_cutoffProfile _).contDiffAt (isOpen_puncturedPlane.mem_nhds hzO)).congr_of_eventuallyEq this

theorem hasCompactSupport_cutoff [Fact ScaleFunctionsProperties] (n : ℕ) : HasCompactSupport (exhaustionCutoff n) :=
  HasCompactSupport.intro (isCompact_cutoffSupport n) fun _ hz => cutoff_eq_zero_of_not_mem_cutoffSupport n hz

theorem tsupport_cutoff_subset [Fact ScaleFunctionsProperties] (n : ℕ) : tsupport (exhaustionCutoff n) ⊆ originComplement :=
  (closure_minimal (support_cutoff_subset n) (isCompact_cutoffSupport n).isClosed).trans fun _ hz => hz.1
