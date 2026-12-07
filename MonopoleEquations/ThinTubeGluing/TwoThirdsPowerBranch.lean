import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def threeHalvesRotation (β : ℝ) : ℂ := Complex.exp (((-(3 / 2 * β)) : ℝ) * I)
def branchLog (β : ℝ) (ζ : ℂ) : ℂ := Complex.log (ζ * threeHalvesRotation β) + ((3 / 2 * β : ℝ) : ℂ) * I
def twoThirdsPowBranch (β : ℝ) (ζ : ℂ) : ℂ := Complex.exp (2 / 3 * branchLog β ζ)
def branchArg (β : ℝ) (ζ : ℂ) : ℝ := 2 / 3 * (branchLog β ζ).im
def branchHalfPlane (β : ℝ) : Set ℂ := {ζ | 0 < (ζ * threeHalvesRotation β).re}

variable {β : ℝ} {ζ : ℂ}

lemma norm_threeHalvesRotation (β : ℝ) : ‖threeHalvesRotation β‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma threeHalvesRotation_ne_zero (β : ℝ) : threeHalvesRotation β ≠ 0 := Complex.exp_ne_zero _

lemma threeHalvesRotation_mul_exp_eq_one (β : ℝ) : threeHalvesRotation β * Complex.exp (((3 / 2 * β : ℝ) : ℂ) * I) = 1 := by
  rw [threeHalvesRotation, ← Complex.exp_add]; push_cast; ring_nf; simp

lemma isOpen_branchHalfPlane (β : ℝ) : IsOpen (branchHalfPlane β) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))

lemma mul_threeHalvesRotation_mem_slitPlane (h : ζ ∈ branchHalfPlane β) : ζ * threeHalvesRotation β ∈ slitPlane := Or.inl h

lemma ne_zero_of_mem_branchHalfPlane (h : ζ ∈ branchHalfPlane β) : ζ ≠ 0 := by
  rintro rfl; simp [branchHalfPlane] at h

lemma abs_arg_mul_threeHalvesRotation_lt (h : ζ ∈ branchHalfPlane β) : |arg (ζ * threeHalvesRotation β)| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)

lemma branchLog_re (ζ : ℂ) : (branchLog β ζ).re = Real.log ‖ζ‖ := by
  simp [branchLog, Complex.log_re, norm_mul, norm_threeHalvesRotation]

lemma branchLog_im (ζ : ℂ) : (branchLog β ζ).im = arg (ζ * threeHalvesRotation β) + 3 / 2 * β := by
  simp [branchLog, Complex.log_im]

lemma branchArg_eq (ζ : ℂ) : branchArg β ζ = β + 2 / 3 * arg (ζ * threeHalvesRotation β) := by
  rw [branchArg, branchLog_im]; ring

lemma abs_branchArg_sub_lt (h : ζ ∈ branchHalfPlane β) : |branchArg β ζ - β| < π / 3 := by
  rw [branchArg_eq]
  have := abs_arg_mul_threeHalvesRotation_lt h
  rw [show β + 2 / 3 * arg (ζ * threeHalvesRotation β) - β = 2 / 3 * arg (ζ * threeHalvesRotation β) by ring, abs_mul]
  norm_num; linarith [Real.pi_pos]

lemma exp_branchLog (h : ζ ≠ 0) : Complex.exp (branchLog β ζ) = ζ := by
  rw [branchLog, Complex.exp_add, Complex.exp_log (mul_ne_zero h (threeHalvesRotation_ne_zero β)), mul_assoc, threeHalvesRotation_mul_exp_eq_one,
    mul_one]

lemma twoThirdsPowBranch_ne_zero (β : ℝ) (ζ : ℂ) : twoThirdsPowBranch β ζ ≠ 0 := Complex.exp_ne_zero _

lemma norm_twoThirdsPowBranch (ζ : ℂ) (h : ζ ≠ 0) : ‖twoThirdsPowBranch β ζ‖ = ‖ζ‖ ^ (2 / 3 : ℝ) := by
  rw [twoThirdsPowBranch, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 h)]
  congr 1
  rw [show ((2 : ℂ) / 3 * branchLog β ζ).re = 2 / 3 * (branchLog β ζ).re by simp [Complex.mul_re], branchLog_re]; ring

lemma twoThirdsPowBranch_mul_exp_neg (β : ℝ) (ζ : ℂ) : twoThirdsPowBranch β ζ * Complex.exp (-(β : ℂ) * I) =
    Complex.exp (2 / 3 * Complex.log (ζ * threeHalvesRotation β)) := by
  rw [twoThirdsPowBranch, ← Complex.exp_add, branchLog]; congr 1; push_cast; ring

lemma abs_im_two_thirds_mul_log_lt (h : ζ ∈ branchHalfPlane β) : |(2 / 3 * Complex.log (ζ * threeHalvesRotation β)).im| < π / 3 := by
  have := abs_arg_mul_threeHalvesRotation_lt h
  rw [show (2 / 3 * Complex.log (ζ * threeHalvesRotation β)).im = 2 / 3 * arg (ζ * threeHalvesRotation β) by
    simp [Complex.mul_im, Complex.log_im], abs_mul]
  norm_num; linarith [Real.pi_pos]

lemma threeHalvesPow_twoThirdsPowBranch_mul_exp_neg (h : ζ ∈ branchHalfPlane β) : threeHalvesPow (twoThirdsPowBranch β ζ * Complex.exp (-(β : ℂ) * I)) = ζ * threeHalvesRotation β := by
  rw [twoThirdsPowBranch_mul_exp_neg, threeHalvesPow, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  have hi := abs_im_two_thirds_mul_log_lt h
  rw [Complex.log_exp (by linarith [abs_lt.1 hi, Real.pi_pos]) (by linarith [abs_lt.1 hi, Real.pi_pos])]
  rw [show 2 / 3 * Complex.log (ζ * threeHalvesRotation β) * (3 / 2) = Complex.log (ζ * threeHalvesRotation β) by ring,
    Complex.exp_log (mul_ne_zero (ne_zero_of_mem_branchHalfPlane h) (threeHalvesRotation_ne_zero β))]

lemma eq_of_twoThirdsPowBranch_eq {ζ' : ℂ} (h : ζ ∈ branchHalfPlane β) (h' : ζ' ∈ branchHalfPlane β) (e : twoThirdsPowBranch β ζ = twoThirdsPowBranch β ζ') : ζ = ζ' := by
  have := threeHalvesPow_twoThirdsPowBranch_mul_exp_neg h
  rw [e, threeHalvesPow_twoThirdsPowBranch_mul_exp_neg h'] at this
  have hc : threeHalvesRotation β ≠ 0 := Complex.exp_ne_zero _
  exact (mul_right_cancel₀ hc this).symm

lemma arg_twoThirdsPowBranch_cases (hβ : β ∈ Ioc (-π) π) (h : ζ ∈ branchHalfPlane β) :
    (arg (twoThirdsPowBranch β ζ) = branchArg β ζ ∧ threeHalvesPow (twoThirdsPowBranch β ζ) = ζ) ∨
    (arg (twoThirdsPowBranch β ζ) = branchArg β ζ + 2 * π ∧ threeHalvesPow (twoThirdsPowBranch β ζ) = -ζ) ∨
    (arg (twoThirdsPowBranch β ζ) = branchArg β ζ - 2 * π ∧ threeHalvesPow (twoThirdsPowBranch β ζ) = -ζ) := by
  obtain ⟨n, hn0⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (twoThirdsPowBranch_ne_zero β ζ))
  have hn : Complex.log (twoThirdsPowBranch β ζ) = 2 / 3 * branchLog β ζ + n * (2 * π * I) := hn0
  have harg : arg (twoThirdsPowBranch β ζ) = branchArg β ζ + n * (2 * π) := by
    rw [← Complex.log_im, hn, branchArg]; simp [Complex.mul_im]
  have hz : threeHalvesPow (twoThirdsPowBranch β ζ) = ζ * Complex.exp (n * (3 * π * I)) := by
    rw [threeHalvesPow, Complex.cpow_def_of_ne_zero (twoThirdsPowBranch_ne_zero β ζ), hn]
    rw [show (2 / 3 * branchLog β ζ + n * (2 * π * I)) * (3 / 2) = branchLog β ζ + n * (3 * π * I) by ring,
      Complex.exp_add, exp_branchLog (ne_zero_of_mem_branchHalfPlane h)]
  have hth := abs_lt.1 (abs_branchArg_sub_lt h)
  have h1 := Complex.neg_pi_lt_arg (twoThirdsPowBranch β ζ)
  have h2 := Complex.arg_le_pi (twoThirdsPowBranch β ζ)
  have hp := Real.pi_pos
  have hlo : (-2 : ℝ) < n := by
    by_contra hc; push Not at hc
    nlinarith [hβ.1, hβ.2]
  have hhi : (n : ℝ) < 2 := by
    by_contra hc; push Not at hc
    nlinarith [hβ.1, hβ.2]
  have hlo' : -2 < n := by exact_mod_cast hlo
  have hhi' : n < 2 := by exact_mod_cast hhi
  have e3 : Complex.exp (3 * π * I) = -1 := by
    rw [show (3 : ℂ) * π * I = π * I + 2 * π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_two_pi_mul_I]; ring
  interval_cases n
  · right; right
    refine ⟨by rw [harg]; push_cast; ring, ?_⟩
    rw [hz]; push_cast
    rw [show (-1 : ℂ) * (3 * π * I) = -(3 * π * I) by ring, Complex.exp_neg, e3]; ring
  · left; refine ⟨by rw [harg]; simp, by rw [hz]; simp⟩
  · right; left
    refine ⟨by rw [harg]; push_cast; ring, ?_⟩
    rw [hz]; push_cast; rw [one_mul, e3]; ring

lemma hasDerivAt_branchLog (h : ζ ∈ branchHalfPlane β) : HasDerivAt (branchLog β) ζ⁻¹ ζ := by
  have h1 : HasDerivAt (fun w => Complex.log (w * threeHalvesRotation β)) (threeHalvesRotation β / (ζ * threeHalvesRotation β)) ζ :=
    (hasDerivAt_mul_const (threeHalvesRotation β)).clog (mul_threeHalvesRotation_mem_slitPlane h)
  have hc : threeHalvesRotation β ≠ 0 := Complex.exp_ne_zero _
  rw [show threeHalvesRotation β / (ζ * threeHalvesRotation β) = ζ⁻¹ by field_simp] at h1
  exact h1.add_const _

lemma hasDerivAt_twoThirdsPowBranch (h : ζ ∈ branchHalfPlane β) :
    HasDerivAt (twoThirdsPowBranch β) (2 / 3 * Complex.exp (-(1 / 3) * branchLog β ζ)) ζ := by
  refine ((hasDerivAt_branchLog h).const_mul (2 / 3 : ℂ)).cexp.congr_deriv ?_
  have hz := ne_zero_of_mem_branchHalfPlane h
  have : ζ⁻¹ = Complex.exp (-branchLog β ζ) := by rw [Complex.exp_neg, exp_branchLog hz]
  rw [this, mul_comm (Complex.exp (2 / 3 * branchLog β ζ)), mul_assoc, ← Complex.exp_add]; ring_nf

lemma exp_neg_third_mul_branchLog (ζ : ℂ) : Complex.exp (-(1 / 3) * branchLog β ζ) =
    (Real.exp (-(1 / 3) * Real.log ‖ζ‖) : ℂ) * Complex.exp ((((-(branchArg β ζ / 2)) : ℝ) : ℂ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, branchLog_re, branchArg] <;> ring

lemma differentiableOn_branchLog : DifferentiableOn ℂ (branchLog β) (branchHalfPlane β) :=
  fun _ h => (hasDerivAt_branchLog h).differentiableAt.differentiableWithinAt

lemma contDiffOn_branchLog : ContDiffOn ℝ ∞ (branchLog β) (branchHalfPlane β) :=
  (differentiableOn_branchLog.contDiffOn (isOpen_branchHalfPlane β)).restrict_scalars ℝ

lemma differentiableOn_twoThirdsPowBranch : DifferentiableOn ℂ (twoThirdsPowBranch β) (branchHalfPlane β) :=
  fun _ h => (hasDerivAt_twoThirdsPowBranch h).differentiableAt.differentiableWithinAt

lemma contDiffOn_twoThirdsPowBranch : ContDiffOn ℝ ∞ (twoThirdsPowBranch β) (branchHalfPlane β) :=
  (differentiableOn_twoThirdsPowBranch.contDiffOn (isOpen_branchHalfPlane β)).restrict_scalars ℝ

lemma contDiffOn_branchArg : ContDiffOn ℝ ∞ (branchArg β) (branchHalfPlane β) :=
  contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_branchLog)

section
variable {u₀ : ℂ}

lemma threeHalvesPow_mul_threeHalvesRotation_arg (hu : u₀ ≠ 0) : threeHalvesPow u₀ * threeHalvesRotation (arg u₀) = ((Real.exp (3 / 2 * Real.log ‖u₀‖) : ℝ) : ℂ) := by
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hu, threeHalvesRotation, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  rw [Complex.log]; push_cast; ring

lemma re_threeHalvesPow_mul_threeHalvesRotation_arg (hu : u₀ ≠ 0) : (threeHalvesPow u₀ * threeHalvesRotation (arg u₀)).re = ‖threeHalvesPow u₀‖ := by
  have h := threeHalvesPow_mul_threeHalvesRotation_arg hu
  have : ‖threeHalvesPow u₀‖ = ‖threeHalvesPow u₀ * threeHalvesRotation (arg u₀)‖ := by rw [norm_mul, norm_threeHalvesRotation, mul_one]
  rw [this, h, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma twoThirdsPowBranch_arg_threeHalvesPow (hu : u₀ ≠ 0) : twoThirdsPowBranch (arg u₀) (threeHalvesPow u₀) = u₀ := by
  have hL : branchLog (arg u₀) (threeHalvesPow u₀) = 3 / 2 * Complex.log u₀ := by
    rw [branchLog, threeHalvesPow_mul_threeHalvesRotation_arg hu, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.log]; push_cast; ring
  rw [twoThirdsPowBranch, hL, show (2 : ℂ) / 3 * (3 / 2 * Complex.log u₀) = Complex.log u₀ by ring, Complex.exp_log hu]

lemma mem_branchHalfPlane_of_norm_sub_lt_one (hu : u₀ ≠ 0) (h2 : 2 ≤ ‖threeHalvesPow u₀‖) {ζ : ℂ} (hζ : ‖ζ - threeHalvesPow u₀‖ < 1) :
    ζ ∈ branchHalfPlane (arg u₀) := by
  show 0 < (ζ * threeHalvesRotation (arg u₀)).re
  have e : ζ * threeHalvesRotation (arg u₀) = threeHalvesPow u₀ * threeHalvesRotation (arg u₀) + (ζ - threeHalvesPow u₀) * threeHalvesRotation (arg u₀) := by ring
  rw [e, Complex.add_re, re_threeHalvesPow_mul_threeHalvesRotation_arg hu]
  have : |((ζ - threeHalvesPow u₀) * threeHalvesRotation (arg u₀)).re| ≤ ‖ζ - threeHalvesPow u₀‖ := by
    have := Complex.abs_re_le_norm ((ζ - threeHalvesPow u₀) * threeHalvesRotation (arg u₀))
    rwa [norm_mul, norm_threeHalvesRotation, mul_one] at this
  linarith [abs_le.1 this]
end

end BranchedChartPullback
end MonopoleEquations
