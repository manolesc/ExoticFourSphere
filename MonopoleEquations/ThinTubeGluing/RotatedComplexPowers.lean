import MonopoleEquations.ThinTubeGluing.FrameChangeQuaternionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions

def rotatedThreeHalvesPow (β : ℝ) : ℂ → ℂ := fun u => Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I))
def rotatedHalfArg (β : ℝ) : ℂ → ℝ := fun u => (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2
def rotatedTwoThirdsPow (β : ℝ) : ℂ → ℂ := fun w =>
  Complex.exp (β * Complex.I) * (w * Complex.exp (-(3 / 2) * β * Complex.I)) ^ (2 / 3 : ℂ)
def rotatedHalfPlane (β : ℝ) : Set ℂ := {u | 0 < (u * Complex.exp (-β * Complex.I)).re}
def rotatedSlitPlane (β : ℝ) : Set ℂ := {w | w * Complex.exp (-(3 / 2) * β * Complex.I) ∈ slitPlane}

theorem arg_exp_eq_im {z : ℂ} (h1 : -Real.pi < z.im) (h2 : z.im ≤ Real.pi) : arg (Complex.exp z) = z.im := by
  rw [← Complex.log_im, Complex.log_exp h1 h2]

theorem arg_cpow_eq_arg_mul_re {v : ℂ} (hv : v ≠ 0) {y : ℂ} (hy : y.im = 0) (h1 : -Real.pi < arg v * y.re)
    (h2 : arg v * y.re ≤ Real.pi) : arg (v ^ y) = arg v * y.re := by
  have him : (Complex.log v * y).im = arg v * y.re := by simp [Complex.mul_im, hy, Complex.log_im]
  rw [Complex.cpow_def_of_ne_zero hv, arg_exp_eq_im (him ▸ h1) (him ▸ h2), him]

theorem cpow_three_halves_mem_slitPlane_of_re_pos {v : ℂ} (hv : 0 < v.re) : v ^ (3 / 2 : ℂ) ∈ slitPlane := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have ha : |arg v| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
  have hr : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  have hi : (3 / 2 : ℂ).im = 0 := by norm_num
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have hp := Real.pi_pos
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, ?_⟩
  · rw [arg_cpow_eq_arg_mul_re hv0 hi (by rw [hr]; nlinarith) (by rw [hr]; nlinarith), hr]
    intro h; nlinarith
  · rw [Ne, Complex.cpow_eq_zero_iff]; tauto

theorem cpow_three_halves_cpow_two_thirds {v : ℂ} (hv : 0 < v.re) : (v ^ (3 / 2 : ℂ)) ^ (2 / 3 : ℂ) = v := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have ha : |arg v| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have hp := Real.pi_pos
  have him : (Complex.log v * (3 / 2 : ℂ)).im = arg v * (3 / 2) := by
    simp [Complex.mul_im, Complex.log_im]
  rw [← Complex.cpow_mul _ (by rw [him]; nlinarith) (by rw [him]; nlinarith)]
  norm_num

theorem cpow_two_thirds_cpow_three_halves {w : ℂ} (_hw : w ∈ slitPlane) : (w ^ (2 / 3 : ℂ)) ^ (3 / 2 : ℂ) = w := by
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  have hp := Real.pi_pos
  have him : (Complex.log w * (2 / 3 : ℂ)).im = arg w * (2 / 3) := by
    simp [Complex.mul_im, Complex.log_im]
  rw [← Complex.cpow_mul _ (by rw [him]; nlinarith) (by rw [him]; nlinarith)]
  norm_num

theorem isOpen_rotatedHalfPlane (β : ℝ) : IsOpen (rotatedHalfPlane β) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))

theorem isOpen_rotatedSlitPlane (β : ℝ) : IsOpen (rotatedSlitPlane β) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)

theorem mul_exp_neg_mem_slitPlane_of_mem_rotatedHalfPlane {β : ℝ} {u : ℂ} (hu : u ∈ rotatedHalfPlane β) : u * Complex.exp (-β * Complex.I) ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl hu)

theorem rotatedThreeHalvesPow_mem_rotatedSlitPlane {β : ℝ} {u : ℂ} (hu : u ∈ rotatedHalfPlane β) : rotatedThreeHalvesPow β u ∈ rotatedSlitPlane β := by
  show rotatedThreeHalvesPow β u * _ ∈ slitPlane
  have : rotatedThreeHalvesPow β u * Complex.exp (-(3 / 2) * β * Complex.I) = threeHalvesPow (u * Complex.exp (-β * Complex.I)) := by
    rw [rotatedThreeHalvesPow, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    ring_nf; rw [Complex.exp_zero, mul_one]
  rw [this]; exact cpow_three_halves_mem_slitPlane_of_re_pos hu

theorem rotatedTwoThirdsPow_rotatedThreeHalvesPow {β : ℝ} {u : ℂ} (hu : u ∈ rotatedHalfPlane β) : rotatedTwoThirdsPow β (rotatedThreeHalvesPow β u) = u := by
  have : rotatedThreeHalvesPow β u * Complex.exp (-(3 / 2) * β * Complex.I) = threeHalvesPow (u * Complex.exp (-β * Complex.I)) := by
    rw [rotatedThreeHalvesPow, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    ring_nf; rw [Complex.exp_zero, mul_one]
  rw [rotatedTwoThirdsPow, this, threeHalvesPow, cpow_three_halves_cpow_two_thirds hu, mul_comm u, ← mul_assoc, ← Complex.exp_add]
  ring_nf; rw [Complex.exp_zero, one_mul]

theorem rotatedThreeHalvesPow_rotatedTwoThirdsPow {β : ℝ} {w : ℂ} (hw : w ∈ rotatedSlitPlane β) : rotatedThreeHalvesPow β (rotatedTwoThirdsPow β w) = w := by
  have e1 : rotatedTwoThirdsPow β w * Complex.exp (-β * Complex.I) = (w * Complex.exp (-(3 / 2) * β * Complex.I)) ^ (2 / 3 : ℂ) := by
    rw [rotatedTwoThirdsPow, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    ring_nf; rw [Complex.exp_zero, mul_one]
  rw [rotatedThreeHalvesPow, e1, threeHalvesPow, cpow_two_thirds_cpow_three_halves hw, mul_comm w, ← mul_assoc, ← Complex.exp_add]
  ring_nf; rw [Complex.exp_zero, one_mul]

theorem differentiableOn_rotatedTwoThirdsPow (β : ℝ) : DifferentiableOn ℂ (rotatedTwoThirdsPow β) (rotatedSlitPlane β) := by
  intro w hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w * Complex.exp (-(3 / 2) * β * Complex.I)) w :=
    differentiableAt_id.mul_const _
  exact ((h1.cpow_const hw).const_mul _).differentiableWithinAt

theorem contDiffOn_rotatedTwoThirdsPow (β : ℝ) : ContDiffOn ℝ ∞ (rotatedTwoThirdsPow β) (rotatedSlitPlane β) :=
  ((differentiableOn_rotatedTwoThirdsPow β).contDiffOn (isOpen_rotatedSlitPlane β)).restrict_scalars ℝ

end RotatedPowerFrameChange
end MonopoleEquations
