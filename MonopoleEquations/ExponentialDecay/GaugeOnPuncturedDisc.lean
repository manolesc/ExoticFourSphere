import MonopoleEquations.ExponentialDecay.CylinderPotentialCoordinates
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

section
variable {s₁ : ℝ} {gh : ℂ → GaugeAmbientAlgebra 2 2}

theorem add_two_pi_I_eq_of_antiperiodic (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I))
    (w : ℂ) (hw : w.re < s₁) : gh (w + 2 * Real.pi * Complex.I) = gh w := by
  have hu1 : star imaginaryUnitGauge * imaginaryUnitGauge = 1 := Unitary.star_mul_self_of_mem hnu
  have sh : ∀ x : ℂ, x.re < s₁ → gh (x + (Real.pi : ℂ) * Complex.I) = star imaginaryUnitGauge * gh x * imaginaryUnitGauge := by
    intro x hx
    rw [mul_assoc, hp x hx, ← mul_assoc, hu1, one_mul]
  have hw' : (w + (Real.pi : ℂ) * Complex.I).re < s₁ := by simpa using hw
  have e : w + 2 * Real.pi * Complex.I = w + (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by ring
  rw [e, sh _ hw', sh _ hw]
  have hN : star (imaginaryUnitGauge * imaginaryUnitGauge) * (imaginaryUnitGauge * imaginaryUnitGauge) = 1 := Unitary.star_mul_self_of_mem (mul_mem hnu hnu)
  calc star imaginaryUnitGauge * (star imaginaryUnitGauge * gh w * imaginaryUnitGauge) * imaginaryUnitGauge = star (imaginaryUnitGauge * imaginaryUnitGauge) * (gh w * (imaginaryUnitGauge * imaginaryUnitGauge)) := by
        simp only [star_mul, mul_assoc]
    _ = star (imaginaryUnitGauge * imaginaryUnitGauge) * (imaginaryUnitGauge * imaginaryUnitGauge) * gh w := by rw [← imaginaryUnitGauge_mul_self_commute]; simp only [mul_assoc]
    _ = gh w := by rw [hN, one_mul]

theorem add_int_mul_two_pi_I_eq_of_antiperiodic (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I)) (k : ℤ) :
    ∀ w : ℂ, w.re < s₁ → gh (w + k * (2 * Real.pi * Complex.I)) = gh w := by
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have hr : (w + (((k : ℤ)) : ℂ) * (2 * Real.pi * Complex.I)).re < s₁ := by simpa using hw
    have e : w + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        w + (((k : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [e, add_two_pi_I_eq_of_antiperiodic hnu hp _ hr, ih w hw]
  | pred k ih =>
    intro w hw
    have hr : (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)).re < s₁ := by simpa using hw
    have e : w + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [← add_two_pi_I_eq_of_antiperiodic hnu hp _ hr, ← e, ih w hw]

def gaugeOnPuncturedDisc (s₁ : ℝ) (gh : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 :=
  if z ≠ 0 ∧ ‖z‖ < Real.exp s₁ then gh (Complex.log z) else 1

theorem gaugeOnPuncturedDisc_exp (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I))
    (w : ℂ) (hw : w.re < s₁) : gaugeOnPuncturedDisc s₁ gh (Complex.exp w) = gh w := by
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  have hn : ‖Complex.exp w‖ < Real.exp s₁ := by rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hw
  rw [gaugeOnPuncturedDisc, if_pos ⟨hne, hn⟩]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log hne)
  rw [hk]
  exact add_int_mul_two_pi_I_eq_of_antiperiodic hnu hp k w hw

theorem gaugeOnPuncturedDisc_eq_of_exp_eq (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I))
    (w y : ℂ) (hy : Complex.exp w = y) (hn : ‖y‖ < Real.exp s₁) : gaugeOnPuncturedDisc s₁ gh y = gh w := by
  subst hy
  rw [Complex.norm_exp, Real.exp_lt_exp] at hn
  exact gaugeOnPuncturedDisc_exp hnu hp w hn

theorem isOpen_puncturedPlane_inter_ball (s₁ : ℝ) : IsOpen (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) :=
  isOpen_compl_singleton.inter isOpen_ball

theorem mem_puncturedPlane_inter_ball_iff {s₁ : ℝ} {z : ℂ} : z ∈ puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁) ↔ z ≠ 0 ∧ ‖z‖ < Real.exp s₁ := by
  simp [puncturedPlane]

theorem log_re_lt_of_norm_lt_exp {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ < Real.exp s₁) : (Complex.log z).re < s₁ := by
  rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz.1)]
  exact hz.2

theorem contDiffAt_gaugeOnPuncturedDisc_of_local_log (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I))
    (hsm : ContDiffOn ℝ ∞ gh (PlanarFieldEquations.leftHalfPlane s₁)) {z : ℂ} (hz : z ∈ puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁))
    (L : ℂ → ℂ) (hL : ContDiffAt ℝ ∞ L z) (hLe : ∀ᶠ y in 𝓝 z, Complex.exp (L y) = y) :
    ContDiffAt ℝ ∞ (gaugeOnPuncturedDisc s₁ gh) z := by
  have hLz : (L z).re < s₁ := by
    have h1 : Complex.exp (L z) = z := hLe.self_of_nhds
    have h2 := (mem_puncturedPlane_inter_ball_iff.1 hz).2
    rw [← h1, Complex.norm_exp, Real.exp_lt_exp] at h2
    exact h2
  have hU : IsOpen (PlanarFieldEquations.leftHalfPlane s₁) := isOpen_lt Complex.continuous_re continuous_const
  have hg : ContDiffAt ℝ ∞ gh (L z) := hsm.contDiffAt (hU.mem_nhds hLz)
  refine (hg.comp z hL).congr_of_eventuallyEq ?_
  filter_upwards [hLe, (isOpen_puncturedPlane_inter_ball s₁).mem_nhds hz] with y hy hyS
  exact gaugeOnPuncturedDisc_eq_of_exp_eq hnu hp (L y) y hy (mem_puncturedPlane_inter_ball_iff.1 hyS).2

theorem contDiffOn_gaugeOnPuncturedDisc (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I))
    (hsm : ContDiffOn ℝ ∞ gh (PlanarFieldEquations.leftHalfPlane s₁)) : ContDiffOn ℝ ∞ (gaugeOnPuncturedDisc s₁ gh) (puncturedPlane ∩ ball (0 : ℂ) (Real.exp s₁)) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hz0 := (mem_puncturedPlane_inter_ball_iff.1 hz).1
  by_cases hs : z ∈ Complex.slitPlane
  · refine contDiffAt_gaugeOnPuncturedDisc_of_local_log hnu hp hsm hz Complex.log ((Complex.contDiffAt_log hs).restrict_scalars ℝ) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with y hy
    exact Complex.exp_log hy
  · have hs' : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      have h1 : z.im = 0 := hs.2
      have h2 : z.re ≠ 0 := fun h => hz0 (Complex.ext h h1)
      left; simp; exact lt_of_le_of_ne hs.1 h2
    refine contDiffAt_gaugeOnPuncturedDisc_of_local_log hnu hp hsm hz (fun y => Complex.log (-y) + Real.pi * Complex.I)
      ((((Complex.contDiffAt_log hs').restrict_scalars ℝ).comp z contDiff_neg.contDiffAt).add
        contDiffAt_const) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with y hy
    have hy' : -y ≠ 0 := neg_ne_zero.2 hy
    rw [Complex.exp_add, Complex.exp_log hy', Complex.exp_pi_mul_I]
    ring

theorem gaugeOnPuncturedDisc_mem_unitary (hun : ∀ w ∈ PlanarFieldEquations.leftHalfPlane s₁, gh w ∈ unitary (GaugeAmbientAlgebra 2 2)) (z : ℂ) :
    gaugeOnPuncturedDisc s₁ gh z ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  unfold gaugeOnPuncturedDisc
  split_ifs with h
  · exact hun _ (log_re_lt_of_norm_lt_exp h)
  · exact one_mem _

theorem gaugeOnPuncturedDisc_mul_imaginaryUnitGauge (hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hp : ∀ w : ℂ, w.re < s₁ → gh w * imaginaryUnitGauge = imaginaryUnitGauge * gh (w + (Real.pi : ℂ) * Complex.I)) (z : ℂ) :
    gaugeOnPuncturedDisc s₁ gh z * imaginaryUnitGauge = imaginaryUnitGauge * gaugeOnPuncturedDisc s₁ gh (-z) := by
  by_cases h : z ≠ 0 ∧ ‖z‖ < Real.exp s₁
  · have e1 : gaugeOnPuncturedDisc s₁ gh z = gh (Complex.log z) := by rw [gaugeOnPuncturedDisc, if_pos h]
    have e2 : gaugeOnPuncturedDisc s₁ gh (-z) = gh (Complex.log z + Real.pi * Complex.I) := by
      refine gaugeOnPuncturedDisc_eq_of_exp_eq hnu hp _ _ ?_ (by rw [norm_neg]; exact h.2)
      rw [Complex.exp_add, Complex.exp_log h.1, Complex.exp_pi_mul_I]; ring
    rw [e1, e2]
    exact hp _ (log_re_lt_of_norm_lt_exp h)
  · have h' : ¬(-z ≠ 0 ∧ ‖-z‖ < Real.exp s₁) := by rwa [neg_ne_zero, norm_neg]
    rw [gaugeOnPuncturedDisc, gaugeOnPuncturedDisc, if_neg h, if_neg h', one_mul, mul_one]
end
end CylinderExpBoundedPotentials
end MonopoleEquations
