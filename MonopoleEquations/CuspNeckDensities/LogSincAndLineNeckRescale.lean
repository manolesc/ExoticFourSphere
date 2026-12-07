import MonopoleEquations.CuspNeckDensities.HolomorphicCoordFamilyJetBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


theorem lineNeckRescale_eq_neckRescale {G Gi : ℝ → ℝ} {A A' x : ℝ} (h0 : 0 < x) (h1 : x < A) : lineNeckRescale G Gi A A' x = neckRescale G Gi A A' x := by
  simp only [lineNeckRescale, if_neg (not_le.mpr h0), if_neg (not_le.mpr h1)]

theorem exists_pos_le_deriv_lineNeckRescale [Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ c : ℝ, 0 < c ∧
    ∀ A A' x, 0 < A → A ≤ 3 * A' → A' ≤ 3 * A → 0 < x → x < A →
      c ≤ deriv (lineNeckRescale G Gi A A') x ∧ (x ≤ 5 / 6 * A → c * x ≤ lineNeckRescale G Gi A A' x) := by
  obtain ⟨c, c0, -, hc⟩ := ((@Fact.out NeckRescaleProperties _) G Gi hG).2.2 3 0 (by norm_num)
  have key : ∀ A A' x, 0 < A → A ≤ 3 * A' → A' ≤ 3 * A → 0 < x → x < A → x ≤ 5 / 6 * A →
      c ≤ deriv (lineNeckRescale G Gi A A') x ∧ c * x ≤ lineNeckRescale G Gi A A' x := by
    intro A A' x hA h1 h2 x0 x1 x2
    have := hc A A' x hA (by linarith) (by linarith) x0 x2
    have e : lineNeckRescale G Gi A A' =ᶠ[𝓝 x] neckRescale G Gi A A' := by
      filter_upwards [lt_mem_nhds x0, gt_mem_nhds x1] with y y0 y1 using lineNeckRescale_eq_neckRescale y0 y1
    rw [e.deriv_eq, lineNeckRescale_eq_neckRescale x0 x1]; exact this
  refine ⟨c, c0, fun A A' x hA h1 h2 x0 x1 => ⟨?_, fun x2 => (key A A' x hA h1 h2 x0 x1 x2).2⟩⟩
  rcases le_total x (5 / 6 * A) with x2 | x2
  · exact (key A A' x hA h1 h2 x0 x1 x2).1
  · have hA' : 0 < A' := by linarith
    have e : lineNeckRescale G Gi A A' = fun y => A' - lineNeckRescale G Gi A A' (A - y) := by
      funext y
      have := lineNeckRescale_sub_left hG hA hA' (A - y)
      rw [sub_sub_cancel] at this; linarith
    have d : deriv (lineNeckRescale G Gi A A') x = deriv (lineNeckRescale G Gi A A') (A - x) := by
      conv_lhs => rw [e]
      rw [deriv_const_sub, deriv_comp_const_sub]; ring
    rw [d]
    exact (key A A' (A - x) hA h1 h2 (by linarith) (by linarith) (by linarith)).1

theorem lineNeckRescale_strictMono [Fact NeckRescalingFamilyProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) {A A' : ℝ} (h : 0 < A) (h' : 0 < A') :
    StrictMono (lineNeckRescale G Gi A A') := strictMono_of_deriv_pos (fun x => deriv_lineNeckRescale_pos hG h h' x)

section
variable [Fact ProfileFunctionProperties]

theorem selfInteractionTerm_add_farInteractionTerm {A t lam : ℝ} (hA : 0 < A) (ht : 0 < t) (h0 : t * A < 1) (h1 : 0 < A + lam) (h2 : t * (A + lam) < 1) :
    selfInteractionTerm A t lam + farInteractionTerm A t lam =
      -2 * Real.log (Real.sin (π * (t * (A + lam))) / π) + 2 * Real.log (Real.sin (π * (t * A)) / π) := by
  have Pf := (@Fact.out ProfileFunctionProperties _)
  rw [Pf.ownTerm_eq_sub_profile A t lam hA ht h0 h1 h2, farInteractionTerm]
  have s1 := Pf.profile_add_profile_one_sub (t * (A + lam)) ⟨by positivity, h2⟩
  have s2 := Pf.profile_add_profile_one_sub (t * A) ⟨by positivity, h0⟩
  linarith

theorem sin_pi_mul_div_pi_eq_mul_sinc {z : ℝ} (hz : 0 < z) : Real.sin (π * z) / π = z * Real.sinc (π * z) := by
  have : π * z ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero this]
  field_simp

def logSincPi (x : ℝ) : ℝ := Real.log (Real.sinc (π * x))

theorem isSmoothNear_logSincPi {x : ℝ} (hx : |x| < 1) : IsSmoothNear logSincPi x := by
  have Pf := (@Fact.out ProfileFunctionProperties _)
  have ho : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  have hy' : |y| < 1 := hy
  have p : 0 < Real.sinc (π * y) := Pf.contDiff_sinc_and_pos.2 _ (by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  exact ((Pf.contDiff_sinc_and_pos.1.comp (contDiff_const.mul contDiff_id)).contDiffAt).log p.ne'

theorem log_sin_difference_rescale_eq {A t ν Y r : ℝ} (hA : 0 < A) (ht : 0 < t) (h0 : 0 ≤ ν) (h2 : t * (A + ν) < 1) (hY : 0 < Y) (hr : 0 < r) :
    -2 * Real.log (Real.sin (π * (t * (A + ν))) / π) + 2 * Real.log (Real.sin (π * (t * A)) / π) +
      2 * Real.log (r * Y) =
    -2 * Real.log (A / Y + ν / Y) + 2 * Real.log (A * r) - 2 * logSincPi (t * (A + ν)) + 2 * logSincPi (t * A) := by
  have Pf := (@Fact.out ProfileFunctionProperties _)
  have z1 : 0 < t * (A + ν) := by positivity
  have z0 : 0 < t * A := by positivity
  have z0' : t * A < 1 := by nlinarith
  have p1 : 0 < Real.sinc (π * (t * (A + ν))) := Pf.contDiff_sinc_and_pos.2 _ (by
    rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])
  have p0 : 0 < Real.sinc (π * (t * A)) := Pf.contDiff_sinc_and_pos.2 _ (by
    rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])
  have hAν : 0 < A + ν := by linarith
  rw [sin_pi_mul_div_pi_eq_mul_sinc z1, sin_pi_mul_div_pi_eq_mul_sinc z0, Real.log_mul z1.ne' p1.ne', Real.log_mul z0.ne' p0.ne', Real.log_mul ht.ne' hAν.ne',
    Real.log_mul ht.ne' hA.ne', Real.log_mul hr.ne' hY.ne', Real.log_mul hA.ne' hr.ne', ← add_div,
    Real.log_div hAν.ne' hY.ne', logSincPi, logSincPi]
  ring
end

end MonopoleEquations.LongNeckCharts
