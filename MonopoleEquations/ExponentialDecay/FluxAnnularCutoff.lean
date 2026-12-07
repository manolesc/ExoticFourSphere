import Mathlib
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration

abbrev smoothTransition : ℝ → ℝ := Real.smoothTransition

theorem contDiff_smoothTransition : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff

theorem differentiableAt_smoothTransition (x : ℝ) : DifferentiableAt ℝ smoothTransition x :=
  (contDiff_smoothTransition.differentiable (by simp)).differentiableAt

theorem deriv_smoothTransition_of_neg {x : ℝ} (hx : x < 0) : deriv smoothTransition x = 0 := by
  have : smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [this.deriv_eq]; simp

theorem deriv_smoothTransition_of_one_lt {x : ℝ} (hx : 1 < x) : deriv smoothTransition x = 0 := by
  have : smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [this.deriv_eq]; simp

theorem continuous_deriv_smoothTransition : Continuous (deriv smoothTransition) := contDiff_smoothTransition.continuous_deriv (by simp)

theorem exists_abs_deriv_smoothTransition_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv smoothTransition x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x < 0
  · simp [deriv_smoothTransition_of_neg h0]
  by_cases h1 : 1 < x
  · simp [deriv_smoothTransition_of_one_lt h1]
  have := hK x ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

def innerCutoff (ρ r : ℝ) : ℝ := smoothTransition (4 * r / ρ - 2)
def outerCutoff (L r : ℝ) : ℝ := smoothTransition (L + 1 - r)
def annularCutoff (ρ L r : ℝ) : ℝ := innerCutoff ρ r * outerCutoff L r

theorem contDiff_innerCutoff (ρ : ℝ) : ContDiff ℝ ∞ (innerCutoff ρ) := contDiff_smoothTransition.comp (by fun_prop)
theorem contDiff_outerCutoff (L : ℝ) : ContDiff ℝ ∞ (outerCutoff L) := contDiff_smoothTransition.comp (by fun_prop)
theorem contDiff_annularCutoff (ρ L : ℝ) : ContDiff ℝ ∞ (annularCutoff ρ L) := (contDiff_innerCutoff ρ).mul (contDiff_outerCutoff L)

theorem hasDerivAt_innerCutoff (ρ r : ℝ) : HasDerivAt (innerCutoff ρ) (deriv smoothTransition (4 * r / ρ - 2) * (4 / ρ)) r := by
  have h1 : HasDerivAt (fun r : ℝ => 4 * r / ρ - 2) (4 / ρ) r := by
    have := ((hasDerivAt_id r).const_mul 4).div_const ρ |>.sub_const 2
    simpa using this
  exact (differentiableAt_smoothTransition _).hasDerivAt.comp r h1

theorem hasDerivAt_outerCutoff (L r : ℝ) : HasDerivAt (outerCutoff L) (deriv smoothTransition (L + 1 - r) * (-1)) r := by
  have h1 : HasDerivAt (fun r : ℝ => L + 1 - r) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (L + 1)
  exact (differentiableAt_smoothTransition _).hasDerivAt.comp r h1

theorem innerCutoff_eq_zero_of_le_half {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ≤ ρ / 2) : innerCutoff ρ r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hρ]; linarith

theorem innerCutoff_eq_one_of_le {ρ r : ℝ} (hρ : 0 < ρ) (hr : 3 * ρ / 4 ≤ r) : innerCutoff ρ r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hρ]; linarith

theorem outerCutoff_eq_one_of_le {L r : ℝ} (hr : r ≤ L) : outerCutoff L r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem outerCutoff_eq_zero_of_add_one_le {L r : ℝ} (hr : L + 1 ≤ r) : outerCutoff L r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_innerCutoff_eq_zero {ρ r : ℝ} (hρ : 0 < ρ) (hr : r < ρ / 2 ∨ 3 * ρ / 4 < r) : deriv (innerCutoff ρ) r = 0 := by
  rw [(hasDerivAt_innerCutoff ρ r).deriv]
  rcases hr with hr | hr
  · rw [deriv_smoothTransition_of_neg]; · ring
    rw [sub_neg, div_lt_iff₀ hρ]; linarith
  · rw [deriv_smoothTransition_of_one_lt]; · ring
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hρ]; linarith

theorem deriv_outerCutoff_eq_zero {L r : ℝ} (hr : r < L ∨ L + 1 < r) : deriv (outerCutoff L) r = 0 := by
  rw [(hasDerivAt_outerCutoff L r).deriv]
  rcases hr with hr | hr
  · rw [deriv_smoothTransition_of_one_lt (by linarith)]; ring
  · rw [deriv_smoothTransition_of_neg (by linarith)]; ring

theorem abs_deriv_innerCutoff_le {K ρ : ℝ} (hρ : 0 < ρ) (hK : ∀ x, |deriv smoothTransition x| ≤ K) (r : ℝ) :
    |deriv (innerCutoff ρ) r| ≤ 4 * K / ρ := by
  rw [(hasDerivAt_innerCutoff ρ r).deriv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 / ρ)]
  calc |deriv smoothTransition (4 * r / ρ - 2)| * (4 / ρ) ≤ K * (4 / ρ) :=
        mul_le_mul_of_nonneg_right (hK _) (by positivity)
    _ = 4 * K / ρ := by ring

theorem abs_deriv_outerCutoff_le {K L : ℝ} (hK : ∀ x, |deriv smoothTransition x| ≤ K) (r : ℝ) : |deriv (outerCutoff L) r| ≤ K := by
  rw [(hasDerivAt_outerCutoff L r).deriv]; simpa using hK (L + 1 - r)

theorem deriv_annularCutoff (ρ L r : ℝ) : deriv (annularCutoff ρ L) r = deriv (innerCutoff ρ) r * outerCutoff L r + innerCutoff ρ r * deriv (outerCutoff L) r :=
  ((hasDerivAt_innerCutoff ρ r).mul (hasDerivAt_outerCutoff L r)).deriv.trans (by rw [(hasDerivAt_innerCutoff ρ r).deriv, (hasDerivAt_outerCutoff L r).deriv])

theorem deriv_annularCutoff_eq_inner_of_lt {ρ L r : ℝ} (hr : r < L) : deriv (annularCutoff ρ L) r = deriv (innerCutoff ρ) r := by
  rw [deriv_annularCutoff, outerCutoff_eq_one_of_le hr.le, deriv_outerCutoff_eq_zero (Or.inl hr)]; ring

theorem deriv_annularCutoff_eq_outer_of_lt {ρ L r : ℝ} (hρ : 0 < ρ) (hr : 3 * ρ / 4 < r) : deriv (annularCutoff ρ L) r = deriv (outerCutoff L) r := by
  rw [deriv_annularCutoff, innerCutoff_eq_one_of_le hρ hr.le, deriv_innerCutoff_eq_zero hρ (Or.inr hr)]; ring

theorem annularCutoff_eq_zero_of_le_half {ρ L r : ℝ} (hρ : 0 < ρ) (hr : r ≤ ρ / 2) : annularCutoff ρ L r = 0 := by
  simp [annularCutoff, innerCutoff_eq_zero_of_le_half hρ hr]

theorem annularCutoff_eq_zero_of_add_one_le {ρ L r : ℝ} (hr : L + 1 ≤ r) : annularCutoff ρ L r = 0 := by
  simp [annularCutoff, outerCutoff_eq_zero_of_add_one_le hr]

theorem annularCutoff_mem_Icc (ρ L r : ℝ) : 0 ≤ annularCutoff ρ L r ∧ annularCutoff ρ L r ≤ 1 := by
  unfold annularCutoff innerCutoff outerCutoff
  have a := Real.smoothTransition.nonneg (4 * r / ρ - 2)
  have b := Real.smoothTransition.le_one (4 * r / ρ - 2)
  have c := Real.smoothTransition.nonneg (L + 1 - r)
  have d := Real.smoothTransition.le_one (L + 1 - r)
  exact ⟨mul_nonneg a c, mul_le_one₀ b c d⟩

end FluxCutoffIntegration
end MonopoleEquations
