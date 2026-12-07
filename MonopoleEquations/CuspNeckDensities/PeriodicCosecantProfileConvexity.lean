import MonopoleEquations.CuspNeckDensities.PeriodicCosecantProfileSmoothness
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {sm : ℝ → ℝ}

lemma deriv_deriv_twoLogCosecantProfile_sub_pos (L : TwoLogCosecantProfileProperties) {τ c x : ℝ} (hτ : 0 ≤ τ) (ha : 0 < x - c) (hτa : τ * (x - c) < 1) :
    0 < deriv (deriv (fun y => twoLogCosecantProfile τ (y - c))) x := by
  have hτ' : |τ * (x - c)| < 1 := by rw [abs_of_nonneg (mul_nonneg hτ ha.le)]; exact hτa
  rw [deriv_deriv_twoLogCosecantProfile_comp_sub L ha hτ']
  have d2 := (L.deriv_deriv_eq_two_mul_exp τ (x - c) hτ ha hτa).2
  have : 0 < 2 / (x - c) ^ 2 := div_pos (by norm_num) (pow_pos ha 2)
  linarith

lemma neg_le_deriv_deriv_periodicCosecantProfile (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s P : ℝ} (hs : 1 ≤ s) (hP : 4 < P) {C0 : ℝ}
    (hC0 : ∀ x, deriv (deriv sm) x ≤ C0) (x : ℝ) :
    -((2 * max C0 0 + 1) / s) ≤ deriv (deriv (periodicCosecantProfile sm s P)) x := by
  have hA : 0 < P + 2 * s := by linarith
  have hτ : 0 ≤ (P + 2 * s)⁻¹ := (inv_pos.2 hA).le
  have hs0 : 0 < s := by linarith
  have hCs : (2 * max C0 0 + 1) / s = 2 / s * max C0 0 + 1 / s := by ring
  have h1s : 0 < 1 / s := one_div_pos.2 hs0
  have h2s : 0 ≤ 2 / s * max C0 0 := mul_nonneg (div_nonneg (by norm_num) hs0.le) (le_max_right _ _)
  obtain ⟨j, hj | hj⟩ := exists_int_abs_sub_lt_or_mem_Ioo hP x
  · have hev : periodicCosecantProfile sm s P =ᶠ[𝓝 x] fun y => twoLogCosecantProfile (P + 2 * s)⁻¹ (sm (y - j * P) + s) := by
      filter_upwards [(isOpen_lt (by fun_prop) continuous_const :
        IsOpen {y : ℝ | |y - j * P| < P / 2}).mem_nhds hj] with y hy
      exact periodicCosecantProfile_eq_of_abs_sub_le hsm (by linarith) j hy.le
    have b := hsm.abs_bounds_and_deriv_bounds (x - j * P)
    have hab := abs_nonneg (x - j * P)
    have hsmle : sm (x - j * P) ≤ P / 2 := by
      rcases le_or_gt 1 |x - j * P| with h | h
      · rw [hsm.eq_abs_of_one_le_abs _ h]; linarith
      · linarith [b.2.1]
    have ha : 0 < sm (x - j * P) + s := by linarith [b.1]
    have hsa : s ≤ sm (x - j * P) + s := by linarith [b.1]
    have hhalf : (P + 2 * s)⁻¹ * (sm (x - j * P) + s) ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hA]; linarith
    have hlt : (P + 2 * s)⁻¹ * (sm (x - j * P) + s) < 1 := by linarith
    have habs : |(P + 2 * s)⁻¹ * (sm (x - j * P) + s)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hτ ha.le)]; exact hlt
    rw [hev.deriv.deriv_eq, deriv_deriv_twoLogCosecantProfile_comp_smoothAbs hsm L ha habs]
    have d1 := L.deriv_nonpos_and_ge_neg_two_div _ _ hτ ha hhalf
    have d2 := (L.deriv_deriv_eq_two_mul_exp _ _ hτ ha hlt).2
    have hp2 : 0 < 2 / (sm (x - j * P) + s) ^ 2 := div_pos (by norm_num) (pow_pos ha 2)
    have hsm2 := b.2.2.2
    have t1 : 0 ≤ deriv (deriv (twoLogCosecantProfile (P + 2 * s)⁻¹)) (sm (x - j * P) + s) * deriv sm (x - j * P) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have t2 : -(2 / (sm (x - j * P) + s) * deriv (deriv sm) (x - j * P)) ≤
        deriv (twoLogCosecantProfile (P + 2 * s)⁻¹) (sm (x - j * P) + s) * deriv (deriv sm) (x - j * P) := by
      have := mul_le_mul_of_nonneg_right d1.1 hsm2
      rw [neg_div, neg_mul] at this; exact this
    have t3 : 2 / (sm (x - j * P) + s) ≤ 2 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hsa
    have hderiv : 2 / (sm (x - j * P) + s) * deriv (deriv sm) (x - j * P) ≤ 2 / s * max C0 0 :=
      mul_le_mul t3 ((hC0 _).trans (le_max_left _ _)) hsm2 (div_nonneg (by norm_num) hs0.le)
    rw [hCs]; linarith
  · have hev : periodicCosecantProfile sm s P =ᶠ[𝓝 x] fun y => twoLogCosecantProfile (P + 2 * s)⁻¹ (y - (j * P - s)) := by
      filter_upwards [(isOpen_betweenMultiplesWindow j).preimage (by fun_prop : Continuous fun y : ℝ => (P, y)) |>.mem_nhds
        (show (P, x) ∈ betweenMultiplesWindow j from ⟨hP, hj⟩)] with y hy
      rw [periodicCosecantProfile_eq_of_sub_int_mul_mem_Icc hsm L hs0.le hP j hy.2.1.le hy.2.2.le]; congr 1; ring
    have hpos : 0 < x - (j * P - s) := by linarith [hj.1]
    have hlt : (P + 2 * s)⁻¹ * (x - (j * P - s)) < 1 := by
      rw [inv_mul_lt_iff₀ hA]; linarith [hj.2]
    rw [hev.deriv.deriv_eq]
    have := deriv_deriv_twoLogCosecantProfile_sub_pos L hτ hpos hlt
    rw [hCs]; linarith

lemma deriv_deriv_periodicCosecantProfile_pos (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s P : ℝ} (hs : 1 ≤ s) (hP : 4 < P) (x : ℝ)
    (h1 : 1 < x) (h2 : x < P - 1) : 0 < deriv (deriv (periodicCosecantProfile sm s P)) x := by
  have hA : 0 < P + 2 * s := by linarith
  have hev : periodicCosecantProfile sm s P =ᶠ[𝓝 x] fun y => twoLogCosecantProfile (P + 2 * s)⁻¹ (y - (-s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with y hy
    rw [periodicCosecantProfile_eq_of_mem_Icc hsm L (by linarith) hP hy.1.le hy.2.le, sub_neg_eq_add]
  rw [hev.deriv.deriv_eq]
  exact deriv_deriv_twoLogCosecantProfile_sub_pos L (inv_pos.2 hA).le (by linarith) (by rw [inv_mul_lt_iff₀ hA]; linarith)

end MonopoleEquations.PeriodicCosecantProfile

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.PeriodicCosecantProfile

theorem periodicCosecantProfileProperties [Fact TwoLogCosecantProfileProperties] : PeriodicCosecantProfileProperties := by
  intro sm hsm
  have L : TwoLogCosecantProfileProperties := Fact.out
  obtain ⟨C0, hC0⟩ := hsm.deriv_deriv_bddAbove
  refine ⟨2 * max C0 0 + 1, by positivity, fun s hs => ⟨contDiffOn_periodicCosecantProfile hsm L hs, fun P hP => ?_⟩⟩
  have hP0 : 0 < P := by linarith
  exact ⟨fun x => periodicCosecantProfile_neg hsm hP0 x, fun x j => periodicCosecantProfile_add_int_mul hsm hP0 x j,
    fun x hx _ => periodicCosecantProfile_eq_ite_of_abs_lt hsm L (by linarith) hP x hx, fun x h1 h2 => periodicCosecantProfile_eq_of_mem_Icc hsm L (by linarith) hP h1 h2,
    fun x => neg_le_deriv_deriv_periodicCosecantProfile hsm L hs hP hC0 x, fun x h1 h2 => deriv_deriv_periodicCosecantProfile_pos hsm L hs hP x h1 h2⟩

instance instFactPeriodicCosecantProfileProperties [Fact TwoLogCosecantProfileProperties] : Fact PeriodicCosecantProfileProperties := ⟨periodicCosecantProfileProperties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
