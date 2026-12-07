import MonopoleEquations.QuotientGluingModel.HorizontalNegPhaseComparison
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.HorizontalNegFoldConnectivity
open MonopoleEquations.BubbleGluing

def movedPointParams (g : GluingData) : Set (Circle × ℂ) := {z | 1 < ‖z.2‖ ∧ ∀ j, cutLevel .horizontalNeg j ≤ g.neighborOffset .horizontalNeg j z.2}

variable {g : GluingData}

lemma scaledLogNorm_mono (hr : 0 < g.heightUnit) {a b : ℂ} (h : logNorm a ≤ logNorm b) : g.scaledLogNorm a ≤ g.scaledLogNorm b := by
  unfold GluingData.scaledLogNorm; exact div_le_div_of_nonneg_right h hr.le

lemma scaledLogNorm_le_of_logNorm_le_one (hr : 100 ≤ g.heightUnit) {a : ℂ} (h : logNorm a ≤ 1) : g.scaledLogNorm a ≤ 1 / 100 := by
  unfold GluingData.scaledLogNorm; rw [div_le_iff₀ (by linarith)]; linarith

lemma neg_le_scaledLogNorm_of_neg_one_le_logNorm (hr : 100 ≤ g.heightUnit) {a : ℂ} (h : -1 ≤ logNorm a) : -1 / 100 ≤ g.scaledLogNorm a := by
  unfold GluingData.scaledLogNorm; rw [le_div_iff₀ (by linarith)]; linarith

lemma mem_movedPointParams (hr : 100 ≤ g.heightUnit) (N : Circle) (w : ℂ) (h1 : 1 < ‖w‖) (hC1 : g.scaledLogNorm w ≤ 1000 / 3 - 35)
    (hC2 : -1000 ≤ g.scaledLogNorm (localCoordAtOne w)) : (N, w) ∈ movedPointParams g := by
  have h0 : 0 ≤ g.scaledLogNorm w := by
    unfold GluingData.scaledLogNorm logNorm
    exact div_nonneg (Real.log_nonneg h1.le) (by linarith)
  refine ⟨h1, fun j => ?_⟩
  fin_cases j
  · show (35 : ℝ) ≤ g.scaledLogNorm w + 1000 / 3; linarith
  · show (35 : ℝ) ≤ 1000 / 3 - g.scaledLogNorm w; linarith
  · show (0 : ℝ) ≤ g.scaledLogNorm (localCoordAtOne w) + 1000; linarith

lemma scaledLogNorm_bounds_of_mem_movedPointParams {z : Circle × ℂ} (hz : z ∈ movedPointParams g) :
    g.scaledLogNorm z.2 ≤ 1000 / 3 - 35 ∧ -1000 ≤ g.scaledLogNorm (localCoordAtOne z.2) := by
  have h1 : (35 : ℝ) ≤ 1000 / 3 - g.scaledLogNorm z.2 := hz.2 1
  have h2 : (0 : ℝ) ≤ g.scaledLogNorm (localCoordAtOne z.2) + 1000 := hz.2 2
  constructor <;> linarith

lemma norm_localCoordAtOne (u : ℂ) : ‖localCoordAtOne u‖ = 2 * ‖u - 1‖ / ‖u + 1‖ := by
  unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num

lemma two_thirds_le_norm_localCoordAtOne (u : ℂ) (hu : 2 ≤ ‖u‖) : 2 / 3 ≤ ‖localCoordAtOne u‖ := by
  rw [norm_localCoordAtOne]
  have h1 : ‖u‖ - 1 ≤ ‖u - 1‖ := by
    have := norm_sub_norm_le u 1; rw [norm_one] at this; exact this
  have h2 : ‖u + 1‖ ≤ ‖u‖ + 1 := by
    have := norm_add_le u 1; rw [norm_one] at this; exact this
  have h3 : 0 < ‖u + 1‖ := by
    have := norm_sub_norm_le u (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
  rw [le_div_iff₀ h3]; nlinarith

lemma norm_localCoordAtOne_pos (u : ℂ) (hu : 1 < ‖u‖) : 0 < ‖localCoordAtOne u‖ := by
  rw [norm_localCoordAtOne]
  have h1 : u - 1 ≠ 0 := by
    intro h; have : u = 1 := by linear_combination h
    rw [this, norm_one] at hu; linarith
  have h2 : u + 1 ≠ 0 := by
    intro h; have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu; linarith
  have := norm_pos_iff.2 h1
  have := norm_pos_iff.2 h2
  positivity

lemma norm_localCoordAtOne_le_smul_or_two_le (w : ℂ) (hw : 1 < ‖w‖) (l : ℝ) (hl : 1 ≤ l) :
    ‖localCoordAtOne w‖ ≤ ‖localCoordAtOne ((l : ℂ) * w)‖ ∨ 2 ≤ ‖localCoordAtOne ((l : ℂ) * w)‖ := by
  have hlw : 1 < ‖(l : ℂ) * w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg w]
  rw [norm_localCoordAtOne, norm_localCoordAtOne]
  set a := w.re
  set b := w.im
  have hr : 1 < a ^ 2 + b ^ 2 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have eA : ‖(l : ℂ) * w + 1‖ ^ 2 = (1 + l * a) ^ 2 + (l * b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have eB : ‖(l : ℂ) * w - 1‖ ^ 2 = (l * a - 1) ^ 2 + (l * b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have eC : ‖w + 1‖ ^ 2 = (1 + a) ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have eD : ‖w - 1‖ ^ 2 = (a - 1) ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hB : 0 < ‖(l : ℂ) * w + 1‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have : (l : ℂ) * w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hlw; linarith
  have hD : 0 < ‖w + 1‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw; linarith
  by_cases ha : 0 ≤ a
  · left
    rw [div_le_div_iff₀ hD hB]
    have key : (2 * ‖w - 1‖ * ‖(l : ℂ) * w + 1‖) ^ 2 ≤ (2 * ‖(l : ℂ) * w - 1‖ * ‖w + 1‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, eA, eB, eC, eD]
      have : 0 ≤ 4 * a * (l - 1) * (l * (a ^ 2 + b ^ 2) - 1) := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
        nlinarith
      nlinarith
    by_contra hc
    rw [not_le] at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  · right
    rw [le_div_iff₀ hB]
    have : ‖(l : ℂ) * w + 1‖ ^ 2 ≤ ‖(l : ℂ) * w - 1‖ ^ 2 := by
      rw [eA, eB]; nlinarith
    have h' : ‖(l : ℂ) * w + 1‖ ≤ ‖(l : ℂ) * w - 1‖ := by
      by_contra hc
      rw [not_le] at hc
      have := mul_self_lt_mul_self (norm_nonneg _) hc
      nlinarith
    linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith

lemma smul_mem_movedPointParams (hr : 100 ≤ g.heightUnit) (N N' : Circle) (w : ℂ) (hz : (N, w) ∈ movedPointParams g) (l : ℝ) (hl : 0 < l)
    (hup : l * ‖w‖ ≤ ‖w‖ ∨ l * ‖w‖ ≤ 2) (h1 : 1 < l * ‖w‖) (hX : 2 ≤ l * ‖w‖ ∨ 1 ≤ l) :
    (N', (l : ℂ) * w) ∈ movedPointParams g := by
  obtain ⟨hC1, hC2⟩ := scaledLogNorm_bounds_of_mem_movedPointParams hz
  have hw1 : 1 < ‖w‖ := hz.1
  have hn : ‖(l : ℂ) * w‖ = l * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hr0 : 0 < g.heightUnit := by linarith
  refine mem_movedPointParams hr N' _ (by rw [hn]; exact h1) ?_ ?_
  · rcases hup with h | h
    · have : logNorm ((l : ℂ) * w) ≤ logNorm w := by
        unfold logNorm; rw [hn]; exact Real.log_le_log (by linarith) h
      linarith [scaledLogNorm_mono hr0 this]
    · have : logNorm ((l : ℂ) * w) ≤ 1 := by
        unfold logNorm; rw [hn]
        have := Real.log_le_log (by linarith) h
        linarith [log_two_le_one]
      linarith [scaledLogNorm_le_of_logNorm_le_one hr this]
  · rcases hX with h | h
    · have hb := two_thirds_le_norm_localCoordAtOne ((l : ℂ) * w) (by rw [hn]; exact h)
      have : -1 ≤ logNorm (localCoordAtOne ((l : ℂ) * w)) := by
        unfold logNorm
        have := Real.one_sub_inv_le_log_of_pos (show 0 < ‖localCoordAtOne ((l : ℂ) * w)‖ by linarith)
        have : ‖localCoordAtOne ((l : ℂ) * w)‖⁻¹ ≤ 3 / 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
      linarith [neg_le_scaledLogNorm_of_neg_one_le_logNorm hr this]
    · rcases norm_localCoordAtOne_le_smul_or_two_le w hw1 l h with h' | h'
      · have : logNorm (localCoordAtOne w) ≤ logNorm (localCoordAtOne ((l : ℂ) * w)) := by
          unfold logNorm; exact Real.log_le_log (norm_localCoordAtOne_pos w hw1) h'
        linarith [scaledLogNorm_mono hr0 this]
      · have : -1 ≤ logNorm (localCoordAtOne ((l : ℂ) * w)) := by
          unfold logNorm
          have := Real.log_nonneg (show (1 : ℝ) ≤ ‖localCoordAtOne ((l : ℂ) * w)‖ by linarith)
          linarith
        linarith [neg_le_scaledLogNorm_of_neg_one_le_logNorm hr this]

lemma joinedIn_radial_rescale (hr : 100 ≤ g.heightUnit) (N : Circle) (w : ℂ) (hz : (N, w) ∈ movedPointParams g) :
    JoinedIn (movedPointParams g) (N, w) (N, ((2 / ‖w‖ : ℝ) : ℂ) * w) := by
  have hw1 : 1 < ‖w‖ := hz.1
  have hwp : 0 < ‖w‖ := by linarith
  refine ⟨{ toFun := fun t => (N, (((1 - (t : ℝ)) + (t : ℝ) * (2 / ‖w‖) : ℝ) : ℂ) * w),
             continuous_toFun := by fun_prop,
             source' := by simp,
             target' := by simp }, fun t => ?_⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  set l := (1 - (t : ℝ)) + (t : ℝ) * (2 / ‖w‖)
  have hlr : l * ‖w‖ = (1 - (t : ℝ)) * ‖w‖ + 2 * (t : ℝ) := by
    simp only [l]; field_simp
  show (N, (l : ℂ) * w) ∈ movedPointParams g
  have h1 : 1 < l * ‖w‖ := by
    rw [hlr]
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hw1.le)]
  have hl : 0 < l := by
    by_contra h; rw [not_lt] at h; nlinarith
  by_cases h2 : ‖w‖ ≤ 2
  · refine smul_mem_movedPointParams hr N N w hz l hl (Or.inr (by rw [hlr]; nlinarith)) h1 (Or.inr ?_)
    by_contra h; rw [not_le] at h
    have : l * ‖w‖ < ‖w‖ := by nlinarith
    rw [hlr] at this; nlinarith
  · rw [not_le] at h2
    exact smul_mem_movedPointParams hr N N w hz l hl (Or.inl (by rw [hlr]; nlinarith)) h1
      (Or.inl (by rw [hlr]; nlinarith))

lemma mem_movedPointParams_of_norm_eq_two (hr : 100 ≤ g.heightUnit) (N : Circle) (w : ℂ) (hw : ‖w‖ = 2) : (N, w) ∈ movedPointParams g := by
  refine mem_movedPointParams hr N w (by rw [hw]; norm_num) ?_ ?_
  · have : logNorm w ≤ 1 := by unfold logNorm; rw [hw]; exact log_two_le_one
    linarith [scaledLogNorm_le_of_logNorm_le_one hr this]
  · have hb := two_thirds_le_norm_localCoordAtOne w (by rw [hw])
    have : -1 ≤ logNorm (localCoordAtOne w) := by
      unfold logNorm
      have := Real.one_sub_inv_le_log_of_pos (show 0 < ‖localCoordAtOne w‖ by linarith)
      have : ‖localCoordAtOne w‖⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    linarith [neg_le_scaledLogNorm_of_neg_one_le_logNorm hr this]

lemma joinedIn_of_norm_eq_two (hr : 100 ≤ g.heightUnit) (N : Circle) (w : ℂ) (hw : ‖w‖ = 2) :
    JoinedIn (movedPointParams g) (N, w) (1, (2 : ℂ)) := by
  let f : ℝ × ℝ → Circle × ℂ := fun p => (Circle.exp p.1, (2 : ℂ) * Complex.exp (p.2 * Complex.I))
  have hf : Continuous f := by fun_prop
  have hn : ∀ p : ℝ × ℝ, ‖(f p).2‖ = 2 := by
    intro p; simp only [f]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hsub : range f ⊆ movedPointParams g := by
    rintro _ ⟨p, rfl⟩
    exact mem_movedPointParams_of_norm_eq_two hr _ _ (hn p)
  have hx : (N, w) ∈ range f := by
    refine ⟨(arg N, arg w), Prod.ext (Circle.exp_arg N) ?_⟩
    have := norm_mul_exp_arg_mul_I w
    rw [hw] at this
    simp only [f]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by push_cast; ring] at this
    exact this
  have hy : ((1 : Circle), (2 : ℂ)) ∈ range f := ⟨(0, 0), by simp [f]⟩
  exact ((isPathConnected_range hf).joinedIn _ hx _ hy).mono hsub

theorem isPathConnected_movedPointParams (hr : 100 ≤ g.heightUnit) : IsPathConnected (movedPointParams g) := by
  have hmem : ((1 : Circle), (2 : ℂ)) ∈ movedPointParams g := mem_movedPointParams_of_norm_eq_two hr _ _ (by norm_num)
  refine ⟨_, hmem, fun {z} hz => ?_⟩
  obtain ⟨N, w⟩ := z
  have hwp : 0 < ‖w‖ := by linarith [hz.1]
  have hn : ‖((2 / ‖w‖ : ℝ) : ℂ) * w‖ = 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  exact ((joinedIn_radial_rescale hr N w hz).trans (joinedIn_of_norm_eq_two hr N _ hn)).symm

end MonopoleEquations.HorizontalNegFoldConnectivity
