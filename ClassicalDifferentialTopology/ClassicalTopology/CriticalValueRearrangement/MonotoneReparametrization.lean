import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped ContDiff Topology
open Set Function Filter MeasureTheory Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

theorem exists_smoothTransition_mul_deriv_lt_one {u v d : ℝ} (hd : 0 ≤ d) (hdv : d < v - u) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ x, x ≤ u → P x = 0) ∧ (∀ x, v ≤ x → P x = 1) ∧
      (∀ x, 0 ≤ deriv P x) ∧ (∀ x, d * deriv P x < 1) := by
  set m : ℝ := (u + v) / 2 with hm
  set rO : ℝ := (v - u) / 2 with hrO
  set rI : ℝ := (v - u + d) / 4 with hrI
  have hrI_pos : 0 < rI := by rw [hrI]; linarith
  have hrIO : rI < rO := by rw [hrI, hrO]; linarith
  let φ : ContDiffBump m := ⟨rI, rO, hrI_pos, hrIO⟩
  set β : ℝ → ℝ := φ.normed volume with hβ
  have hβ_cont : Continuous β := φ.continuous_normed
  have hβ_smooth : ContDiff ℝ ∞ β := φ.contDiff_normed
  have hβ_nonneg : ∀ x, 0 ≤ β x := fun x => φ.nonneg_normed x
  have hβ_le : ∀ x, β x ≤ 1 / (2 * rI) := fun x => by
    have h := φ.normed_le_div_measure_closedBall_rIn volume x
    rwa [Real.volume_real_closedBall hrI_pos.le] at h
  have hβ_supp : support β = Ioo u v := by
    rw [hβ, φ.support_normed_eq, Real.ball_eq_Ioo]
    show Ioo (m - rO) (m + rO) = Ioo u v
    congr 1 <;> simp only [hm, hrO] <;> ring
  have hβ_zero : ∀ x, x ∉ Ioo u v → β x = 0 := fun x hx => by
    rwa [← hβ_supp, notMem_support] at hx
  refine ⟨fun x => ∫ t in u..x, β t, ?_, ?_, ?_, ?_, ?_⟩
  · have hderiv : deriv (fun x => ∫ t in u..x, β t) = β := by
      ext x; exact hβ_cont.deriv_integral β u x
    refine contDiff_infty_iff_deriv.2 ⟨fun x => ?_, by rw [hderiv]; exact hβ_smooth⟩
    exact (hβ_cont.integral_hasStrictDerivAt u x).hasDerivAt.differentiableAt
  · intro x hx
    show ∫ t in u..x, β t = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    refine hβ_zero t fun htuv => ?_
    rw [uIcc_of_ge hx] at ht
    exact absurd (ht.2.trans_lt htuv.1) (lt_irrefl _)
  · intro x hx
    have hsub : support β ⊆ Ioc u x := by
      rw [hβ_supp]; exact fun t ht => ⟨ht.1, ht.2.le.trans hx⟩
    show ∫ t in u..x, β t = 1
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsub, hβ, φ.integral_normed]
  · intro x; rw [hβ_cont.deriv_integral β u x]; exact hβ_nonneg x
  · intro x
    rw [hβ_cont.deriv_integral β u x]
    have h2 : d < 2 * rI := by rw [hrI]; linarith
    calc d * β x ≤ d * (1 / (2 * rI)) := mul_le_mul_of_nonneg_left (hβ_le x) hd
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; exact h2

theorem exists_deriv_pos_eq_id_outside_eq_add_near {L c R a : ℝ} (hLc : L < c) (hcR : c < R) (hLa : L < a) (haR : a < R) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 < deriv G x) ∧
      (∀ x, x ≤ L → G x = x) ∧ (∀ x, R ≤ x → G x = x) ∧
      (∃ η > 0, ∀ x, |x - c| < η → G x = x + (a - c)) := by
  set d₁ : ℝ := max (c - a) 0 with hd₁
  have hd₁_nonneg : 0 ≤ d₁ := le_max_right _ _
  have hd₁_lt : d₁ < c - L := max_lt (by linarith) (by linarith)
  set v₁ : ℝ := L + (c - L + d₁) / 2 with hv₁
  have hv₁c : v₁ < c := by rw [hv₁]; linarith
  obtain ⟨P₁, hP₁, hP₁0, hP₁1, hP₁', hP₁d⟩ :=
    exists_smoothTransition_mul_deriv_lt_one (u := L) (v := v₁) (d := d₁) hd₁_nonneg (by rw [hv₁]; linarith)
  set d₂ : ℝ := max (a - c) 0 with hd₂
  have hd₂_nonneg : 0 ≤ d₂ := le_max_right _ _
  have hd₂_lt : d₂ < R - c := max_lt (by linarith) (by linarith)
  set u₂ : ℝ := R - (R - c + d₂) / 2 with hu₂
  have hcu₂ : c < u₂ := by rw [hu₂]; linarith
  obtain ⟨P₂, hP₂, hP₂0, hP₂1, hP₂', hP₂d⟩ :=
    exists_smoothTransition_mul_deriv_lt_one (u := u₂) (v := R) (d := d₂) hd₂_nonneg (by rw [hu₂]; linarith)
  have hdP₁ : Differentiable ℝ P₁ := hP₁.differentiable (by simp)
  have hdP₂ : Differentiable ℝ P₂ := hP₂.differentiable (by simp)
  refine ⟨fun x => x + (a - c) * (P₁ x - P₂ x), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_id.add (contDiff_const.mul (hP₁.sub hP₂))
  · intro x
    have hG : HasDerivAt (fun x => x + (a - c) * (P₁ x - P₂ x))
        (1 + (a - c) * (deriv P₁ x - deriv P₂ x)) x :=
      (hasDerivAt_id x).add (((hdP₁ x).hasDerivAt.sub (hdP₂ x).hasDerivAt).const_mul (a - c))
    rw [hG.deriv]
    have h₁ : -1 < (a - c) * deriv P₁ x := by
      have : (c - a) * deriv P₁ x ≤ d₁ * deriv P₁ x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hP₁' x)
      linarith [hP₁d x]
    have h₂ : (a - c) * deriv P₂ x < 1 := by
      have : (a - c) * deriv P₂ x ≤ d₂ * deriv P₂ x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hP₂' x)
      linarith [hP₂d x]
    rcases le_total a c with hac | hca
    · have : (a - c) * deriv P₂ x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hP₂' x)
      nlinarith
    · have : 0 ≤ (a - c) * deriv P₁ x := mul_nonneg (by linarith) (hP₁' x)
      nlinarith
  · intro x hx
    simp [hP₁0 x hx, hP₂0 x (by linarith)]
  · intro x hx
    simp [hP₁1 x (by linarith), hP₂1 x hx]
  · refine ⟨min (c - v₁) (u₂ - c), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
    rw [abs_lt] at hx
    have hm₁ := min_le_left (c - v₁) (u₂ - c)
    have hm₂ := min_le_right (c - v₁) (u₂ - c)
    have hx₁ : v₁ ≤ x := by linarith [hx.1]
    have hx₂ : x ≤ u₂ := by linarith [hx.2]
    simp [hP₁1 x hx₁, hP₂0 x hx₂]

theorem strictMono_of_forall_deriv_pos {G : ℝ → ℝ} (hG' : ∀ x, 0 < deriv G x) : StrictMono G :=
  strictMono_of_deriv_pos hG'

section

variable {G : ℝ → ℝ} {L R : ℝ}

theorem apply_le_iff_of_eqOn_Iic (hGL : ∀ x, x ≤ L → G x = x) (hG : StrictMono G) (x : ℝ) : G x ≤ L ↔ x ≤ L := by
  refine ⟨fun h => ?_, fun h => (hGL x h).le.trans h⟩
  by_contra hx
  have := hG (lt_of_not_ge hx)
  rw [hGL L le_rfl] at this
  exact absurd (this.trans_le h) (lt_irrefl _)

theorem le_apply_iff_of_eqOn_Ici (hGR : ∀ x, R ≤ x → G x = x) (hG : StrictMono G) (x : ℝ) : R ≤ G x ↔ R ≤ x := by
  refine ⟨fun h => ?_, fun h => h.trans (hGR x h).ge⟩
  by_contra hx
  have := hG (lt_of_not_ge hx)
  rw [hGR R le_rfl] at this
  exact absurd (h.trans_lt this) (lt_irrefl _)

theorem apply_eq_iff_of_le_of_eqOn_Iic (hGL : ∀ x, x ≤ L → G x = x) (hG : StrictMono G) {y : ℝ} (hy : y ≤ L)
    (x : ℝ) : G x = y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ hGL y hy⟩
  have hx : x ≤ L := (apply_le_iff_of_eqOn_Iic hGL hG x).1 (h.le.trans hy)
  rw [← h, hGL x hx]

theorem apply_eq_iff_of_ge_of_eqOn_Ici (hGR : ∀ x, R ≤ x → G x = x) (hG : StrictMono G) {y : ℝ} (hy : R ≤ y)
    (x : ℝ) : G x = y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ hGR y hy⟩
  have hx : R ≤ x := (le_apply_iff_of_eqOn_Ici hGR hG x).1 (hy.trans h.ge)
  rw [← h, hGR x hx]

theorem apply_mem_Icc_iff_of_eqOn (hGL : ∀ x, x ≤ L → G x = x) (hGR : ∀ x, R ≤ x → G x = x) (hG : StrictMono G)
    {A B : ℝ} (hA : A ≤ L) (hB : R ≤ B) (x : ℝ) : G x ∈ Icc A B ↔ x ∈ Icc A B := by
  by_cases hxL : x ≤ L
  · rw [hGL x hxL]
  by_cases hxR : R ≤ x
  · rw [hGR x hxR]
  rw [not_le] at hxL hxR
  have h1 : L < G x := by rw [← hGL L le_rfl]; exact hG hxL
  have h2 : G x < R := by rw [← hGR R le_rfl]; exact hG hxR
  exact ⟨fun _ => ⟨hA.trans hxL.le, hxR.le.trans hB⟩, fun _ => ⟨hA.trans h1.le, h2.le.trans hB⟩⟩

theorem apply_eq_zero_iff_of_eqOn_Iic (hL : 0 < L) (hGL : ∀ x, x ≤ L → G x = x) (hG : StrictMono G) (x : ℝ) :
    G x = 0 ↔ x = 0 :=
  apply_eq_iff_of_le_of_eqOn_Iic hGL hG hL.le x

theorem apply_eq_one_iff_of_eqOn_Ici (hR : R < 1) (hGR : ∀ x, R ≤ x → G x = x) (hG : StrictMono G) (x : ℝ) :
    G x = 1 ↔ x = 1 :=
  apply_eq_iff_of_ge_of_eqOn_Ici hGR hG hR.le x

theorem apply_mem_unitInterval_of_eqOn (hL : 0 < L) (hR : R < 1) (hGL : ∀ x, x ≤ L → G x = x)
    (hGR : ∀ x, R ≤ x → G x = x) (hG : StrictMono G) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G x ∈ Icc (0 : ℝ) 1 :=
  (apply_mem_Icc_iff_of_eqOn hGL hGR hG hL.le hR.le x).2 hx

end

section

variable {G₀ G₁ : ℝ → ℝ}

theorem contDiff_convexComb (h₀ : ContDiff ℝ ∞ G₀) (h₁ : ContDiff ℝ ∞ G₁) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.2) * G₀ p.1 + p.2 * G₁ p.1 :=
  ((contDiff_const.sub contDiff_snd).mul (h₀.comp contDiff_fst)).add
    (contDiff_snd.mul (h₁.comp contDiff_fst))

@[simp] theorem convexComb_fderiv_apply (x y u v : ℝ) :
    (((1 - y) * deriv G₀ x + y * deriv G₁ x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (G₁ x - G₀ x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) =
      ((1 - y) * deriv G₀ x + y * deriv G₁ x) * u + (G₁ x - G₀ x) * v := by
  simp

theorem hasDerivAt_convexComb_left (h₀ : ContDiff ℝ ∞ G₀) (h₁ : ContDiff ℝ ∞ G₁) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - y) * G₀ x + y * G₁ x)
      ((1 - y) * deriv G₀ x + y * deriv G₁ x) x :=
  ((h₀.differentiable (by simp) x).hasDerivAt.const_mul (1 - y)).add
    ((h₁.differentiable (by simp) x).hasDerivAt.const_mul y)

theorem deriv_convexComb_left (h₀ : ContDiff ℝ ∞ G₀) (h₁ : ContDiff ℝ ∞ G₁) (x y : ℝ) :
    deriv (fun x : ℝ => (1 - y) * G₀ x + y * G₁ x) x = (1 - y) * deriv G₀ x + y * deriv G₁ x :=
  (hasDerivAt_convexComb_left h₀ h₁ x y).deriv

theorem convexComb_pos {s t y : ℝ} (hs : 0 < s) (ht : 0 < t) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < (1 - y) * s + y * t := by
  have h1 : min s t ≤ s := min_le_left _ _
  have h2 : min s t ≤ t := min_le_right _ _
  calc (0 : ℝ) < min s t := lt_min hs ht
    _ = (1 - y) * min s t + y * min s t := by ring
    _ ≤ (1 - y) * s + y * t :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hy.2))
        (mul_le_mul_of_nonneg_left h2 hy.1)

theorem convexComb_deriv_pos (h₀ : ContDiff ℝ ∞ G₀) (h₁ : ContDiff ℝ ∞ G₁)
    (h₀' : ∀ x, 0 < deriv G₀ x) (h₁' : ∀ x, 0 < deriv G₁ x) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x, 0 < deriv (fun x => (1 - y) * G₀ x + y * G₁ x) x := fun x => by
  rw [deriv_convexComb_left h₀ h₁ x y]
  exact convexComb_pos (h₀' x) (h₁' x) hy

theorem convexComb_partial_pos (h₀' : ∀ x, 0 < deriv G₀ x) (h₁' : ∀ x, 0 < deriv G₁ x) (x : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - y) * deriv G₀ x + y * deriv G₁ x :=
  convexComb_pos (h₀' x) (h₁' x) hy

theorem convexComb_eq_self_of_le {L : ℝ} (hG₀ : ∀ x, x ≤ L → G₀ x = x)
    (hG₁ : ∀ x, x ≤ L → G₁ x = x) (y : ℝ) : ∀ x, x ≤ L → (1 - y) * G₀ x + y * G₁ x = x :=
  fun x hx => by rw [hG₀ x hx, hG₁ x hx]; ring

theorem convexComb_eq_self_of_ge {R : ℝ} (hG₀ : ∀ x, R ≤ x → G₀ x = x)
    (hG₁ : ∀ x, R ≤ x → G₁ x = x) (y : ℝ) : ∀ x, R ≤ x → (1 - y) * G₀ x + y * G₁ x = x :=
  fun x hx => by rw [hG₀ x hx, hG₁ x hx]; ring

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
