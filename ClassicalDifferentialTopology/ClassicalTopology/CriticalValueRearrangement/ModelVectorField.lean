import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped ContDiff Topology Interval
open Set Function Filter MeasureTheory Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

structure IsAdmissibleSpeed (ε : ℝ) (w : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  eq_self_of_le : ∀ u, u ≤ 2 * ε → w u = u
  eq_one_sub_of_le : ∀ u, 1 - 2 * ε ≤ u → w u = 1 - u
  pos_of_mem_Icc : ∀ u ∈ Icc (2 * ε) (1 - 2 * ε), 0 < w u

namespace IsAdmissibleSpeed

variable {ε : ℝ} {w w₀ w₁ : ℝ → ℝ}

lemma continuous (hw : IsAdmissibleSpeed ε w) : Continuous w := hw.contDiff.continuous

lemma convex_combination (h₀ : IsAdmissibleSpeed ε w₀) (h₁ : IsAdmissibleSpeed ε w₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleSpeed ε (fun u => (1 - t) * w₀ u + t * w₁ u) where
  contDiff := (contDiff_const.mul h₀.contDiff).add (contDiff_const.mul h₁.contDiff)
  eq_self_of_le u hu := by rw [h₀.eq_self_of_le u hu, h₁.eq_self_of_le u hu]; ring
  eq_one_sub_of_le u hu := by rw [h₀.eq_one_sub_of_le u hu, h₁.eq_one_sub_of_le u hu]; ring
  pos_of_mem_Icc u hu := by
    have hp₀ := h₀.pos_of_mem_Icc u hu
    have hp₁ := h₁.pos_of_mem_Icc u hu
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using hp₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hp₀.le) (mul_pos h hp₁)

end IsAdmissibleSpeed

section

variable {ε : ℝ}

def baseSpeed (ε : ℝ) (u : ℝ) : ℝ :=
  u + Real.smoothTransition ((u - 2 * ε) / (1 - 4 * ε)) * (1 - 2 * u)

lemma contDiff_baseSpeed (ε : ℝ) : ContDiff ℝ ∞ (baseSpeed ε) :=
  contDiff_id.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma baseSpeed_of_le (hε : 4 * ε < 1) {u : ℝ} (hu : u ≤ 2 * ε) : baseSpeed ε u = u := by
  have : (u - 2 * ε) / (1 - 4 * ε) ≤ 0 :=
    div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩)
  simp [baseSpeed, Real.smoothTransition.zero_of_nonpos this]

lemma baseSpeed_of_ge (hε : 4 * ε < 1) {u : ℝ} (hu : 1 - 2 * ε ≤ u) : baseSpeed ε u = 1 - u := by
  have : 1 ≤ (u - 2 * ε) / (1 - 4 * ε) := (one_le_div (by linarith)).2 (by linarith)
  rw [baseSpeed, Real.smoothTransition.one_of_one_le this]; ring

lemma baseSpeed_mem_Icc {u : ℝ} (hu : u ∈ Icc (2 * ε) (1 - 2 * ε)) :
    baseSpeed ε u ∈ Icc (2 * ε) (1 - 2 * ε) := by
  set φ := Real.smoothTransition ((u - 2 * ε) / (1 - 4 * ε)) with hφ
  have h0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have h1 : φ ≤ 1 := Real.smoothTransition.le_one _
  have he : baseSpeed ε u = (1 - φ) * u + φ * (1 - u) := by rw [baseSpeed, ← hφ]; ring
  rw [he]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hu.1), mul_nonneg h0 (sub_nonneg.2 hu.2),
      hu.1, hu.2]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hu.2), mul_nonneg h0 (sub_nonneg.2 hu.1),
      hu.1, hu.2]

lemma isAdmissibleSpeed_baseSpeed (hε : 0 < ε) (hε4 : 4 * ε < 1) : IsAdmissibleSpeed ε (baseSpeed ε) where
  contDiff := contDiff_baseSpeed ε
  eq_self_of_le _ hu := baseSpeed_of_le hε4 hu
  eq_one_sub_of_le _ hu := baseSpeed_of_ge hε4 hu
  pos_of_mem_Icc _ hu := (mul_pos two_pos hε).trans_le (baseSpeed_mem_Icc hu).1

lemma exists_smooth_plateau {a b h : ℝ} (hh : 0 < h) (h2 : 2 * h < b - a) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, θ u ∈ Icc (0 : ℝ) 1) ∧ (∀ u, u ∉ Ioo a b → θ u = 0) ∧
      ∀ u ∈ Icc (a + h) (b - h), θ u = 1 := by
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2 - h, (b - a) / 2, by linarith, by linarith⟩
  have hrO : β.rOut = (b - a) / 2 := rfl
  have hrI : β.rIn = (b - a) / 2 - h := rfl
  refine ⟨β, β.contDiff, fun u => ⟨β.nonneg, β.le_one⟩, fun u hu => β.zero_of_le_dist ?_,
    fun u hu => β.one_of_mem_closedBall ?_⟩
  · rw [Real.dist_eq, hrO]
    rcases le_or_gt u a with h' | h'
    · exact le_abs.2 (Or.inr (by linarith))
    · have : b ≤ u := not_lt.1 fun h'' => hu ⟨h', h''⟩
      exact le_abs.2 (Or.inl (by linarith))
  · rw [mem_closedBall, Real.dist_eq, hrI, abs_le]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

lemma exists_isAdmissibleSpeed_integral_inv_lt (hε : 0 < ε) (hε4 : 4 * ε < 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ w, IsAdmissibleSpeed ε w ∧ ∫ u in (2 * ε)..(1 - 2 * ε), (w u)⁻¹ < τ := by
  set a : ℝ := 2 * ε with ha_def
  set b : ℝ := 1 - 2 * ε with hb_def
  have ha : 0 < a := by positivity
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  set h : ℝ := min ((b - a) / 4) (a * τ / 8) with hh_def
  have hh : 0 < h := lt_min (by linarith) (by positivity)
  have hh₁ : h ≤ (b - a) / 4 := min_le_left _ _
  have hh₂ : h ≤ a * τ / 8 := min_le_right _ _
  set C : ℝ := 2 / τ with hC_def
  have hC : 0 < C := by positivity
  obtain ⟨θ, hθ, hθ01, hθ0, hθ1⟩ := exists_smooth_plateau (a := a) (b := b) hh (by linarith)
  have hg := isAdmissibleSpeed_baseSpeed hε hε4
  set W : ℝ → ℝ := fun u => baseSpeed ε u + C * θ u with hW_def
  have hWa : ∀ u ∈ Icc a b, a ≤ W u := fun u hu => by
    have := (baseSpeed_mem_Icc hu).1
    have := mul_nonneg hC.le (hθ01 u).1
    simp only [hW_def]; linarith
  have hWC : ∀ u ∈ Icc (a + h) (b - h), C ≤ W u := fun u hu => by
    have := (baseSpeed_mem_Icc (ε := ε) (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).1
    simp only [hW_def, hθ1 u hu]; linarith
  have hW : IsAdmissibleSpeed ε W :=
    { contDiff := (contDiff_baseSpeed ε).add (contDiff_const.mul hθ)
      eq_self_of_le := fun u hu => by
        simp only [hW_def, hθ0 u fun h' => (not_lt.2 hu) h'.1, baseSpeed_of_le hε4 hu]; ring
      eq_one_sub_of_le := fun u hu => by
        simp only [hW_def, hθ0 u fun h' => (not_lt.2 hu) h'.2, baseSpeed_of_ge hε4 hu]; ring
      pos_of_mem_Icc := fun u hu => ha.trans_le (hWa u hu) }
  refine ⟨W, hW, ?_⟩
  have hcont : ContinuousOn (fun u => (W u)⁻¹) (Icc a b) :=
    hW.continuous.continuousOn.inv₀ fun u hu => (ha.trans_le (hWa u hu)).ne'
  have hint : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable (fun u => (W u)⁻¹) volume c d :=
    fun c d hc hcd hd => (hcont.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hc hd)).intervalIntegrable
  have h1 : a ≤ a + h := by linarith
  have h2 : a + h ≤ b - h := by linarith
  have h3 : b - h ≤ b := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (a + h) le_rfl h1 (h2.trans h3))
      (hint (a + h) b h1 (h2.trans h3) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (a + h) (b - h) h1 h2 h3)
      (hint (b - h) b (h1.trans h2) h3 le_rfl)]
  have hbd : ∀ c d M, 0 < M → a ≤ c → c ≤ d → d ≤ b → (∀ u ∈ Icc c d, M ≤ W u) →
      ∫ u in c..d, (W u)⁻¹ ≤ M⁻¹ * (d - c) := by
    intro c d M hM hc hcd hd hle
    have key : ∀ u ∈ Ι c d, ‖(W u)⁻¹‖ ≤ M⁻¹ := fun u hu => by
      rw [uIoc_of_le hcd] at hu
      have hMu := hle u (Ioc_subset_Icc_self hu)
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hM.le.trans hMu))]
      exact inv_anti₀ hM hMu
    have := intervalIntegral.norm_integral_le_of_norm_le_const key
    rw [abs_of_nonneg (sub_nonneg.2 hcd), Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have i1 := hbd a (a + h) a ha le_rfl h1 (h2.trans h3) fun u hu => hWa u ⟨hu.1, hu.2.trans (h2.trans h3)⟩
  have i2 := hbd (a + h) (b - h) C hC h1 h2 h3 hWC
  have i3 := hbd (b - h) b a ha (h1.trans h2) h3 le_rfl fun u hu => hWa u ⟨(h1.trans h2).trans hu.1, hu.2⟩
  have e1 : a⁻¹ * (a + h - a) ≤ τ / 8 := by
    rw [add_sub_cancel_left, inv_mul_le_iff₀ ha]; linarith
  have e3 : a⁻¹ * (b - (b - h)) ≤ τ / 8 := by
    rw [sub_sub_cancel, inv_mul_le_iff₀ ha]; linarith
  have e2 : C⁻¹ * (b - h - (a + h)) ≤ τ / 2 := by
    have hC' : C⁻¹ = τ / 2 := by rw [hC_def, inv_div]
    rw [hC']
    have : b - h - (a + h) ≤ 1 := by rw [ha_def, hb_def]; linarith
    nlinarith
  linarith

lemma exists_isAdmissibleSpeed_lt_integral_inv (hε : 0 < ε) (hε4 : 4 * ε < 1) (τ : ℝ) :
    ∃ w, IsAdmissibleSpeed ε w ∧ τ < ∫ u in (2 * ε)..(1 - 2 * ε), (w u)⁻¹ := by
  set a : ℝ := 2 * ε with ha_def
  set b : ℝ := 1 - 2 * ε with hb_def
  have ha : 0 < a := by positivity
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  have hb1 : b ≤ 1 := by rw [hb_def]; linarith
  set h : ℝ := (b - a) / 4 with hh_def
  have hh : 0 < h := by rw [hh_def]; linarith
  obtain ⟨θ, hθ, hθ01, hθ0, hθ1⟩ := exists_smooth_plateau (a := a) (b := b) hh (by linarith)
  set ℓ : ℝ := b - h - (a + h) with hℓ_def
  have hℓ : 0 < ℓ := by simp only [hℓ_def, hh_def]; linarith
  set δ : ℝ := min (1 / 2) (ℓ / (2 * (|τ| + 1))) with hδ_def
  have hτ1 : 0 < |τ| + 1 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδℓ : τ * δ < ℓ := by
    have hδ' : δ ≤ ℓ / (2 * (|τ| + 1)) := min_le_right _ _
    have e1 : τ * δ ≤ |τ| * δ := mul_le_mul_of_nonneg_right (le_abs_self τ) hδ.le
    have e2 : |τ| * δ ≤ |τ| * (ℓ / (2 * (|τ| + 1))) := mul_le_mul_of_nonneg_left hδ' (abs_nonneg τ)
    have e3 : |τ| * (ℓ / (2 * (|τ| + 1))) < ℓ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hℓ hτ1, abs_nonneg τ]
    linarith
  set V : ℝ → ℝ := fun u => baseSpeed ε u * (1 - (1 - δ) * θ u) with hV_def
  have hfac : ∀ u, δ ≤ 1 - (1 - δ) * θ u := fun u => by
    have := mul_le_mul_of_nonneg_left (hθ01 u).2 (sub_nonneg.2 hδ1); linarith
  have hVpos : ∀ u ∈ Icc a b, 0 < V u := fun u hu =>
    mul_pos (ha.trans_le (baseSpeed_mem_Icc hu).1) (hδ.trans_le (hfac u))
  have hV : IsAdmissibleSpeed ε V :=
    { contDiff := (contDiff_baseSpeed ε).mul (contDiff_const.sub (contDiff_const.mul hθ))
      eq_self_of_le := fun u hu => by
        simp only [hV_def, hθ0 u fun h' => (not_lt.2 hu) h'.1, baseSpeed_of_le hε4 hu]; ring
      eq_one_sub_of_le := fun u hu => by
        simp only [hV_def, hθ0 u fun h' => (not_lt.2 hu) h'.2, baseSpeed_of_ge hε4 hu]; ring
      pos_of_mem_Icc := hVpos }
  refine ⟨V, hV, ?_⟩
  have h1 : a ≤ a + h := by linarith
  have h2 : a + h ≤ b - h := by simp only [hh_def]; linarith
  have h3 : b - h ≤ b := by linarith
  have hVle : ∀ u ∈ Icc (a + h) (b - h), V u ≤ δ := fun u hu => by
    have hu' : u ∈ Icc a b := ⟨h1.trans hu.1, hu.2.trans h3⟩
    have hg := baseSpeed_mem_Icc hu'
    simp only [hV_def, hθ1 u hu]
    nlinarith [hg.1, hg.2]
  have hcont : ContinuousOn (fun u => (V u)⁻¹) (Icc a b) :=
    hV.continuous.continuousOn.inv₀ fun u hu => (hVpos u hu).ne'
  have hint : IntervalIntegrable (fun u => (V u)⁻¹) volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hint' : IntervalIntegrable (fun u => (V u)⁻¹) volume (a + h) (b - h) :=
    (hcont.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)).intervalIntegrable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun u => (V u)⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      inv_nonneg.2 (hVpos u (Ioc_subset_Icc_self hu)).le
  calc τ < ℓ * δ⁻¹ := by rw [← div_eq_mul_inv, lt_div_iff₀ hδ]; exact hδℓ
    _ = ∫ _ in (a + h)..(b - h), δ⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ u in (a + h)..(b - h), (V u)⁻¹ :=
        intervalIntegral.integral_mono_on h2 intervalIntegrable_const hint' fun u hu =>
          inv_anti₀ (hVpos u ⟨h1.trans hu.1, hu.2.trans h3⟩) (hVle u hu)
    _ ≤ ∫ u in a..b, (V u)⁻¹ := intervalIntegral.integral_mono_interval h1 h2 h3 hnn hint

lemma continuousOn_integral_inv_convex_combination (hε4 : 4 * ε < 1) {w₀ w₁ : ℝ → ℝ} (h₀ : IsAdmissibleSpeed ε w₀)
    (h₁ : IsAdmissibleSpeed ε w₁) :
    ContinuousOn (fun t : ℝ => ∫ u in (2 * ε)..(1 - 2 * ε), ((1 - t) * w₀ u + t * w₁ u)⁻¹)
      (Icc 0 1) := by
  set a : ℝ := 2 * ε with ha_def
  set b : ℝ := 1 - 2 * ε with hb_def
  have hab : a ≤ b := by rw [ha_def, hb_def]; linarith
  obtain ⟨m, hm, hmle⟩ : ∃ m, 0 < m ∧ ∀ u ∈ Icc a b, m ≤ w₀ u ∧ m ≤ w₁ u := by
    have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab
    obtain ⟨u₀, hu₀, h₀min⟩ := isCompact_Icc.exists_isMinOn hne h₀.continuous.continuousOn
    obtain ⟨u₁, hu₁, h₁min⟩ := isCompact_Icc.exists_isMinOn hne h₁.continuous.continuousOn
    exact ⟨min (w₀ u₀) (w₁ u₁), lt_min (h₀.pos_of_mem_Icc u₀ hu₀) (h₁.pos_of_mem_Icc u₁ hu₁),
      fun u hu => ⟨(min_le_left _ _).trans (h₀min hu), (min_le_right _ _).trans (h₁min hu)⟩⟩
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b, m ≤ (1 - t) * w₀ u + t * w₁ u :=
    fun t ht u hu => by
      obtain ⟨h0, h1⟩ := hmle u hu
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h0), mul_nonneg ht.1 (sub_nonneg.2 h1)]
  rw [continuousOn_iff_continuous_restrict]
  have hmeas : ∀ t : ℝ, Measurable fun u => ((1 - t) * w₀ u + t * w₁ u)⁻¹ := fun t =>
    ((measurable_const.mul h₀.continuous.measurable).add
      (measurable_const.mul h₁.continuous.measurable)).inv
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fun (t : Icc (0 : ℝ) 1) u => ((1 - (t : ℝ)) * w₀ u + t * w₁ u)⁻¹) (bound := fun _ => m⁻¹)
    (fun t => (hmeas t).aestronglyMeasurable) (fun t => ?_) intervalIntegrable_const ?_
  · filter_upwards with u hu
    rw [uIoc_of_le hab] at hu
    have hc := hlow t t.2 u (Ioc_subset_Icc_self hu)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hm.le.trans hc))]
    exact inv_anti₀ hm hc
  · filter_upwards with u hu
    rw [uIoc_of_le hab] at hu
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
      (continuous_subtype_val.mul continuous_const)).inv₀ fun t =>
        (hm.trans_le (hlow t t.2 u (Ioc_subset_Icc_self hu))).ne'

theorem exists_isAdmissibleSpeed_integral_inv_eq (hε : 0 < ε) (hε4 : 4 * ε < 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ w, IsAdmissibleSpeed ε w ∧ ∫ u in (2 * ε)..(1 - 2 * ε), (w u)⁻¹ = τ := by
  obtain ⟨w₀, hw₀, h0⟩ := exists_isAdmissibleSpeed_lt_integral_inv hε hε4 τ
  obtain ⟨w₁, hw₁, h1⟩ := exists_isAdmissibleSpeed_integral_inv_lt hε hε4 hτ
  let I : ℝ → ℝ := fun t => ∫ u in (2 * ε)..(1 - 2 * ε), ((1 - t) * w₀ u + t * w₁ u)⁻¹
  have hmem : τ ∈ Icc (I 1) (I 0) := by
    constructor
    · simpa [I] using h1.le
    · simpa [I] using h0.le
  obtain ⟨t, ht, htI⟩ := intermediate_value_Icc' zero_le_one
    (continuousOn_integral_inv_convex_combination hε4 hw₀ hw₁) hmem
  exact ⟨_, hw₀.convex_combination hw₁ ht, htI⟩

end

section

variable {ε : ℝ} {w : ℝ → ℝ}

def lowerModelTime (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (2 * ε)..u, (w v)⁻¹

def upperModelTime (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in u..(1 - 2 * ε), (w v)⁻¹

@[simp] lemma lowerModelTime_two_mul : lowerModelTime ε w (2 * ε) = 0 := intervalIntegral.integral_same

@[simp] lemma upperModelTime_one_sub_two_mul : upperModelTime ε w (1 - 2 * ε) = 0 := intervalIntegral.integral_same

lemma lowerModelTime_one_sub_two_mul : lowerModelTime ε w (1 - 2 * ε) = ∫ v in (2 * ε)..(1 - 2 * ε), (w v)⁻¹ := rfl

def lowerExpFactor (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ := Real.exp (lowerModelTime ε w u)

@[simp] lemma lowerExpFactor_two_mul : lowerExpFactor ε w (2 * ε) = 1 := by simp [lowerExpFactor]

def upperExpFactor (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ := Real.exp (upperModelTime ε w u)

@[simp] lemma upperExpFactor_one_sub_two_mul : upperExpFactor ε w (1 - 2 * ε) = 1 := by simp [upperExpFactor]

def lowerGrowthFactor (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 2 * ε then (u / (2 * ε)) ^ 2 else Real.exp (2 * lowerModelTime ε w u)

lemma lowerGrowthFactor_of_le {u : ℝ} (hu : u ≤ 2 * ε) : lowerGrowthFactor ε w u = (u / (2 * ε)) ^ 2 := if_pos hu

@[simp] lemma lowerGrowthFactor_zero (hε : 0 ≤ ε) : lowerGrowthFactor ε w 0 = 0 := by
  rw [lowerGrowthFactor_of_le (by linarith)]; simp

@[simp] lemma lowerGrowthFactor_two_mul (hε : 0 < ε) : lowerGrowthFactor ε w (2 * ε) = 1 := by
  rw [lowerGrowthFactor_of_le le_rfl, div_self (by positivity), one_pow]

def upperGrowthFactor (ε : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ := lowerGrowthFactor ε (fun v => w (1 - v)) (1 - u)

lemma upperGrowthFactor_of_ge {u : ℝ} (hu : 1 - 2 * ε ≤ u) : upperGrowthFactor ε w u = ((1 - u) / (2 * ε)) ^ 2 :=
  lowerGrowthFactor_of_le (by linarith)

@[simp] lemma upperGrowthFactor_one (hε : 0 ≤ ε) : upperGrowthFactor ε w 1 = 0 := by
  rw [upperGrowthFactor_of_ge (by linarith)]; simp

@[simp] lemma upperGrowthFactor_one_sub_two_mul (hε : 0 < ε) : upperGrowthFactor ε w (1 - 2 * ε) = 1 := by
  rw [upperGrowthFactor, sub_sub_cancel, lowerGrowthFactor_two_mul hε]

end

section

variable {Y Z : Type*} {ε : ℝ} {w : ℝ → ℝ}

section

variable [NormedAddCommGroup Y]

def modelField (w : ℝ → ℝ) (x : Y × ℝ × Z) : Y × ℝ × Z := (-x.1, w x.2.1, x.2.2)

@[simp] lemma modelField_apply (w : ℝ → ℝ) (y : Y) (u : ℝ) (z : Z) :
    modelField w (y, u, z) = (-y, w u, z) := rfl

end

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def lowerShear (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (x : Y × ℝ × Z) : Y × ℝ × Z :=
  (x.1, x.2.1, x.2.2 - e x.2.1 • K x.1)

@[simp] lemma lowerShear_apply (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (y : Y) (u : ℝ) (z : Z) :
    lowerShear e K (y, u, z) = (y, u, z - e u • K y) := rfl

@[simp] lemma lowerShear_fst (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (x : Y × ℝ × Z) : (lowerShear e K x).1 = x.1 := rfl

@[simp] lemma lowerShear_snd_fst (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (x : Y × ℝ × Z) :
    (lowerShear e K x).2.1 = x.2.1 := rfl

@[simp] lemma lowerShear_neg_lowerShear (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (x : Y × ℝ × Z) :
    lowerShear e (-K) (lowerShear e K x) = x := by
  obtain ⟨y, u, z⟩ := x
  simp [lowerShear]

@[simps]
def lowerShearEquiv (e : ℝ → ℝ) (K : Y →L[ℝ] Z) : Y × ℝ × Z ≃ Y × ℝ × Z where
  toFun := lowerShear e K
  invFun := lowerShear e (-K)
  left_inv x := lowerShear_neg_lowerShear e K x
  right_inv x := by simpa using lowerShear_neg_lowerShear e (-K) x

@[simp] lemma lowerShear_axis (e : ℝ → ℝ) (K : Y →L[ℝ] Z) (u : ℝ) :
    lowerShear e K ((0 : Y), u, (0 : Z)) = (0, u, 0) := by simp

def lowerShearDeriv (c d : ℝ) (K : Y →L[ℝ] Z) (y : Y) : (Y × ℝ × Z) →L[ℝ] (Y × ℝ × Z) :=
  (ContinuousLinearMap.fst ℝ Y (ℝ × Z)).prod
    (((ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ Y (ℝ × Z))).prod
      ((ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ Y (ℝ × Z)) -
        (c • K.comp (ContinuousLinearMap.fst ℝ Y (ℝ × Z)) +
          (d • (ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ Y (ℝ × Z))).smulRight
            (K y))))

@[simp] lemma lowerShearDeriv_apply (c d : ℝ) (K : Y →L[ℝ] Z) (y δy : Y) (δu : ℝ) (δz : Z) :
    lowerShearDeriv c d K y (δy, δu, δz) = (δy, δu, δz - (c • K δy + (d * δu) • K y)) := by
  simp [lowerShearDeriv]

def upperShear (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) (x : Y × ℝ × Z) : Y × ℝ × Z :=
  (x.1 - e x.2.1 • K' x.2.2, x.2.1, x.2.2)

@[simp] lemma upperShear_apply (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) (y : Y) (u : ℝ) (z : Z) :
    upperShear e K' (y, u, z) = (y - e u • K' z, u, z) := rfl

@[simp] lemma upperShear_snd (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) (x : Y × ℝ × Z) : (upperShear e K' x).2 = x.2 := rfl

@[simp] lemma upperShear_neg_upperShear (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) (x : Y × ℝ × Z) :
    upperShear e (-K') (upperShear e K' x) = x := by
  obtain ⟨y, u, z⟩ := x
  simp [upperShear]

@[simps]
def upperShearEquiv (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) : Y × ℝ × Z ≃ Y × ℝ × Z where
  toFun := upperShear e K'
  invFun := upperShear e (-K')
  left_inv x := upperShear_neg_upperShear e K' x
  right_inv x := by simpa using upperShear_neg_upperShear e (-K') x

@[simp] lemma upperShear_axis (e : ℝ → ℝ) (K' : Z →L[ℝ] Y) (u : ℝ) :
    upperShear e K' ((0 : Y), u, (0 : Z)) = (0, u, 0) := by simp

def upperShearDeriv (c d : ℝ) (K' : Z →L[ℝ] Y) (z : Z) : (Y × ℝ × Z) →L[ℝ] (Y × ℝ × Z) :=
  (ContinuousLinearMap.fst ℝ Y (ℝ × Z) -
      (c • K'.comp ((ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ Y (ℝ × Z))) +
        (d • (ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ Y (ℝ × Z))).smulRight
          (K' z))).prod
    (ContinuousLinearMap.snd ℝ Y (ℝ × Z))

@[simp] lemma upperShearDeriv_apply (c d : ℝ) (K' : Z →L[ℝ] Y) (z : Z) (δy : Y) (δu : ℝ) (δz : Z) :
    upperShearDeriv c d K' z (δy, δu, δz) = (δy - (c • K' δz + (d * δu) • K' z), δu, δz) := by
  simp [upperShearDeriv]

variable {Y' Z' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z']

def blockRescale (L : Y ≃L[ℝ] Y') (M : Z ≃L[ℝ] Z') : (Y × ℝ × Z) ≃L[ℝ] (Y' × ℝ × Z') :=
  L.prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr M)

@[simp] lemma blockRescale_apply (L : Y ≃L[ℝ] Y') (M : Z ≃L[ℝ] Z') (y : Y) (u : ℝ) (z : Z) :
    blockRescale L M (y, u, z) = (L y, u, M z) := rfl

@[simp] lemma blockRescale_symm (L : Y ≃L[ℝ] Y') (M : Z ≃L[ℝ] Z') :
    (blockRescale L M).symm = blockRescale L.symm M.symm := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
