import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Complex Topology Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace LogEndCharts

structure LogEndChart (U : Set ℂ) (e : ℂ → ℝ) where
  coord : ℂ → ℂ
  inv : ℂ → ℂ
  slope : ℝ
  offset : ℝ
  slope_pos : 0 < slope
  one_le_clampRadius : 1 ≤ Real.exp ((offset - 90) / slope)
  eq_offset_sub_mul_logNorm : ∀ w ∈ U, e w = offset - slope * logNorm (coord w)
  continuousOn_coord : ContinuousOn coord U
  continuousOn_inv : ContinuousOn inv {z | Real.exp ((offset - 90) / slope) ≤ ‖z‖}
  inv_mem : ∀ z, Real.exp ((offset - 90) / slope) ≤ ‖z‖ → inv z ∈ U
  coord_inv : ∀ z, Real.exp ((offset - 90) / slope) ≤ ‖z‖ → coord (inv z) = z
  inv_coord : ∀ w ∈ U, inv (coord w) = w

variable {U : Set ℂ} {e : ℂ → ℝ}

namespace LogEndChart
variable (E : LogEndChart U e)

def clampRadius : ℝ := Real.exp ((E.offset - 90) / E.slope)

lemma clampRadius_pos : 0 < E.clampRadius := Real.exp_pos _

lemma lt_ninety_iff_clampRadius_lt_norm_coord (w : ℂ) (hw : w ∈ U) : e w < 90 ↔ E.clampRadius < ‖E.coord w‖ := by
  rw [E.eq_offset_sub_mul_logNorm w hw]
  have ha := E.slope_pos
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hl : logNorm (E.coord w) ≤ (E.offset - 90) / E.slope := by
      rcases eq_or_ne (E.coord w) 0 with h0 | h0
      · have := Real.one_le_exp_iff.1 E.one_le_clampRadius
        simpa [logNorm, h0] using this
      · unfold logNorm
        rw [← Real.log_exp ((E.offset - 90) / E.slope)]
        exact Real.log_le_log (norm_pos_iff.2 h0) h'
    have := (le_div_iff₀ ha).1 hl
    nlinarith
  · intro h
    have hpos : 0 < ‖E.coord w‖ := E.clampRadius_pos.trans h
    have hl : (E.offset - 90) / E.slope < logNorm (E.coord w) := by
      unfold logNorm
      rw [← Real.log_exp ((E.offset - 90) / E.slope)]
      exact Real.log_lt_log (Real.exp_pos _) h
    have := (div_lt_iff₀ ha).1 hl
    linarith

lemma apply_inv_eq_offset_sub_slope_mul_log (z : ℂ) (hz : E.clampRadius ≤ ‖z‖) : e (E.inv z) = E.offset - E.slope * Real.log ‖z‖ := by
  rw [E.eq_offset_sub_mul_logNorm _ (E.inv_mem z hz), E.coord_inv z hz]
  rfl

lemma apply_inv_of_norm_eq_clampRadius (z : ℂ) (hz : ‖z‖ = E.clampRadius) : e (E.inv z) = 90 := by
  rw [E.apply_inv_eq_offset_sub_slope_mul_log z hz.ge, hz, clampRadius, Real.log_exp]
  have := E.slope_pos.ne'
  field_simp
  ring

def clamp (w : ℂ) : ℂ := if ‖E.coord w‖ ≤ E.clampRadius then w else E.inv (((E.clampRadius / ‖E.coord w‖ : ℝ) : ℂ) * E.coord w)

lemma norm_ofReal_mul_coord (w : ℂ) {s : ℝ} (hs : 0 ≤ s) : ‖((s : ℝ) : ℂ) * E.coord w‖ = s * ‖E.coord w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]

lemma norm_clampRadius_div_mul_coord (w : ℂ) (h : E.clampRadius < ‖E.coord w‖) :
    ‖((E.clampRadius / ‖E.coord w‖ : ℝ) : ℂ) * E.coord w‖ = E.clampRadius := by
  have hp : 0 < ‖E.coord w‖ := E.clampRadius_pos.trans h
  rw [E.norm_ofReal_mul_coord w (div_nonneg E.clampRadius_pos.le hp.le)]
  field_simp

lemma clamp_mem (w : ℂ) (hw : w ∈ U) : E.clamp w ∈ U := by
  unfold clamp
  split_ifs with h
  · exact hw
  · exact E.inv_mem _ (E.norm_clampRadius_div_mul_coord w (not_le.1 h)).ge

lemma clamp_eq_or_apply_clamp_eq_ninety (w : ℂ) : E.clamp w = w ∨ e (E.clamp w) = 90 := by
  unfold clamp
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (E.apply_inv_of_norm_eq_clampRadius _ (E.norm_clampRadius_div_mul_coord w (not_le.1 h)))

lemma ninety_le_apply_clamp (w : ℂ) (hw : w ∈ U) : 90 ≤ e (E.clamp w) := by
  unfold clamp
  split_ifs with h
  · exact not_lt.1 fun h' => (not_lt.2 h) ((E.lt_ninety_iff_clampRadius_lt_norm_coord w hw).1 h')
  · exact (E.apply_inv_of_norm_eq_clampRadius _ (E.norm_clampRadius_div_mul_coord w (not_le.1 h))).ge

lemma clamp_eq_self (w : ℂ) (hw : w ∈ U) (h : 90 ≤ e w) : E.clamp w = w := by
  unfold clamp
  rw [if_pos (not_lt.1 fun h' => (not_lt.2 h) ((E.lt_ninety_iff_clampRadius_lt_norm_coord w hw).2 h'))]

lemma le_of_mem_closure_setOf_le {f : ℂ → ℝ} {w : ℂ} {c : ℝ} (hf : ContinuousAt f w)
    (h : w ∈ closure {x | f x ≤ c}) : f w ≤ c := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ x in 𝓝 w, c < f x := hf.eventually (lt_mem_nhds hlt)
  obtain ⟨x, hx1, hx2⟩ := ((mem_closure_iff_frequently.1 h).and_eventually hev).exists
  exact absurd hx1 (not_le.2 hx2)

lemma le_of_mem_closure_setOf_not_le {f : ℂ → ℝ} {w : ℂ} {c : ℝ} (hf : ContinuousAt f w)
    (h : w ∈ closure {x | ¬ f x ≤ c}) : c ≤ f w := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ x in 𝓝 w, f x < c := hf.eventually (gt_mem_nhds hlt)
  obtain ⟨x, hx1, hx2⟩ := ((mem_closure_iff_frequently.1 h).and_eventually hev).exists
  exact hx1 hx2.le

lemma continuousOn_clamp (hU : IsOpen U) : ContinuousOn E.clamp U := by
  have hca : ∀ w ∈ U, ContinuousAt (fun x => ‖E.coord x‖) w := fun w hw =>
    ((E.continuousOn_coord.continuousAt (hU.mem_nhds hw))).norm
  show ContinuousOn (fun w => if ‖E.coord w‖ ≤ E.clampRadius then w else
    E.inv (((E.clampRadius / ‖E.coord w‖ : ℝ) : ℂ) * E.coord w)) U
  refine ContinuousOn.if ?_ continuousOn_id ?_
  · rintro w ⟨hw, hfr⟩
    rw [frontier_eq_closure_inter_closure] at hfr
    have h1 := le_of_mem_closure_setOf_le (f := fun x => ‖E.coord x‖) (hca w hw) hfr.1
    have h2 := le_of_mem_closure_setOf_not_le (f := fun x => ‖E.coord x‖) (hca w hw) hfr.2
    have heq : ‖E.coord w‖ = E.clampRadius := le_antisymm h1 h2
    show w = E.inv (((E.clampRadius / ‖E.coord w‖ : ℝ) : ℂ) * E.coord w)
    rw [heq, div_self E.clampRadius_pos.ne', Complex.ofReal_one, one_mul, E.inv_coord w hw]
  · have hS : ∀ w ∈ U ∩ closure {x | ¬ ‖E.coord x‖ ≤ E.clampRadius}, E.clampRadius ≤ ‖E.coord w‖ := fun w hw =>
      le_of_mem_closure_setOf_not_le (f := fun x => ‖E.coord x‖) (hca w hw.1) hw.2
    refine E.continuousOn_inv.comp ?_ ?_
    · refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (E.continuousOn_coord.mono inter_subset_left)
      refine continuousOn_const.div ((E.continuousOn_coord.mono inter_subset_left).norm) ?_
      intro w hw
      exact (E.clampRadius_pos.trans_le (hS w hw)).ne'
    · intro w hw
      show E.clampRadius ≤ _
      rcases (hS w hw).lt_or_eq with h | h
      · exact (E.norm_clampRadius_div_mul_coord w h).ge
      · show E.clampRadius ≤ ‖((E.clampRadius / ‖E.coord w‖ : ℝ) : ℂ) * E.coord w‖
        rw [← h, div_self E.clampRadius_pos.ne', Complex.ofReal_one, one_mul]
        exact h.le

lemma exists_radialPath_to_clamp (w : ℂ) (hw : w ∈ U) (h90 : e w < 90) : ∃ γ : Path w (E.clamp w), ∀ t : unitInterval,
    0 < (t : ℝ) → γ t ∈ U ∧ e w < e (γ t) ∧ e (γ t) ≤ 90 := by
  have hK := (E.lt_ninety_iff_clampRadius_lt_norm_coord w hw).1 h90
  have hp : 0 < ‖E.coord w‖ := E.clampRadius_pos.trans hK
  set r : ℝ := E.clampRadius / ‖E.coord w‖ with hr
  have hr0 : 0 < r := div_pos E.clampRadius_pos hp
  have hr1 : r < 1 := (div_lt_one hp).2 hK
  let s : ℝ → ℝ := fun t => 1 + t * (r - 1)
  have hs : ∀ t : unitInterval, r ≤ s t ∧ s t ≤ 1 := by
    intro t
    have := t.2.1; have := t.2.2
    constructor <;> nlinarith
  have hns : ∀ t : unitInterval, E.clampRadius ≤ ‖((s t : ℝ) : ℂ) * E.coord w‖ := by
    intro t
    rw [E.norm_ofReal_mul_coord w (hr0.le.trans (hs t).1)]
    calc E.clampRadius = r * ‖E.coord w‖ := by rw [hr]; field_simp
      _ ≤ s t * ‖E.coord w‖ := mul_le_mul_of_nonneg_right (hs t).1 hp.le
  let g : unitInterval → ℂ := fun t => E.inv (((s t : ℝ) : ℂ) * E.coord w)
  have gc : Continuous g := by
    refine E.continuousOn_inv.comp_continuous ?_ hns
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  have g0 : g 0 = w := by
    show E.inv (((s 0 : ℝ) : ℂ) * E.coord w) = w
    simp only [s, zero_mul, add_zero, Complex.ofReal_one, one_mul]
    exact E.inv_coord w hw
  have g1 : g 1 = E.clamp w := by
    show E.inv (((s 1 : ℝ) : ℂ) * E.coord w) = E.clamp w
    have : s 1 = r := by simp only [s]; ring
    rw [this, LogEndChart.clamp, if_neg (not_le.2 hK)]
  refine ⟨{ toFun := g, continuous_toFun := gc, source' := g0, target' := g1 }, ?_⟩
  intro t ht
  show g t ∈ U ∧ e w < e (g t) ∧ e (g t) ≤ 90
  have hst : s t < 1 := by
    have : t.1 * (r - 1) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
    show 1 + t.1 * (r - 1) < 1
    linarith
  have hs0 : 0 < s t := hr0.trans_le (hs t).1
  have heg : e (g t) = E.offset - E.slope * (Real.log (s t) + logNorm (E.coord w)) := by
    show e (E.inv _) = _
    rw [E.apply_inv_eq_offset_sub_slope_mul_log _ (hns t), E.norm_ofReal_mul_coord w hs0.le, Real.log_mul hs0.ne' hp.ne']
    rfl
  refine ⟨E.inv_mem _ (hns t), ?_, ?_⟩
  · rw [heg, E.eq_offset_sub_mul_logNorm w hw]
    have : Real.log (s t) < 0 := Real.log_neg hs0 hst
    nlinarith [E.slope_pos]
  · rw [show e (g t) = E.offset - E.slope * Real.log ‖((s t : ℝ) : ℂ) * E.coord w‖ from E.apply_inv_eq_offset_sub_slope_mul_log _ (hns t)]
    have hl : Real.log E.clampRadius ≤ Real.log ‖((s t : ℝ) : ℂ) * E.coord w‖ :=
      Real.log_le_log E.clampRadius_pos (hns t)
    rw [LogEndChart.clampRadius, Real.log_exp] at hl
    have := (div_le_iff₀ E.slope_pos).1 hl
    nlinarith [E.slope_pos]

end LogEndChart

theorem isPathConnected_of_circle_prod_three_ends (U : Set ℂ) (hUo : IsOpen U) (hU : IsPathConnected U) (e : Fin 3 → ℂ → ℝ)
    (E : ∀ j, LogEndChart U (e j)) (hsep : ∀ w ∈ U, ∀ i j, e i w < 100 → e j w < 100 → i = j)
    (lo : Fin 3 → ℝ) (hlo : ∀ j, lo j < 90) (Z : Set (Circle × ℂ))
    (h1 : univ ×ˢ {w | w ∈ U ∧ ∀ j, lo j < e j w} ⊆ Z)
    (h2 : Z ⊆ univ ×ˢ {w | w ∈ U ∧ ∀ j, lo j ≤ e j w}) : IsPathConnected Z := by
  set Mid : Set ℂ := {w | w ∈ U ∧ ∀ j, 90 ≤ e j w} with hMid
  have keep : ∀ x ∈ U, ∀ i j, 90 ≤ e j x → 90 ≤ e j ((E i).clamp x) := by
    intro x hx i j hj
    rcases (E i).clamp_eq_or_apply_clamp_eq_ninety x with h | h
    · rw [h]; exact hj
    · by_contra hlt
      push Not at hlt
      have := hsep _ ((E i).clamp_mem x hx) i j (by linarith) (by linarith)
      subst this
      linarith
  let R : ℂ → ℂ := fun w => (E 0).clamp ((E 1).clamp ((E 2).clamp w))
  have hRU : ∀ w ∈ U, R w ∈ Mid := by
    intro w hw
    have h2u := (E 2).clamp_mem w hw
    have h1u := (E 1).clamp_mem _ h2u
    refine ⟨(E 0).clamp_mem _ h1u, fun j => ?_⟩
    fin_cases j
    · exact (E 0).ninety_le_apply_clamp _ h1u
    · exact keep _ h1u 0 1 ((E 1).ninety_le_apply_clamp _ h2u)
    · exact keep _ h1u 0 2 (keep _ h2u 1 2 ((E 2).ninety_le_apply_clamp _ hw))
  have hRid : ∀ w ∈ Mid, R w = w := by
    intro w hw
    show (E 0).clamp ((E 1).clamp ((E 2).clamp w)) = w
    rw [(E 2).clamp_eq_self w hw.1 (hw.2 2), (E 1).clamp_eq_self w hw.1 (hw.2 1), (E 0).clamp_eq_self w hw.1 (hw.2 0)]
  have hRc : ContinuousOn R U := by
    refine ((E 0).continuousOn_clamp hUo).comp (((E 1).continuousOn_clamp hUo).comp ((E 2).continuousOn_clamp hUo) ?_) ?_
    · intro w hw; exact (E 2).clamp_mem w hw
    · intro w hw; exact (E 1).clamp_mem _ ((E 2).clamp_mem w hw)
  have hMidR : Mid = R '' U := by
    ext w
    constructor
    · intro hw; exact ⟨w, hw.1, hRid w hw⟩
    · rintro ⟨v, hv, rfl⟩; exact hRU v hv
  have hMidP : IsPathConnected Mid := by rw [hMidR]; exact hU.image' hRc
  have hMidA : Mid ⊆ {w | w ∈ U ∧ ∀ j, lo j < e j w} := fun w hw =>
    ⟨hw.1, fun j => (hlo j).trans_le (hw.2 j)⟩
  have hP : IsPathConnected ((univ : Set Circle) ×ˢ Mid) := isPathConnected_univ.prod hMidP
  have hPZ : (univ : Set Circle) ×ˢ Mid ⊆ Z := fun x hx => h1 ⟨trivial, hMidA hx.2⟩
  obtain ⟨m0, hm0⟩ := hMidP.nonempty
  refine ⟨((1 : Circle), m0), hPZ ⟨trivial, hm0⟩, ?_⟩
  rintro ⟨c, w⟩ hy
  have hw := (h2 hy).2
  have hjoin : ∃ w' ∈ Mid, JoinedIn Z (c, w) (c, w') := by
    by_cases hall : ∀ j, 90 ≤ e j w
    · exact ⟨w, ⟨hw.1, hall⟩, JoinedIn.refl hy⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨γ, hγ⟩ := (E j).exists_radialPath_to_clamp w hw.1 hj
      have hclU := (E j).clamp_mem w hw.1
      have hcl90 : e j ((E j).clamp w) = 90 := by
        rcases (E j).clamp_eq_or_apply_clamp_eq_ninety w with h | h
        · have := (E j).ninety_le_apply_clamp w hw.1
          rw [h] at this
          linarith
        · exact h
      refine ⟨(E j).clamp w, ⟨hclU, fun i => ?_⟩, ⟨(Path.refl c).prod γ, fun t => ?_⟩⟩
      · by_contra hlt
        push Not at hlt
        have := hsep _ hclU i j (by linarith) (by linarith)
        subst this
        linarith
      · show (c, γ t) ∈ Z
        rcases eq_or_lt_of_le t.2.1 with h0 | hpos
        · have : t = 0 := Subtype.ext h0.symm
          rw [this, γ.source]
          exact hy
        · obtain ⟨hU', hlt, hle⟩ := hγ t hpos
          refine h1 ⟨trivial, hU', fun i => ?_⟩
          by_cases hij : i = j
          · subst hij; exact (hw.2 i).trans_lt hlt
          · by_contra hlo'
            push Not at hlo'
            exact hij (hsep _ hU' i j (by linarith [hlo i]) (by linarith))
  obtain ⟨w', hw', hJ⟩ := hjoin
  exact ((hP.joinedIn _ ⟨trivial, hm0⟩ (c, w') ⟨trivial, hw'⟩).mono hPZ).trans hJ.symm

end LogEndCharts
end MonopoleEquations
