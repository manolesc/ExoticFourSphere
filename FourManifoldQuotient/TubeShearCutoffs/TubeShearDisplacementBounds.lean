import FourManifoldQuotient.TubeShearCutoffs.CutoffShearTerm

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace TubeShear

variable (k : Parameters)

lemma shearDisplacement_sub_eq (a a' w w' z t t' : ℂ) (ha : a = t * z * (1 + w)) (ha' : a' = t' * z * (1 + w'))
    (hd : 4 - a ≠ 0) (hd' : 4 - a' ≠ 0) :
    a * (1 + w) / (4 - a) - a' * (1 + w') / (4 - a') =
      (w - w') * (a / (4 - a)) + (1 + w') * (4 * (z * ((t - t') * (1 + w) + t' * (w - w')))) /
        ((4 - a) * (4 - a')) := by
  have key : z * ((t - t') * (1 + w) + t' * (w - w')) = a - a' := by rw [ha, ha']; ring
  rw [key]
  field_simp
  ring

lemma norm_tubeShear_sub_sub_le_of_cutoffNearOne_eq_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖) (hCc : C * k.cutoffRadius < 1 / 100)
    {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2) (w w' : ℂ) (h' : k.cutoffNearOne w' = 0) :
    ‖(k.tubeShear z w - w) - (k.tubeShear z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  have e' : k.tubeShear z w' - w' = 0 := by
    have := norm_tubeShear_sub_self_le k hB hc hc1 hz w'
    rw [h'] at this
    exact norm_le_zero_iff.mp (by simpa using this)
  rw [e', sub_zero]
  have hw := norm_tubeShear_sub_self_le k hB hc hc1 hz w
  have ht := cutoffNearOne_nonneg_and_le_one k hB w
  have hl := hC w w'
  rw [h', sub_zero, abs_of_nonneg ht.1] at hl
  have hd : 0 ≤ ‖w - w'‖ := norm_nonneg _
  have step : 2 * k.cutoffNearOne w * ‖z‖ ≤ 2 * (C / k.cutoffRadius * ‖w - w'‖) * k.cutoffRadius ^ 2 := by
    have : 0 ≤ C / k.cutoffRadius * ‖w - w'‖ := by positivity
    have := mul_le_mul hl hz.le (norm_nonneg z) this
    nlinarith
  have eq : 2 * (C / k.cutoffRadius * ‖w - w'‖) * k.cutoffRadius ^ 2 = 2 * (C * k.cutoffRadius) * ‖w - w'‖ := by
    field_simp
  nlinarith

lemma norm_tubeShear_sub_sub_le_of_cutoffNearOne_ne_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖) (hCc : C * k.cutoffRadius < 1 / 100)
    {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2) (w w' : ℂ) (h : k.cutoffNearOne w ≠ 0) (h' : k.cutoffNearOne w' ≠ 0) :
    ‖(k.tubeShear z w - w) - (k.tubeShear z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  have hd := four_sub_cutoffShearTerm_ne_zero k hB hc hc1 hz w
  have hd' := four_sub_cutoffShearTerm_ne_zero k hB hc hc1 hz w'
  rw [tubeShear_sub_self k z w hd, tubeShear_sub_self k z w' hd',
    shearDisplacement_sub_eq (cutoffShearTerm k z w) (cutoffShearTerm k z w') w w' z (k.cutoffNearOne w) (k.cutoffNearOne w') rfl rfl hd hd']
  set a := cutoffShearTerm k z w
  set a' := cutoffShearTerm k z w'
  set δ := ‖w - w'‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hg := le_norm_four_sub_cutoffShearTerm k hB hc hc1 hz w
  have hg' := le_norm_four_sub_cutoffShearTerm k hB hc hc1 hz w'
  have hs := norm_cutoffShearTerm_le_of_norm_lt_sq k hB hc hc1 hz w
  have h1 := (norm_bounds_of_cutoffNearOne_ne_zero k hB hc hc1 h).1
  have h1' := (norm_bounds_of_cutoffNearOne_ne_zero k hB hc hc1 h').1
  have ht := cutoffNearOne_nonneg_and_le_one k hB w
  have ht' := cutoffNearOne_nonneg_and_le_one k hB w'
  have hX : ‖(w - w') * (a / (4 - a))‖ ≤ δ / 100 := by
    rw [norm_mul, norm_div]
    have : ‖a‖ / ‖4 - a‖ ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [div_nonneg (norm_nonneg a) (norm_nonneg (4 - a))]
  set K := C / k.cutoffRadius * δ
  have hK : 0 ≤ K := by positivity
  have hQ : ‖((k.cutoffNearOne w : ℂ) - (k.cutoffNearOne w' : ℂ)) * (1 + w) + (k.cutoffNearOne w' : ℂ) * (w - w')‖ ≤
      5 / 2 * K + δ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg ht'.1]
    have hl := hC w w'
    have a1 : |k.cutoffNearOne w - k.cutoffNearOne w'| * ‖1 + w‖ ≤ K * (5 / 2) :=
      mul_le_mul hl h1 (norm_nonneg _) hK
    have a2 : k.cutoffNearOne w' * δ ≤ δ := mul_le_of_le_one_left hδ ht'.2
    linarith
  have hKc : k.cutoffRadius ^ 2 * K = C * k.cutoffRadius * δ := by
    simp only [K]; field_simp
  have hY : ‖(1 + w') * (4 * (z * (((k.cutoffNearOne w : ℂ) - (k.cutoffNearOne w' : ℂ)) * (1 + w) +
      (k.cutoffNearOne w' : ℂ) * (w - w')))) / ((4 - a) * (4 - a'))‖ ≤ 3 * (C * k.cutoffRadius) * δ + k.cutoffRadius ^ 2 * δ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      div_le_iff₀ (by positivity)]
    have n4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [n4]
    set Q := ‖((k.cutoffNearOne w : ℂ) - (k.cutoffNearOne w' : ℂ)) * (1 + w) + (k.cutoffNearOne w' : ℂ) * (w - w')‖
    have hQ0 : 0 ≤ Q := norm_nonneg _
    have b1 : ‖z‖ * Q ≤ k.cutoffRadius ^ 2 * (5 / 2 * K + δ) :=
      mul_le_mul hz.le hQ hQ0 (sq_nonneg _)
    have b2 : ‖1 + w'‖ * (4 * (‖z‖ * Q)) ≤ 5 / 2 * (4 * (k.cutoffRadius ^ 2 * (5 / 2 * K + δ))) :=
      mul_le_mul h1' (by linarith) (by positivity) (by norm_num)
    have b3 : 49 / 4 ≤ ‖4 - a‖ * ‖4 - a'‖ := by nlinarith
    have hpos : 0 ≤ 3 * (C * k.cutoffRadius) * δ + k.cutoffRadius ^ 2 * δ := by positivity
    have b4 : (3 * (C * k.cutoffRadius) * δ + k.cutoffRadius ^ 2 * δ) * (49 / 4) ≤
        (3 * (C * k.cutoffRadius) * δ + k.cutoffRadius ^ 2 * δ) * (‖4 - a‖ * ‖4 - a'‖) :=
      mul_le_mul_of_nonneg_left b3 hpos
    have hCcδ : 0 ≤ C * k.cutoffRadius * δ := by positivity
    nlinarith
  refine (norm_add_le _ _).trans ?_
  have c2 : k.cutoffRadius ^ 2 < 1 / 10000 := by nlinarith
  nlinarith

lemma norm_tubeShear_sub_sub_le (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖) (hCc : C * k.cutoffRadius < 1 / 100)
    {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2) (w w' : ℂ) :
    ‖(k.tubeShear z w - w) - (k.tubeShear z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  by_cases h' : k.cutoffNearOne w' = 0
  · exact norm_tubeShear_sub_sub_le_of_cutoffNearOne_eq_zero k hB hc hc1 hC0 hC hCc hz w w' h'
  by_cases h : k.cutoffNearOne w = 0
  · rw [norm_sub_rev, norm_sub_rev w w']
    exact norm_tubeShear_sub_sub_le_of_cutoffNearOne_eq_zero k hB hc hc1 hC0 hC hCc hz w' w h
  exact norm_tubeShear_sub_sub_le_of_cutoffNearOne_ne_zero k hB hc hc1 hC0 hC hCc hz w w' h h'

lemma contDiffAt_tubeShear (hB : BasicCutoffProperties) (p : ComplexTwoSpace) (hd : 4 - cutoffShearTerm k p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => k.tubeShear q.1 q.2) p := by
  have hchi : ContDiff ℝ ∞ (fun q : ComplexTwoSpace => ((k.cutoffNearOne q.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hB.contDiff_cutoffNearOne k).comp contDiff_snd)
  have hA : ContDiff ℝ ∞ (fun q : ComplexTwoSpace => cutoffShearTerm k q.1 q.2) :=
    (hchi.mul contDiff_fst).mul (contDiff_const.add contDiff_snd)
  have hN : ContDiff ℝ ∞ (fun q : ComplexTwoSpace => 4 * q.2 + cutoffShearTerm k q.1 q.2) :=
    (contDiff_const.mul contDiff_snd).add hA
  have hD : ContDiff ℝ ∞ (fun q : ComplexTwoSpace => 4 - cutoffShearTerm k q.1 q.2) := contDiff_const.sub hA
  have e : (fun q : ComplexTwoSpace => k.tubeShear q.1 q.2) =
      fun q : ComplexTwoSpace => (4 * q.2 + cutoffShearTerm k q.1 q.2) * (4 - cutoffShearTerm k q.1 q.2)⁻¹ := by
    funext q; rw [tubeShear_eq, div_eq_mul_inv]
  rw [e]
  exact hN.contDiffAt.mul (hD.contDiffAt.fun_inv hd)

end TubeShear
end FourManifoldQuotient
