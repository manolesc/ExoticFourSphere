import MonopoleEquations.QuotientGluingModel.FoldPhaseFactor
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldMapLocalBranches

variable (g : GluingData)

lemma int_eq_zero_of_abs_mul_lt {m : ℤ} {L : ℝ} (hL : 0 < L) (h : |(m : ℝ) * L| < L) : m = 0 := by
  rw [abs_lt] at h
  have h1 : (m : ℝ) < 1 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hL.le; linarith
  have h2 : -1 < (m : ℝ) := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hL.le; linarith
  have : m < 1 := by exact_mod_cast h1
  have : -1 < m := by exact_mod_cast h2
  omega

lemma neg_two_lt_and_lt_two_of_abs_mul_lt {m : ℤ} {L : ℝ} (hL : 0 < L) (h : |(m : ℝ) * L| < 2 * L) : -2 < m ∧ m < 2 := by
  rw [abs_lt] at h
  have h1 : (m : ℝ) < 2 := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hL.le; linarith
  have h2 : -2 < (m : ℝ) := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hL.le; linarith
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

lemma eq_neg_and_angularTwist_eq_of_areaCoord_add_eq (hP : g.CutoffProfileProperties) {a b θ : ℝ} {j : ℤ} (h : g.areaCoord a + g.areaCoord b = j - g.twists.angularTwist θ)
    (ha : |a| < g.depth / 2 + g.heightUnit) (hb : ‖exp (b + θ * I) - 1‖ < 1 / 4) :
    a = -b ∧ g.twists.angularTwist θ = j ∧ |b| < 1 / 2 := by
  obtain ⟨hL, -, hr0, -⟩ := depth_heightUnit_expNegDepth_spec g hP
  set w := exp ((b : ℂ) + θ * I) with hw
  have hnw : ‖w‖ = Real.exp b := by rw [hw, Complex.norm_exp]; simp
  have hre : w.re = Real.exp b * Real.cos θ := by rw [hw, Complex.exp_re]; simp
  have h1 : |Real.exp b - 1| < 1 / 4 := by
    have := abs_norm_sub_norm_le w 1
    rw [hnw, norm_one] at this; linarith
  have h2 : 3 / 4 < w.re := by
    have := Complex.abs_re_le_norm (w - 1)
    rw [sub_re, one_re] at this
    have h3 := (abs_le.mp this).1
    linarith
  rw [abs_lt] at h1
  have hb1 : b < 1 / 2 := by
    by_contra hc; push Not at hc; have := Real.add_one_le_exp b; linarith
  have hb2 : -1 / 2 < b := by
    by_contra hc; push Not at hc
    have := Real.add_one_le_exp (-b)
    have hm : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos b, Real.exp_pos (-b)]
  have hcos : 0 < Real.cos θ := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos b).le hc
    linarith
  set n := toIocDiv Real.two_pi_pos (-π) θ
  set θ0 := toIocMod Real.two_pi_pos (-π) θ
  have hθ : θ0 + (n : ℝ) * (2 * π) = θ := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) θ
    rwa [zsmul_eq_mul] at this
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) θ
  have hc0 : Real.cos θ0 = Real.cos θ := by rw [← hθ, Real.cos_add_int_mul_two_pi]
  have hpi3 := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  have u1 : θ0 < π / 2 := by
    by_contra hc; push Not at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [hmem.2])
    linarith
  have u2 : -(π / 2) < θ0 := by
    by_contra hc; push Not at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ0) (by linarith) (by linarith [hmem.1])
    rw [Real.cos_neg] at this
    linarith
  have hg0 : g.twists.angularTwist θ0 = 0 := g.twists.angularTwist_eq_zero θ0 (by linarith) (by linarith)
  have hg : g.twists.angularTwist θ = ((n : ℤ) : ℝ) := by
    rw [← hθ, angularTwist_add_int_mul_two_pi, hg0]; ring
  have hS : g.areaCoord a = g.areaCoord (-b) + ((j - n : ℤ) : ℝ) := by
    rw [g.areaCoord_neg]; push_cast; linarith
  have hab := eq_add_int_mul_depth_of_areaCoord_eq_add g hS
  have hm0 : j - n = 0 := by
    apply int_eq_zero_of_abs_mul_lt (depth_pos g)
    rw [show ((j - n : ℤ) : ℝ) * g.depth = a + b by linarith, abs_lt]
    rw [abs_lt] at ha; constructor <;> linarith
  rw [hm0] at hab
  refine ⟨by push_cast at hab; linarith, ?_, by rw [abs_lt]; constructor <;> linarith⟩
  rw [hg]; congr 1; omega

lemma exp_neg_add_mul_I_eq_inv_conj (s θ : ℝ) : exp (((-s : ℝ) : ℂ) + θ * I) = (conj (exp (s + θ * I)))⁻¹ := by
  rw [← exp_conj, ← exp_neg]; congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma eq_horizontalNegFoldingMap_of_norm_snd_sub_one_lt (hP : g.CutoffProfileProperties) {p p' : ComplexTwoSpace} (hp' : p' ∈ g.tubeStrip .horizontalDeck 1) (f : g.HorizontalDeckFoldRel p p')
    (hn : ‖p.2 - 1‖ < 1 / 4) : p' = horizontalNegFoldingMap p := by
  obtain ⟨s, s', θ, j, e, e', hg, h1⟩ := f
  have h1' : p'.1 = (-1) ^ j * foldPhaseFactor g s θ / conj p.1 := h1
  have a := abs_lt_of_mem_tubeStrip_of_eq_exp g hP hp' e'
  obtain ⟨hab, hgj, hs⟩ := eq_neg_and_angularTwist_eq_of_areaCoord_add_eq g hP (a := s') (b := s) (θ := θ) (j := j) (by linarith) a
    (by rwa [← e])
  rw [abs_lt] at hs
  have hz : ∀ x : ℝ, |x| < 1 / 2 → g.twists.areaTwist (g.areaCoord x) = 0 := fun x hx =>
    g.twists.areaTwist_eq_zero _ (g.abs_areaCoord_le_of_abs_le_one x (by rw [abs_lt] at hx; rw [abs_le]; constructor <;> linarith))
  have hE : foldPhaseFactor g s θ = (-1) ^ j := by
    unfold foldPhaseFactor
    have hb0 : g.twists.areaTwist (g.areaCoord s) = 0 := hz s (by rw [abs_lt]; constructor <;> linarith)
    have hb1 : g.twists.areaTwist (-g.areaCoord s - g.twists.angularTwist θ) = 0 + ((-j : ℤ) : ℝ) := by
      rw [hgj, sub_eq_add_neg, ← g.areaCoord_neg, show -(j : ℝ) = ((-j : ℤ) : ℝ) by push_cast; ring,
        areaTwist_add_int, hz (-s) (by rw [abs_lt]; constructor <;> linarith)]
    rw [hb0, hb1, sub_zero, exp_neg_pi_mul_add_int_mul_I, neg_one_zpow_neg]; simp
  refine Prod.ext ?_ ?_
  · show p'.1 = (conj p.1)⁻¹
    rw [h1', hE, neg_one_zpow_mul_self, one_div]
  · show p'.2 = (conj p.2)⁻¹
    rw [e', e, ← exp_neg_add_mul_I_eq_inv_conj, hab]

end MonopoleEquations.FoldMapLocalBranches
