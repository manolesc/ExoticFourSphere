import MonopoleEquations.QuotientGluingModel.HorizontalDeckAreaCoordinate
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

def shiftedThirdNeighborOffset (g : GluingData) (s θ : ℝ) : ℝ := logNorm (localCoordAtOne (exp (s + θ * I))) + g.depth

def IsFamilyParam (g : GluingData) (q : ℝ × ℝ) : Prop :=
  -g.twists.angularTwist q.2 / 2 < g.areaCoord q.1 ∧ g.areaCoord q.1 ≤ 1 / 2 ∧ g.areaCoord q.1 ≤ 1 / 2 - g.twists.angularTwist q.2 ∧
  2 * g.areaCoord q.1 + g.twists.angularTwist q.2 < 1 ∧ 0 ≤ shiftedThirdNeighborOffset g q.1 q.2

def spineAreaCoord (g : GluingData) (θ : ℝ) : ℝ := 1 / 4 - g.twists.angularTwist θ / 4 - max (g.twists.angularTwist θ) 0 / 2
def spine (g : GluingData) (θ : ℝ) : ℝ := areaCoordInv g (spineAreaCoord g θ)

lemma re_exp_add_mul_I (s θ : ℝ) : (exp (s + θ * I)).re = Real.exp s * Real.cos θ := by
  rw [Complex.exp_re]; simp

lemma im_exp_add_mul_I (s θ : ℝ) : (exp (s + θ * I)).im = Real.exp s * Real.sin θ := by
  rw [Complex.exp_im]; simp

lemma norm_exp_add_mul_I_sub_one_sq (s θ : ℝ) :
    ‖exp (s + θ * I) - 1‖ ^ 2 = Real.exp s ^ 2 - 2 * Real.exp s * Real.cos θ + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, re_exp_add_mul_I, im_exp_add_mul_I]
  linear_combination (Real.exp s) ^ 2 * Real.sin_sq_add_cos_sq θ

lemma norm_exp_add_mul_I_add_one_sq (s θ : ℝ) :
    ‖exp (s + θ * I) + 1‖ ^ 2 = Real.exp s ^ 2 + 2 * Real.exp s * Real.cos θ + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, re_exp_add_mul_I, im_exp_add_mul_I]
  linear_combination (Real.exp s) ^ 2 * Real.sin_sq_add_cos_sq θ

lemma norm_localCoordAtOne (w : ℂ) : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by
  unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num

lemma logNorm_localCoordAtOne_nonneg {w : ℂ} (h : ‖w + 1‖ ^ 2 ≤ 4 * ‖w - 1‖ ^ 2) : 0 ≤ logNorm (localCoordAtOne w) := by
  unfold logNorm
  rcases eq_or_lt_of_le (norm_nonneg (w + 1)) with h0 | h0
  · rw [norm_localCoordAtOne, ← h0, div_zero, Real.log_zero]
  apply Real.log_nonneg
  rw [norm_localCoordAtOne, le_div_iff₀ h0, one_mul]
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

variable {g : GluingData}

lemma shiftedThirdNeighborOffset_nonneg_of_neg_one_le_logNorm (hL : 1 ≤ g.depth) {s θ : ℝ} (h : -1 ≤ logNorm (localCoordAtOne (exp (s + θ * I)))) :
    0 ≤ shiftedThirdNeighborOffset g s θ := by
  unfold shiftedThirdNeighborOffset; linarith

lemma shiftedThirdNeighborOffset_nonneg_of_cos_nonpos (hL : 1 ≤ g.depth) {s θ : ℝ} (h : Real.cos θ ≤ 0) : 0 ≤ shiftedThirdNeighborOffset g s θ := by
  apply shiftedThirdNeighborOffset_nonneg_of_neg_one_le_logNorm hL
  have : 0 ≤ logNorm (localCoordAtOne (exp (s + θ * I))) := by
    apply logNorm_localCoordAtOne_nonneg
    rw [norm_exp_add_mul_I_sub_one_sq, norm_exp_add_mul_I_add_one_sq]
    nlinarith [sq_nonneg (Real.exp s), Real.exp_pos s]
  linarith

lemma shiftedThirdNeighborOffset_nonneg_of_one_le (hL : 1 ≤ g.depth) {s θ : ℝ} (h : 1 ≤ s) : 0 ≤ shiftedThirdNeighborOffset g s θ := by
  apply shiftedThirdNeighborOffset_nonneg_of_neg_one_le_logNorm hL
  set w := exp (s + θ * I)
  have hR : 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hc := Real.cos_le_one θ
  have hsq : ‖w + 1‖ ^ 2 ≤ 9 * ‖w - 1‖ ^ 2 := by
    rw [norm_exp_add_mul_I_sub_one_sq, norm_exp_add_mul_I_add_one_sq]; nlinarith
  have hb : 0 < ‖w - 1‖ := by
    have : 0 < ‖w - 1‖ ^ 2 := by rw [norm_exp_add_mul_I_sub_one_sq]; nlinarith
    by_contra hn; rw [le_antisymm (not_lt.mp hn) (norm_nonneg _)] at this; norm_num at this
  have ha : 0 < ‖w + 1‖ := by
    have : 0 < ‖w + 1‖ ^ 2 := by rw [norm_exp_add_mul_I_add_one_sq]; nlinarith [Real.neg_one_le_cos θ]
    by_contra hn; rw [le_antisymm (not_lt.mp hn) (norm_nonneg _)] at this; norm_num at this
  have h3 : ‖w + 1‖ ≤ 3 * ‖w - 1‖ := by
    have := (pow_le_pow_iff_left₀ (norm_nonneg (w + 1)) (by positivity : 0 ≤ 3 * ‖w - 1‖)
      two_ne_zero).mp (by rw [mul_pow]; norm_num; linarith)
    exact this
  have hX : 2 / 3 ≤ ‖localCoordAtOne w‖ := by
    rw [norm_localCoordAtOne, le_div_iff₀ ha]; linarith
  have h1 : Real.log (2 / 3) ≤ logNorm (localCoordAtOne w) := Real.log_le_log (by norm_num) hX
  have h2 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (2 / 3) = - Real.log (3 / 2) := by
    rw [show (2 : ℝ) / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  linarith

lemma shiftedThirdNeighborOffset_nonneg_of_le (hL : 1 ≤ g.depth) {s s' θ : ℝ} (h0 : 0 < s) (h : s ≤ s')
    (he : 0 ≤ shiftedThirdNeighborOffset g s θ) : 0 ≤ shiftedThirdNeighborOffset g s' θ := by
  rcases le_or_gt (Real.cos θ) 0 with hc | hc
  · exact shiftedThirdNeighborOffset_nonneg_of_cos_nonpos hL hc
  set w := exp (s + θ * I)
  set w' := exp (s' + θ * I)
  have hR : 1 < Real.exp s := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h0
  have hR' : Real.exp s ≤ Real.exp s' := Real.exp_le_exp.mpr h
  have ha : 0 < ‖w + 1‖ := by
    have := norm_exp_add_mul_I_add_one_sq s θ
    have : 0 < ‖w + 1‖ ^ 2 := by rw [this]; positivity
    by_contra hn; rw [le_antisymm (not_lt.mp hn) (norm_nonneg _)] at this; norm_num at this
  have ha' : 0 < ‖w' + 1‖ := by
    have := norm_exp_add_mul_I_add_one_sq s' θ
    have : 0 < ‖w' + 1‖ ^ 2 := by rw [this]; positivity
    by_contra hn; rw [le_antisymm (not_lt.mp hn) (norm_nonneg _)] at this; norm_num at this
  have hb : 0 < ‖w - 1‖ := by
    have := norm_exp_add_mul_I_sub_one_sq s θ
    have hp : 0 < ‖w - 1‖ ^ 2 := by
      rw [this]; nlinarith [Real.cos_le_one θ]
    by_contra hn; rw [le_antisymm (not_lt.mp hn) (norm_nonneg _)] at hp; norm_num at hp
  have key : (‖w - 1‖ * ‖w' + 1‖) ^ 2 ≤ (‖w' - 1‖ * ‖w + 1‖) ^ 2 := by
    rw [mul_pow, mul_pow, norm_exp_add_mul_I_sub_one_sq, norm_exp_add_mul_I_add_one_sq, norm_exp_add_mul_I_sub_one_sq, norm_exp_add_mul_I_add_one_sq]
    have e : (Real.exp s' ^ 2 - 2 * Real.exp s' * Real.cos θ + 1) *
        (Real.exp s ^ 2 + 2 * Real.exp s * Real.cos θ + 1) -
        (Real.exp s ^ 2 - 2 * Real.exp s * Real.cos θ + 1) *
        (Real.exp s' ^ 2 + 2 * Real.exp s' * Real.cos θ + 1) =
        4 * (Real.cos θ * (Real.exp s' - Real.exp s) * (Real.exp s * Real.exp s' - 1)) := by ring
    have : 0 ≤ Real.cos θ * (Real.exp s' - Real.exp s) * (Real.exp s * Real.exp s' - 1) := by
      apply mul_nonneg (mul_nonneg hc.le (by linarith)); nlinarith
    linarith
  have key' : ‖w - 1‖ * ‖w' + 1‖ ≤ ‖w' - 1‖ * ‖w + 1‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key
  have hX : ‖localCoordAtOne w‖ ≤ ‖localCoordAtOne w'‖ := by
    rw [norm_localCoordAtOne, norm_localCoordAtOne, div_le_div_iff₀ ha ha']; nlinarith
  have hX0 : 0 < ‖localCoordAtOne w‖ := by rw [norm_localCoordAtOne]; positivity
  have := Real.log_le_log hX0 hX
  unfold shiftedThirdNeighborOffset at he ⊢; unfold logNorm at he ⊢; linarith

lemma angularTwist_mem_Ioo_of_isFamilyParam {q : ℝ × ℝ} (h : IsFamilyParam g q) : -1 < g.twists.angularTwist q.2 ∧ g.twists.angularTwist q.2 < 1 := by
  obtain ⟨a, b, c, -, -⟩ := h
  constructor <;> linarith

lemma areaCoord_spine (θ : ℝ) : g.areaCoord (spine g θ) = spineAreaCoord g θ := areaCoord_areaCoordInv g _

lemma isFamilyParam_spine (hL : 1 ≤ g.depth) {θ : ℝ} (h1 : -1 < g.twists.angularTwist θ) (h2 : g.twists.angularTwist θ < 1) :
    IsFamilyParam g (spine g θ, θ) := by
  unfold IsFamilyParam
  simp only [areaCoord_spine]
  unfold spineAreaCoord
  rcases le_or_gt 0 (g.twists.angularTwist θ) with hg | hg
  · rw [max_eq_left hg]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases eq_or_lt_of_le hg with h0 | h0
    · apply shiftedThirdNeighborOffset_nonneg_of_one_le hL
      apply le_of_lt; apply one_lt_of_one_div_eight_lt_areaCoord
      rw [areaCoord_spine]; unfold spineAreaCoord; rw [← h0]; norm_num
    · exact shiftedThirdNeighborOffset_nonneg_of_cos_nonpos hL (cos_neg_of_angularTwist_mem_Ioo_of_ne_zero h1 h2 h0.ne').le
  · rw [max_eq_right hg.le]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    exact shiftedThirdNeighborOffset_nonneg_of_cos_nonpos hL (cos_neg_of_angularTwist_mem_Ioo_of_ne_zero h1 h2 hg.ne).le

lemma isFamilyParam_of_mem_uIcc_spine (hL : 1 ≤ g.depth) {s θ s' : ℝ} (h : IsFamilyParam g (s, θ))
    (hs' : s' ∈ uIcc s (spine g θ)) : IsFamilyParam g (s', θ) := by
  have hb := angularTwist_mem_Ioo_of_isFamilyParam h
  have hsg' := isFamilyParam_spine hL hb.1 hb.2
  have hSS : g.areaCoord s' ∈ uIcc (g.areaCoord s) (g.areaCoord (spine g θ)) := by
    rw [Set.mem_uIcc] at hs' ⊢
    rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨(areaCoord_strictMono g).monotone h1, (areaCoord_strictMono g).monotone h2⟩
    · right; exact ⟨(areaCoord_strictMono g).monotone h1, (areaCoord_strictMono g).monotone h2⟩
  obtain ⟨a, b, c, d, e⟩ := h
  obtain ⟨a', b', c', d', e'⟩ := hsg'
  simp only at a b c d e a' b' c' d' e' hb
  rw [Set.mem_uIcc] at hSS
  refine ⟨by rcases hSS with h | h <;> linarith [h.1, h.2],
    by rcases hSS with h | h <;> linarith [h.1, h.2],
    by rcases hSS with h | h <;> linarith [h.1, h.2],
    by rcases hSS with h | h <;> linarith [h.1, h.2], ?_⟩
  simp only
  by_cases h0 : g.twists.angularTwist θ = 0
  · have hs0 : 0 < s := by rw [h0] at a; exact (areaCoord_pos_iff g).mp (by linarith)
    have hsp : 1 < spine g θ := by
      apply one_lt_of_one_div_eight_lt_areaCoord; rw [areaCoord_spine]; unfold spineAreaCoord; rw [h0]; norm_num
    rw [Set.mem_uIcc] at hs'
    rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact shiftedThirdNeighborOffset_nonneg_of_le hL hs0 h1 e
    · exact shiftedThirdNeighborOffset_nonneg_of_one_le hL (by linarith)
  · exact shiftedThirdNeighborOffset_nonneg_of_cos_nonpos hL (cos_neg_of_angularTwist_mem_Ioo_of_ne_zero hb.1 hb.2 h0).le

lemma joinedIn_of_forall_mem_uIcc {G : Set (ℝ × ℝ)} (f : ℝ → ℝ × ℝ) (hf : Continuous f) (x y : ℝ)
    (h : ∀ z ∈ uIcc x y, f z ∈ G) : JoinedIn G (f x) (f y) := by
  have hc : IsPathConnected (uIcc x y) := (convex_uIcc x y).isPathConnected nonempty_uIcc
  have := (hc.image hf).joinedIn (f x) (mem_image_of_mem f left_mem_uIcc) (f y)
    (mem_image_of_mem f right_mem_uIcc)
  exact this.mono (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

lemma isPathConnected_setOf_isFamilyParam (hL : 1 ≤ g.depth) : IsPathConnected {q : ℝ × ℝ | IsFamilyParam g q} := by
  have hgc : Continuous g.twists.angularTwist := g.twists.contDiff_angularTwist.continuous
  have hsc : Continuous (spine g) := by
    unfold spine spineAreaCoord; exact (continuous_areaCoordInv g).comp (by fun_prop)
  have g0 := angularTwist_zero (g := g)
  refine ⟨(spine g 0, 0), isFamilyParam_spine hL (by rw [g0]; norm_num) (by rw [g0]; norm_num), ?_⟩
  rintro ⟨s, θ⟩ hq
  have hb := angularTwist_mem_Ioo_of_isFamilyParam hq
  have j1 : JoinedIn {q | IsFamilyParam g q} (spine g 0, 0) (spine g θ, θ) := by
    apply joinedIn_of_forall_mem_uIcc (fun φ => (spine g φ, φ)) (by fun_prop) 0 θ
    intro φ hφ
    have : -1 < g.twists.angularTwist φ ∧ g.twists.angularTwist φ < 1 := by
      rcases le_total 0 θ with hθ | hθ
      · rw [uIcc_of_le hθ] at hφ
        exact ⟨by linarith [g.twists.monotone_angularTwist hφ.1], by linarith [g.twists.monotone_angularTwist hφ.2, hb.2]⟩
      · rw [uIcc_of_ge hθ] at hφ
        exact ⟨by linarith [g.twists.monotone_angularTwist hφ.1, hb.1], by linarith [g.twists.monotone_angularTwist hφ.2]⟩
    exact isFamilyParam_spine hL this.1 this.2
  have j2 : JoinedIn {q | IsFamilyParam g q} (spine g θ, θ) (s, θ) :=
    joinedIn_of_forall_mem_uIcc (G := {q | IsFamilyParam g q}) (fun s' => (s', θ)) (by fun_prop) (spine g θ) s
      (fun z hz => isFamilyParam_of_mem_uIcc_spine hL hq (by rw [uIcc_comm]; exact hz))
  exact j1.trans j2

end HorizontalDeckPairFamily
end MonopoleEquations
