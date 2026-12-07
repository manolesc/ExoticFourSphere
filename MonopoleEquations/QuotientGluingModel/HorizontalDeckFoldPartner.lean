import MonopoleEquations.QuotientGluingModel.FoldPartners
import Mathlib.Analysis.Real.Pi.Bounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluedPairEquivalence

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma heightUnit_pos (hL : 0 < g.depth) : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity

lemma scaledLogNorm_exp (x φ : ℝ) : g.scaledLogNorm (exp (↑x + ↑φ * I)) = x / g.heightUnit := by
  simp [GluingData.scaledLogNorm, logNorm, Complex.norm_exp]

lemma div_heightUnit_bounds_iff (hL : 0 < g.depth) (x : ℝ) : (-500 ≤ x / g.heightUnit ↔ -(g.depth / 2) ≤ x) ∧
    (x / g.heightUnit ≤ 500 ↔ x ≤ g.depth / 2) := by
  have h := heightUnit_pos hL
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold GluingData.heightUnit
  constructor <;> constructor <;> intro <;> linarith

lemma areaCoord_strictMono : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

lemma areaCoord_depth_half : g.areaCoord (g.depth / 2) = 1 / 2 := by
  have h := g.areaCoord_add_depth (-(g.depth / 2))
  rw [show -(g.depth / 2) + g.depth = g.depth / 2 by ring, g.areaCoord_neg] at h
  linarith

lemma areaCoord_bounds {s : ℝ} (h1 : -(g.depth / 2) ≤ s) (h2 : s ≤ g.depth / 2) : -(1 / 2) ≤ g.areaCoord s ∧ g.areaCoord s ≤ 1 / 2 := by
  have a := (areaCoord_strictMono (g := g)).monotone h1
  have b := (areaCoord_strictMono (g := g)).monotone h2
  rw [g.areaCoord_neg, areaCoord_depth_half] at a
  rw [areaCoord_depth_half] at b
  exact ⟨a, b⟩

lemma exists_areaCoord_eq (hL : 0 < g.depth) {σ : ℝ} (h1 : -(1 / 2) ≤ σ) (h2 : σ ≤ 1 / 2) :
    ∃ s', -(g.depth / 2) ≤ s' ∧ s' ≤ g.depth / 2 ∧ g.areaCoord s' = σ := by
  have hc : ContinuousOn g.areaCoord (Icc (-(g.depth / 2)) (g.depth / 2)) := g.contDiff_areaCoord.continuous.continuousOn
  obtain ⟨s', ⟨a, b⟩, h⟩ := intermediate_value_Icc (by linarith : -(g.depth / 2) ≤ g.depth / 2) hc
    (show σ ∈ Icc (g.areaCoord (-(g.depth / 2))) (g.areaCoord (g.depth / 2)) by
      rw [g.areaCoord_neg, areaCoord_depth_half]; exact ⟨h1, h2⟩)
  exact ⟨s', a, b, h⟩

lemma re_exp_add_mul_I (x φ : ℝ) : (exp (↑x + ↑φ * I)).re = Real.exp x * Real.cos φ := by
  simp [Complex.exp_re]

lemma neg_half_le_logNorm_localCoordAtOne_exp {L x φ : ℝ} (hL : 0 ≤ L) (hc : Real.cos φ < 0) (hx : x ≤ L / 2) :
    -(L / 2) ≤ logNorm (localCoordAtOne (exp (↑x + ↑φ * I))) := by
  set w := exp (↑x + ↑φ * I) with hw
  by_cases hw1 : w + 1 = 0
  · have : localCoordAtOne w = 0 := by simp [localCoordAtOne, hw1]
    rw [this]; simp [logNorm]; linarith
  have hre : w.re < 0 := by rw [hw, re_exp_add_mul_I]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hc
  have h1 : 1 ≤ ‖w - 1‖ := by
    have := Complex.abs_re_le_norm (w - 1)
    simp only [Complex.sub_re, Complex.one_re] at this
    rw [abs_of_neg (by linarith)] at this; linarith
  have hn : ‖w‖ = Real.exp x := by rw [hw, Complex.norm_exp]; simp
  have hex : Real.exp x ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr hx
  have h2 : ‖w + 1‖ ≤ Real.exp (L / 2) + 1 := by
    calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hn, norm_one]; linarith
  have hpos : 0 < ‖w + 1‖ := norm_pos_iff.mpr hw1
  have hE : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hXX : 2 / (Real.exp (L / 2) + 1) ≤ ‖localCoordAtOne w‖ := by
    rw [show localCoordAtOne w = 2 * (w - 1) / (w + 1) from rfl, norm_div, norm_mul, Complex.norm_two]
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  have hlow : Real.log (2 / (Real.exp (L / 2) + 1)) ≥ -(L / 2) := by
    have : Real.exp (-(L / 2)) ≤ 2 / (Real.exp (L / 2) + 1) := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hinv := Real.exp_pos (L / 2)
      rw [inv_mul_eq_div, ← sub_nonneg]
      have h1' : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
      rw [show (2 : ℝ) - (Real.exp (L / 2) + 1) / Real.exp (L / 2) =
        (Real.exp (L / 2) - 1) / Real.exp (L / 2) by field_simp; ring]
      exact div_nonneg (by linarith) hinv.le
    calc -(L / 2) = Real.log (Real.exp (-(L / 2))) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) this
  unfold logNorm
  exact le_trans hlow (Real.log_le_log (by positivity) hXX)

lemma norm_exp_neg_pi_mul_I (x : ℝ) : ‖exp (-π * (x : ℂ) * I)‖ = 1 := by
  rw [show -(π : ℂ) * (x : ℂ) * I = ((-π * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma hasFoldPartner_horizontalDeck_of_angle_lift (M : QuotientModel g C X) (hg : g.IsAdmissible) (hL : 0 < g.depth) (hMem : TubeCoordMembership) (hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain)
    {u : ComplexTwoSpace} (hu : u ∈ M.offFixedPieceAwayFromCorners) {N w : ℂ} (hq : (N, w) ∈ g.normalizedTubeDomain .horizontalDeck) (he : g.normalizedTubeChart .horizontalDeck (N, w) = u)
    (h1 : ‖N‖ = 1) (β : Bool) (s φ : ℝ) (hw : w = exp (↑s + ↑φ * I))
    (ha : -(g.depth / 2) ≤ s) (hb : s ≤ g.depth / 2)
    (c2 : g.areaCoord s ≤ 1 / 2 - g.twists.angularTwist φ) (c3 : -(1 / 2) - g.twists.angularTwist φ ≤ g.areaCoord s)
    (c4 : 2 * g.areaCoord s + g.twists.angularTwist φ ≠ 0) (c5 : g.twists.angularTwist φ = 0 ∨ Real.cos φ < 0) : HasFoldPartner M β u := by
  subst hw
  have hN0 : N ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hw0 : exp (↑s + ↑φ * I) ≠ 0 := Complex.exp_ne_zero _
  have hw1 : exp (↑s + ↑φ * I) ≠ 1 := hq.2.1
  obtain ⟨hσ1, hσ2⟩ := areaCoord_bounds (g := g) ha hb
  obtain ⟨s', hs'a, hs'b, hS'⟩ := exists_areaCoord_eq (g := g) hL (σ := -g.areaCoord s - g.twists.angularTwist φ) (by linarith) (by linarith)
  have hH := (mem_middlePieceAwayFromCorners_iff_cutLevel_le hMem hg hN0 hw0 hw1 h1).mp ⟨hq, normalizedTubeChart_mem_of_eq he hu.1⟩
  set E : ℂ := exp (-π * (g.twists.areaTwist (g.areaCoord s') - g.twists.areaTwist (g.areaCoord s) : ℝ) * Complex.I) with hE
  have hn0 : ‖E / conj N‖ = 1 := by
    rw [norm_div, Complex.norm_conj, h1, hE, norm_exp_neg_pi_mul_I, div_one]
  have a0 : E / conj N ≠ 0 := fun h => by rw [h, norm_zero] at hn0; exact zero_ne_one hn0
  have a2 : exp (↑s' + ↑φ * I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : g.twists.angularTwist φ = 0 → exp (↑s' + ↑φ * I) = (conj (exp (↑s + ↑φ * I)))⁻¹ := by
    intro h0
    have : s' = -s := by
      apply (areaCoord_strictMono (g := g)).injective
      rw [hS', g.areaCoord_neg, h0]; ring
    subst this
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [Complex.conj_ofReal] <;> ring
  have a3 : exp (↑s' + ↑φ * I) ≠ 1 := by
    intro h
    rcases c5 with h0 | hc
    · rw [hinv h0] at h
      exact inv_conj_ne_one hw1 h
    · have := congrArg Complex.re h
      rw [re_exp_add_mul_I, Complex.one_re] at this
      nlinarith [Real.exp_pos s']
  obtain ⟨hq0, hPc0⟩ := (mem_middlePieceAwayFromCorners_iff_cutLevel_le (D := .horizontalDeck) (q := (E / conj N, exp (↑s' + ↑φ * I))) hMem hg a0 a2 a3 hn0).mpr (by
    intro j; fin_cases j
    · show (0 : ℝ) ≤ g.scaledLogNorm (exp (↑s' + ↑φ * I)) + 500
      rw [scaledLogNorm_exp]; have := (div_heightUnit_bounds_iff (g := g) hL s').1.2 hs'a; linarith
    · show (0 : ℝ) ≤ 500 - g.scaledLogNorm (exp (↑s' + ↑φ * I))
      rw [scaledLogNorm_exp]; have := (div_heightUnit_bounds_iff (g := g) hL s').2.2 hs'b; linarith
    · show (0 : ℝ) ≤ g.scaledLogNorm (localCoordAtOne (exp (↑s' + ↑φ * I))) + 1000
      rcases c5 with h0 | hc
      · rw [hinv h0, localCoordAtOne_inv_conj hw0, scaledLogNorm_neg_conj]
        have := hH 2; exact this
      · have hx := neg_half_le_logNorm_localCoordAtOne_exp (le_of_lt hL) hc hs'b
        have hr := heightUnit_pos (g := g) hL
        show (0 : ℝ) ≤ logNorm (localCoordAtOne (exp (↑s' + ↑φ * I))) / g.heightUnit + 1000
        have : -500 ≤ logNorm (localCoordAtOne (exp (↑s' + ↑φ * I))) / g.heightUnit := by
          rw [le_div_iff₀ hr]; unfold GluingData.heightUnit; linarith
        linarith)
  have hl1 : g.scaledLogNorm N < 1 := by rw [scaledLogNorm_eq_zero_of_norm_eq_one h1]; norm_num
  refine ⟨_, hPc0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, not_eq_xor_true β, hPcMt hu.1, hPcMt hPc0, _, hq, _,
    hq0, he, rfl, hl1, s, s', φ, 0, rfl, rfl, by rw [hS']; push_cast; ring, ?_⟩)), ?_⟩
  · show E / conj N = _
    rw [hE, hS']; simp
  rcases lt_or_gt_of_ne c4 with hlt | hgt
  · refine Or.inr fun hY0 => ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨E / conj N,
      s', s, φ, hn0, by linarith, by linarith, by linarith, by linarith, hq0, hY0, rfl, ?_⟩, rfl⟩))))⟩
    rw [← he]
    congr 1
    refine Prod.ext ?_ rfl
    show N = _
    rw [hE, map_div₀, Complex.conj_conj, ← Complex.exp_conj]
    have hc : conj (-(π : ℂ) * ((g.twists.areaTwist (g.areaCoord s') - g.twists.areaTwist (g.areaCoord s) : ℝ) : ℂ) * I) =
        -(π : ℂ) * ((g.twists.areaTwist (g.areaCoord s) - g.twists.areaTwist (g.areaCoord s') : ℝ) : ℂ) * I := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hc, div_div_eq_mul_div]
    field_simp
  · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨N, s, s', φ, h1, by linarith, hσ2,
      c2, hS', hq, hu, he.symm, rfl⟩, rfl⟩))))⟩

end MonopoleEquations.GluedPairEquivalence
