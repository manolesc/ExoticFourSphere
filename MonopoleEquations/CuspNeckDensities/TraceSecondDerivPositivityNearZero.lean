import MonopoleEquations.CuspNeckDensities.TraceSecondDerivPositivityNearCusp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma mem_annulusAwayFromOne_of_norm_bounds {c : ConstantChoice} {δ : ℝ} (hδ1 : δ ≤ 1) {w : ℂ} (h1 : Real.exp (-c.terminalDepth) ≤ ‖w‖) (h2 : ‖w‖ ≤ Real.exp c.terminalDepth)
    (hx : ‖w - 1‖ < 1 → 2 * δ ≤ ‖localCoordAtOne w‖) : w ∈ annulusAwayFromOne c δ := by
  refine ⟨h1, h2, ?_⟩
  by_contra hlt; push Not at hlt
  have hw1 : ‖w - 1‖ < 1 := by linarith
  have hx' := hx hw1
  have hp : 1 ≤ ‖w + 1‖ := by
    have : ‖(2 : ℂ)‖ ≤ ‖w + 1‖ + ‖w - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(w + 1) - (w - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    simp at this; linarith
  have : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
    unfold localCoordAtOne; rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]; simp; nlinarith [norm_nonneg (w - 1)]
  linarith

lemma conj_mem_annulusAwayFromOne {c : ConstantChoice} {δ : ℝ} {w : ℂ} (h : w ∈ annulusAwayFromOne c δ) : conj w ∈ annulusAwayFromOne c δ := by
  have e : conj w - 1 = conj (w - 1) := by simp
  simp only [annulusAwayFromOne, Set.mem_ofPred_eq, e, Complex.norm_conj] at h ⊢; exact h

lemma neg_one_mem_annulusAwayFromOne {c : ConstantChoice} {δ : ℝ} (hδ : δ ≤ 1) (hs : 0 ≤ c.terminalDepth) : (-1 : ℂ) ∈ annulusAwayFromOne c δ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hs]
  · simp [hs]
  · norm_num; linarith

lemma exp_le_norm_of_le_logNorm {w : ℂ} (hw : w ≠ 0) {a : ℝ} (h : a ≤ logNorm w) : Real.exp a ≤ ‖w‖ := by
  rw [← Real.exp_log (norm_pos_iff.2 hw)]; exact Real.exp_le_exp.2 h
lemma norm_le_exp_of_logNorm_le {w : ℂ} (hw : w ≠ 0) {a : ℝ} (h : logNorm w ≤ a) : ‖w‖ ≤ Real.exp a := by
  rw [← Real.exp_log (norm_pos_iff.2 hw)]; exact Real.exp_le_exp.2 h
lemma norm_lt_exp_of_logNorm_lt {w : ℂ} (hw : w ≠ 0) {a : ℝ} (h : logNorm w < a) : ‖w‖ < Real.exp a := by
  rw [← Real.exp_log (norm_pos_iff.2 hw)]; exact Real.exp_lt_exp.2 h

variable [hP : Fact ProfileFunctionProperties] [hL : Fact TraceSecondDerivRules]

section
variable (P : LengthIndependentData) (hU : P.InitialDensityProperties)
include hU

lemma isSmoothNear_initialDensity {l t : ℝ} (hl : P.baseModulus / 2 < l) {y : ℂ} (hy : y ∈ offPunctures l) (hb : |t| * (P.constants.lengthOffset + cuspDepth P.constants l y) < 1) :
    IsSmoothNear (initialDensity P.constants l t) y := by
  have h1 : IsSmoothNear (fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2) (l, t, y) :=
    isSmoothNear_of_isOpen hU.isOpen_initialDensity_domain (fun q hq => hU.contDiffOn_initialDensity.contDiffAt (hU.isOpen_initialDensity_domain.mem_nhds hq)) ⟨hl, hy, hb⟩
  exact isSmoothNear_comp (f := fun y : ℂ => (l, t, y)) h1
    (isSmoothNear_of_contDiff (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)) y)

lemma traceSecondDeriv_initialDensity_eq_of_periodic {l t : ℝ} {z d : ℂ} (hd : ∀ y, initialDensity P.constants l t (y + d) = initialDensity P.constants l t y)
    (hs : IsSmoothNear (initialDensity P.constants l t) (z + d)) : traceSecondDeriv (initialDensity P.constants l t) z = traceSecondDeriv (initialDensity P.constants l t) (z + d) := by
  have e : initialDensity P.constants l t = fun y => initialDensity P.constants l t (y + d) := funext fun y => (hd y).symm
  have := (hL.out.traceSecondDeriv_comp_analyticAt (h := fun y => y + d) (analyticAt_id.add analyticAt_const) (u := initialDensity P.constants l t) hs).1
  rw [show traceSecondDeriv (initialDensity P.constants l t) z = traceSecondDeriv (fun y => initialDensity P.constants l t (y + d)) z from congrArg (fun u => traceSecondDeriv u z) e, this]
  simp

lemma traceSecondDeriv_initialDensity_pos_of_norm_lt_tenth (hAth : TwoArtanhHalfProperties) {l t δ : ℝ} (hPun : LengthIndependentData.PunctureCoordSpec l) (hs1 : 20 ≤ P.constants.initialDepth)
    (hs13 : P.constants.initialDepth + 2 ≤ P.constants.terminalDepth) (hA : 1 ≤ P.constants.lengthOffset) (hlb : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ l) (hl' : P.baseModulus / 2 < l)
    (ht : 0 ≤ t) (hδ : 0 < δ) (hδs : 2 * δ ≤ Real.exp (-(P.constants.terminalDepth + 2)))
    (hδl : Real.exp (-(3 / 2 * l)) * (Real.exp P.constants.terminalDepth + 2) < δ)
    (hT23 : ∀ w ∈ annulusAwayFromOne P.constants δ, IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalDeck ((scaleOfModulus P.constants l, scaleOfModulus P.constants l), y)) w ∧
      0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalDeck ((scaleOfModulus P.constants l, scaleOfModulus P.constants l), y)) w)
    (hT13 : ∀ w ∈ annulusAwayFromOne P.constants δ, IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) w ∧
      0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) w)
    {Z : ℂ} (hZ : ‖Z‖ < 1 / 10) (hS : Z ∈ offPunctures l) (htb : t * (P.constants.lengthOffset + cuspDepth P.constants l Z) < 1) :
    0 < traceSecondDeriv (initialDensity P.constants l t) Z := by
  have hl4 : 4 ≤ l := by nlinarith
  have hl0 : 0 < l := by linarith
  have hδ1 : δ ≤ 1 := by
    have : Real.exp (-(P.constants.terminalDepth + 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hr := latticeReduce_eq_self_of_norm_lt_two hAth hl4 (y := Z) (by linarith)
  have hSZ : Z ≠ puncturePos l ∧ Z ≠ -puncturePos l := by simpa [offPunctures, hr] using hS
  have he32 : Real.exp (-(P.constants.terminalDepth + 2)) ≤ Real.exp (-(P.constants.terminalDepth + 3 / 2)) := Real.exp_le_exp.2 (by linarith)
  by_cases hZ0 : Z = 0
  · subst hZ0
    have hv : conj (twistCoordOfLog l 0) = -1 := by simp [twistCoordOfLog, twistCoordinate, localCoordAtOne]
    refine traceSecondDeriv_initialDensity_pos_near_bubble P hU hAth hPun hl4 hl' (by norm_num) hS (by simp [localCoordAtOne]; positivity) ?_
    rw [hv]; exact hT13 _ (neg_one_mem_annulusAwayFromOne hδ1 (by linarith))
  have hsz := (hAth.norm_localCoord_exp_bounds Z (by linarith)).1
  have hζ0 : localCoordAtOne (exp Z) ≠ 0 := by
    intro h; rw [h, norm_zero] at hsz; exact hZ0 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  rcases le_or_gt (-logNorm (localCoordAtOne (exp Z))) (P.constants.terminalDepth + 3 / 2) with h1 | h1
  · have hre : |Z.re| ≤ ‖Z‖ := abs_re_le_norm Z
    have hK : exp Z ∈ annulusAwayFromOne P.constants δ := by
      refine mem_annulusAwayFromOne_of_norm_bounds hδ1 ?_ ?_ fun _ => ?_
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith [abs_le.1 hre])
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith [abs_le.1 hre])
      · linarith [exp_le_norm_of_le_logNorm hζ0 (a := -(P.constants.terminalDepth + 3 / 2)) (by linarith)]
    exact traceSecondDeriv_initialDensity_pos_of_exp_mem_annulus P hU hl' hl0 (by linarith) hK hδ hδl (hT23 _ hK)
  rcases lt_or_ge (-logNorm (localCoordAtOne (exp Z))) (2 * l - (P.constants.terminalDepth + 3 / 2)) with h2 | h2
  · exact traceSecondDeriv_initialDensity_pos_of_coord_mem_neck P hU hAth hl' hl0 (by linarith) (by linarith) hZ0 (by linarith) (by linarith) (by linarith)
  obtain ⟨-, -, -, hz, hprod⟩ := hPun.analyticAt_twistCoordOfLog Z (by linarith) hSZ.2
  have hp := hprod hZ0
  have hv0 : twistCoordOfLog l Z ≠ 0 := fun h => hSZ.1 (hz.1 h)
  have hnv : localCoordAtOne (twistCoordOfLog l Z) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp
    have : (Real.exp (-(2 * l)) : ℂ) = 0 := by linear_combination hp
    exact (Real.exp_pos _).ne' (by exact_mod_cast this)
  have hsum : logNorm (localCoordAtOne (twistCoordOfLog l Z)) + logNorm (localCoordAtOne (exp Z)) = -(2 * l) := by
    unfold logNorm
    rw [← Real.log_mul (norm_ne_zero_iff.2 hnv) (norm_ne_zero_iff.2 hζ0), ← norm_mul, hp, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  have hA0 : 0 < P.constants.lengthOffset := by linarith
  by_cases c1 : P.constants.terminalDepth + 1 < 2 * logNorm (twistCoordOfLog l Z)
  · exact traceSecondDeriv_initialDensity_pos_near_cusp P hU hAth hPun hl4 hl' hA0 (by linarith) (by linarith) ht (by linarith) hS (Or.inl rfl) c1 htb
  by_cases c2 : P.constants.terminalDepth + 1 < -2 * logNorm (twistCoordOfLog l Z)
  · exact traceSecondDeriv_initialDensity_pos_near_cusp P hU hAth hPun hl4 hl' hA0 (by linarith) (by linarith) ht (by linarith) hS (Or.inr rfl) c2 htb
  push Not at c1 c2
  have hK : twistCoordOfLog l Z ∈ annulusAwayFromOne P.constants δ := by
    refine mem_annulusAwayFromOne_of_norm_bounds hδ1 (exp_le_norm_of_le_logNorm hv0 (by linarith)) (norm_le_exp_of_logNorm_le hv0 (by linarith)) fun _ => ?_
    linarith [exp_le_norm_of_le_logNorm hnv (a := -(P.constants.terminalDepth + 3 / 2)) (by linarith)]
  refine traceSecondDeriv_initialDensity_pos_near_bubble P hU hAth hPun hl4 hl' (by linarith) hS ?_ (hT13 _ (conj_mem_annulusAwayFromOne hK))
  exact norm_lt_exp_of_logNorm_lt hζ0 (by linarith)
end

end MonopoleEquations.InitialDensityTraceSecondDeriv
