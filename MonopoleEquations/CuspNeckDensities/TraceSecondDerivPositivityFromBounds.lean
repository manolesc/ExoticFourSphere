import MonopoleEquations.CuspNeckDensities.TraceSecondDerivPositivityNearZero
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable [hP : Fact ProfileFunctionProperties] [hL : Fact TraceSecondDerivRules]

theorem traceSecondDerivInitialDensityPos_of_bounds (P : LengthIndependentData) (hadm : P.IsAdmissible) (hU : P.InitialDensityProperties) (hPuncture : PunctureEstimatesHold) (hAth : TwoArtanhHalfProperties)
    {δ t0 cf : ℝ} (hδ : 0 < δ) (hδs : 2 * δ ≤ Real.exp (-(P.constants.terminalDepth + 2))) (hδc : 2 * δ ≤ cf)
    (hfar : ∀ z : ℂ, |z.im| ≤ π → 1 / 10 ≤ ‖z‖ → exp z ≠ -1 → cf ≤ ‖localCoordAtOne (exp z)‖)
    (hT23 : ∀ s s' : ℝ, 0 ≤ s → s ≤ t0 → 0 ≤ s' → s' ≤ t0 → ∀ w ∈ annulusAwayFromOne P.constants δ,
      IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalDeck ((s, s'), y)) w ∧ 0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalDeck ((s, s'), y)) w)
    (hT13 : ∀ s s' : ℝ, 0 ≤ s → s ≤ t0 → 0 ≤ s' → s' ≤ t0 → ∀ w ∈ annulusAwayFromOne P.constants δ,
      IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalNeg ((s, s'), y)) w ∧ 0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalNeg ((s, s'), y)) w)
    (ht0 : scaleOfModulus P.constants P.baseModulus ≤ t0) (hbig : Real.exp (-(3 / 2 * P.baseModulus)) * (Real.exp P.constants.terminalDepth + 2) < δ) :
    P.TraceSecondDerivInitialDensityPos := by
  intro t l ht hl W hW htb
  have hs1 := hadm.twenty_le_initialDepth; have hA := hadm.one_le_lengthOffset; have hs3 := hadm.initialDepth_add_two_le_terminalDepth; have hl0 := hadm.hundred_mul_terminalDepth_add_lengthOffset_le
  have hlb : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have hl4 : 4 ≤ l := by linarith
  have hl' : P.baseModulus / 2 < l := by linarith
  have hA0 : 0 < P.constants.lengthOffset := by linarith
  have hPun := hPuncture l (by linarith)
  have htl0 : 0 ≤ scaleOfModulus P.constants l := (scaleOfModulus_pos P.constants hlpos hA0).le
  have htl : scaleOfModulus P.constants l ≤ t0 := le_trans (by unfold scaleOfModulus; exact inv_anti₀ (by linarith) (by linarith)) ht0
  have ht' : t ≤ t0 := ht.2.trans ht0
  have hδl : Real.exp (-(3 / 2 * l)) * (Real.exp P.constants.terminalDepth + 2) < δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)) hbig
  have hδ1 : δ ≤ 1 := by
    have : Real.exp (-(P.constants.terminalDepth + 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have T23 := hT23 _ _ htl0 htl htl0 htl
  have T13 := hT13 _ _ ht.1 ht' htl0 htl
  have hdeck : ∀ j k y, initialDensity P.constants l t (y + rectangularLatticePoint l j k) = initialDensity P.constants l t y := fun j k y => hU.initialDensity_add_latticePoint l t hl' y j k
  have hSsh : ∀ y j k, (y + rectangularLatticePoint l j k ∈ offPunctures l ↔ y ∈ offPunctures l) := fun y j k => (hPun.isOpen_offPunctures_and_invariant.2 y j k).1
  have hbsh : ∀ y j k, cuspDepth P.constants l (y + rectangularLatticePoint l j k) = cuspDepth P.constants l y := by
    intro y j k; unfold cuspDepth; rw [((hAth.abs_re_le_abs_im_le_reduce l hl4 y).2.2 j k).2.2.1]
  have hsm : ∀ y, y ∈ offPunctures l → t * (P.constants.lengthOffset + cuspDepth P.constants l y) < 1 → IsSmoothNear (initialDensity P.constants l t) y :=
    fun y hy hb => isSmoothNear_initialDensity P hU hl' hy (by rwa [abs_of_nonneg ht.1])
  obtain ⟨hre, him, -⟩ := hAth.abs_re_le_abs_im_le_reduce l hl4 W
  have hWZ : latticeReduce l W + rectangularLatticePoint l (realLatticeIndex l W) (imagLatticeIndex W) = W := by simp [latticeReduce]
  have key : traceSecondDeriv (initialDensity P.constants l t) (latticeReduce l W) = traceSecondDeriv (initialDensity P.constants l t) W := by
    have := traceSecondDeriv_initialDensity_eq_of_periodic P hU (z := latticeReduce l W) (hdeck (realLatticeIndex l W) (imagLatticeIndex W)) (by rw [hWZ]; exact hsm W hW htb)
    rwa [hWZ] at this
  rw [← key]
  have hZS : latticeReduce l W ∈ offPunctures l := (hSsh _ _ _).1 (by rw [hWZ]; exact hW)
  have htbZ : t * (P.constants.lengthOffset + cuspDepth P.constants l (latticeReduce l W)) < 1 := by
    rw [← hbsh (latticeReduce l W) (realLatticeIndex l W) (imagLatticeIndex W), hWZ]; exact htb
  generalize latticeReduce l W = Z at hZS htbZ hre him ⊢
  rcases lt_or_ge (P.constants.terminalDepth + 1) (2 * Z.re) with c1 | c1
  · exact traceSecondDeriv_initialDensity_pos_of_re_mem_neck P hU hl' hlpos hA0 c1 (by linarith [abs_le.1 hre]) (by linarith)
  rcases lt_or_ge (2 * Z.re) (-(P.constants.terminalDepth + 1)) with c2 | c2
  · have e1 : rectangularLatticePoint l 1 0 = (l : ℂ) := by simp [rectangularLatticePoint]
    rw [traceSecondDeriv_initialDensity_eq_of_periodic P hU (hdeck 1 0) (hsm _ ((hSsh Z 1 0).2 hZS) (by rwa [hbsh])), e1]
    refine traceSecondDeriv_initialDensity_pos_of_re_mem_neck P hU hl' hlpos hA0 ?_ ?_ (by linarith) <;>
      simp only [Complex.add_re, Complex.ofReal_re] <;> linarith [abs_le.1 hre]
  by_cases hZ : 1 / 10 ≤ ‖Z‖
  · have hK : exp Z ∈ annulusAwayFromOne P.constants δ := by
      refine mem_annulusAwayFromOne_of_norm_bounds hδ1 ?_ ?_ fun h1 => ?_
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith)
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (by linarith)
      · have hne : exp Z ≠ -1 := by intro h; rw [h] at h1; norm_num at h1
        linarith [hfar Z him hZ hne]
    exact traceSecondDeriv_initialDensity_pos_of_exp_mem_annulus P hU hl' hlpos (by rw [abs_lt]; constructor <;> linarith) hK hδ hδl (T23 _ hK)
  · push Not at hZ
    exact traceSecondDeriv_initialDensity_pos_of_norm_lt_tenth P hU hAth hPun hs1 hs3 hA hlb hl' ht.1 hδ hδs hδl T23 T13 hZ hZS htbZ

end MonopoleEquations.InitialDensityTraceSecondDeriv
