import MonopoleEquations.CuspNeckDensities.BubbleSideLatticeIndex
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma latticePhaseForm_eq_of_neg_lt_logNorm (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (j : ℤ) {x : ℂ}
    (hr : |x.re - j * P.baseModulus| < 3 / 4 * P.baseModulus) (hne : exp (P.twistedCoordinate l 1 x - j * l) ≠ 1)
    (hlg : -(3 / 2 * l) < logNorm (localCoordAtOne (exp (P.twistedCoordinate l 1 x - j * l)))) :
    P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l j) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := by
  by_cases hB : OnBubbleSide P.baseModulus x
  · obtain ⟨-, hN⟩ := realLatticeIndex_eq_and_mem_latticeNeck_of_onBubbleSide h hl j hB hr hne hlg
    obtain ⟨a, b⟩ := latticePhaseForm_eq_of_mem_latticeNeck h hl hN
    rw [a, b]
  · exact latticePhaseForm_eq_of_not_onBubbleSide h hl j hB hr

lemma latticePhaseForm_eq_logDerivative_sub_of_near_latticePoint (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) {j k : ℤ} {x : ℂ}
    (hd : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 / 400) :
    P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := by
  have hl0 := two_thousand_le_baseModulus h
  obtain ⟨a, b, c⟩ := latticeReduce_eq_sub_latticePoint_of_norm_lt h (by linarith) (by linarith : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 2)
  by_cases hB : OnBubbleSide P.baseModulus x
  · unfold LengthIndependentData.latticePhaseForm; rw [if_pos hB, a, b]
  · have hN : x ∈ latticeNeck P j k := by
      refine ⟨hd, ?_⟩
      unfold OnBubbleSide at hB; rw [c] at hB; push Not at hB
      have := hB (by linarith)
      exact lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) this
    exact (latticePhaseForm_eq_of_mem_latticeNeck h hl hN).1

lemma latticeReduce_latticePoint (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 4 ≤ l) (j k : ℤ) : latticeReduce l (rectangularLatticePoint l j k) = 0 := by
  have := ((h.twoArtanhHalfProperties.abs_re_le_abs_im_le_reduce l hl 0).2.2 j k).2.2.1
  rw [zero_add] at this; rw [this]; simp [latticeReduce, realLatticeIndex, imagLatticeIndex, rectangularLatticePoint]

lemma norm_latticeReduce_lt_of_onBubbleSide (h : AdmissibilityHypotheses P) {x : ℂ} (hB : OnBubbleSide P.baseModulus x) : ‖latticeReduce P.baseModulus x‖ < 1 / 500 := by
  obtain ⟨hB1, hB2⟩ := hB
  have hl0 := two_thousand_le_baseModulus h
  have hsz := (h.twoArtanhHalfProperties.norm_localCoord_exp_bounds (latticeReduce P.baseModulus x) (by linarith)).1
  have a := thousand_le_exp_of_le (x := P.baseModulus) (by linarith)
  have b : Real.exp (-P.baseModulus) * Real.exp P.baseModulus = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-P.baseModulus)]

lemma exists_smooth_latticePhaseForm_eq_logDerivative_sub (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) :
    ∃ (E : ℝ → ℂ → ℂ) (j : ℤ), ∀ᶠ q in 𝓝 (l, x), P.baseModulus / 2 < q.1 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => E q.1 q.2) q ∧ E q.1 q.2 ≠ 0 ∧
      P.latticePhaseForm q.1 q.2 = LengthIndependentData.logDerivative (E q.1) q.2 - (j : ℂ) • fderiv ℝ (P.twistedCoordinate q.1 1) q.2 := by
  have hl0 := two_thousand_le_baseModulus h
  have hA : 0 < P.baseModulus := by linarith
  have hl010 : 10 < P.baseModulus := by linarith
  set J := realLatticeIndex P.baseModulus x
  set K := imagLatticeIndex x
  have hopen : IsOpen (offPunctures P.baseModulus) := (h.punctureEstimatesHold P.baseModulus hl010).isOpen_offPunctures_and_invariant.1
  have ev1 : ∀ᶠ q : ℝ × ℂ in 𝓝 (l, x), P.baseModulus / 2 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hl)
  rcases lt_or_ge ‖latticeReduce P.baseModulus x‖ (1 / 400) with hr | hr
  · refine ⟨fun _ => P.fibreFactorHorizontalNeg J K, J, ?_⟩
    have hd : ‖x - rectangularLatticePoint P.baseModulus J K‖ < 1 / 400 := hr
    have ev2 : ∀ᶠ q : ℝ × ℂ in 𝓝 (l, x), q.2 ∈ offPunctures P.baseModulus :=
      continuous_snd.continuousAt.eventually (hopen.mem_nhds hx)
    have ev3 : ∀ᶠ q : ℝ × ℂ in 𝓝 (l, x), ‖q.2 - rectangularLatticePoint P.baseModulus J K‖ < 1 / 400 :=
      (continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hd)
    filter_upwards [ev1, ev2, ev3] with q h1 h2 h3
    obtain ⟨c1, c2⟩ := contDiffAt_fibreFactorHorizontalNeg_and_ne_zero h J K h2 (by linarith)
    exact ⟨h1, c1.comp q contDiffAt_snd, c2, latticePhaseForm_eq_logDerivative_sub_of_near_latticePoint h h1 h3⟩
  · refine ⟨fun l y => P.fibreFactorHorizontalDeck l J y, J, ?_⟩
    have hl10 : 10 < l := by linarith
    have hne : exp (P.twistedCoordinate l 1 x - J * l) ≠ 1 := by
      intro e
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
      have hW : P.twistedCoordinate l 1 x = rectangularLatticePoint l J n := by rw [rectangularLatticePoint]; linear_combination hn
      have hBl : OnBubbleSide l (P.twistedCoordinate l 1 x) := by
        rw [hW, OnBubbleSide, latticeReduce_latticePoint h (by linarith)]; simp [localCoordAtOne, Real.exp_pos]
      have := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 hl10 x 0 0).2.2.2.2.1).1 hBl
      have := norm_latticeReduce_lt_of_onBubbleSide h this
      linarith
    have ev2 : ∀ᶠ q : ℝ × ℂ in 𝓝 (l, x), ‖q.2 - x‖ < 1 / 4000 :=
      (continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simp))
    have ev3 : ∀ᶠ q : ℝ × ℂ in 𝓝 (l, x), exp (P.twistedCoordinate q.1 1 q.2 - J * q.1) ≠ 1 :=
      (((contDiffAt_twistedCoordinate_prod h hl10 x).continuousAt.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst)).continuousAt).cexp).eventually_ne hne
    have hJ := abs_re_sub_realLatticeIndex_mul_le hA x
    filter_upwards [ev1, ev2, ev3] with q h1 h2 h3
    have h10 : 10 < q.1 := by linarith
    obtain ⟨c1, c2⟩ := contDiffAt_fibreFactorHorizontalDeck_prod_and_ne_zero h h10 J h3
    refine ⟨h1, c1, c2, ?_⟩
    have hre : |q.2.re - x.re| ≤ ‖q.2 - x‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hB : ¬ OnBubbleSide P.baseModulus q.2 := by
      intro hB
      have hs := norm_latticeReduce_lt_of_onBubbleSide h hB
      have hx2 : ‖x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus q.2) (imagLatticeIndex q.2)‖ < 2 := by
        have : x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus q.2) (imagLatticeIndex q.2) = latticeReduce P.baseModulus q.2 - (q.2 - x) := by simp [latticeReduce]
        rw [this]; linarith [norm_sub_le (latticeReduce P.baseModulus q.2) (q.2 - x)]
      have := (latticeReduce_eq_sub_latticePoint_of_norm_lt h (by linarith) hx2).2.2
      have e : latticeReduce P.baseModulus x = latticeReduce P.baseModulus q.2 - (q.2 - x) := by rw [this]; simp [latticeReduce]
      have := norm_sub_le (latticeReduce P.baseModulus q.2) (q.2 - x)
      rw [← e] at this; linarith
    refine latticePhaseForm_eq_of_not_onBubbleSide h h1 J hB ?_
    rw [abs_le] at hre hJ; rw [abs_lt]
    constructor <;> linarith

end MonopoleEquations.LatticeFibreFactor
