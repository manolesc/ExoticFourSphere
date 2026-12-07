import MonopoleEquations.CuspNeckDensities.LatticeFibreFactorHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma latticeReduce_eq_sub_latticePoint_of_norm_lt (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 4 ≤ l) {z : ℂ} {j k : ℤ} (hz : ‖z - rectangularLatticePoint l j k‖ < 2) :
    realLatticeIndex l z = j ∧ imagLatticeIndex z = k ∧ latticeReduce l z = z - rectangularLatticePoint l j k := by
  obtain ⟨a, b⟩ := ((h.twoArtanhHalfProperties.abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.2 hz
  exact ⟨a, b, by simp [latticeReduce, a, b]⟩

lemma sub_latticePoint_ne_puncturePos_of_mem_offPunctures (h : AdmissibilityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) {j k : ℤ} (hz : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 2) :
    x - rectangularLatticePoint P.baseModulus j k ≠ puncturePos P.baseModulus ∧ x - rectangularLatticePoint P.baseModulus j k ≠ -puncturePos P.baseModulus := by
  have := (latticeReduce_eq_sub_latticePoint_of_norm_lt h (by linarith [two_thousand_le_baseModulus h]) hz).2.2
  rw [← this]; exact hx

lemma contDiffAt_twistedCoordinate_prod (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (x : ℂ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.twistedCoordinate q.1 1 q.2) (l, x) := by
  obtain ⟨g, hd⟩ := h.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
  have ho : IsOpen ({p : ℝ × ℝ | 10 < p.1} ×ˢ (univ : Set ℂ)) :=
    (isOpen_lt continuous_const continuous_fst).prod isOpen_univ
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => P.twistedCoordinate q.1.1 q.1.2 q.2) ((l, 1), x) :=
    hd.contDiffOn_map.contDiffAt (ho.mem_nhds ⟨hl, mem_univ _⟩)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (((q.1, (1 : ℝ)), q.2) : (ℝ × ℝ) × ℂ)) (l, x) :=
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  exact h1.comp (l, x) h2

lemma contDiffAt_twistedCoordinate (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (x : ℂ) : ContDiffAt ℝ ∞ (P.twistedCoordinate l 1) x := by
  have := (contDiffAt_twistedCoordinate_prod h hl x).comp x ((contDiffAt_const (c := l)).prodMk contDiffAt_id)
  exact this

lemma rampedDepthCorrection_horizontalDeck (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalDeck w = -smoothRamp a (2 * logNorm w) / 2 := by simp [rampedDepthCorrection, endDepth, isVertical]
lemma rampedDepthCorrection_horizontalNeg (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalNeg w = -smoothRamp a (2 * logNorm w) / 2 := by simp [rampedDepthCorrection, endDepth, isVertical]

lemma contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) := by
  unfold smoothRamp
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma smoothRamp_eq_zero_of_le {a s : ℝ} (hs : s ≤ a) : smoothRamp a s = 0 := by
  show s * Real.smoothTransition (s - a) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma smoothRamp_eq_self_of_le {a s : ℝ} (hs : a + 1 ≤ s) : smoothRamp a s = s := by
  show s * Real.smoothTransition (s - a) = s
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma contDiffAt_exp_neg_smoothRamp_logNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {w : E → ℂ} {q : E}
    (hw : ContDiffAt ℝ ∞ w q) (h0 : w q ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => ((Real.exp (-smoothRamp a (2 * logNorm (w y)) / 2) : ℝ) : ℂ)) q := by
  apply contDiffAt_ofReal_comp
  apply Real.contDiff_exp.contDiffAt.comp
  apply ContDiffAt.div_const
  apply ContDiffAt.neg
  exact (contDiff_smoothRamp a).contDiffAt.comp q (contDiffAt_const.mul ((contDiffAt_logNorm h0).comp q hw))

lemma fibreFactorHorizontalDeck_eq (l : ℝ) (j : ℤ) (x : ℂ) : P.fibreFactorHorizontalDeck l j x =
    ((Real.exp (-smoothRamp P.constants.initialDepth (2 * logNorm (exp (P.twistedCoordinate l 1 x - j * l))) / 2) : ℝ) : ℂ) *
      exp (-π * P.twists.areaTwist (x.re / P.baseModulus - j) * I) * (unitVector (cutoffOneSubAtThreePoints (exp (P.twistedCoordinate l 1 x - j * l))))⁻¹ := by
  simp only [LengthIndependentData.fibreFactorHorizontalDeck, rampedDepthCorrection_horizontalDeck]

lemma contDiffAt_fibreFactorHorizontalDeck_prod_and_ne_zero (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (j : ℤ) {x : ℂ} (hx : exp (P.twistedCoordinate l 1 x - j * l) ≠ 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.fibreFactorHorizontalDeck q.1 j q.2) (l, x) ∧ P.fibreFactorHorizontalDeck l j x ≠ 0 := by
  have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.twistedCoordinate q.1 1 q.2 - j * q.1) (l, x) :=
    (contDiffAt_twistedCoordinate_prod h hl x).sub (contDiffAt_const.mul (contDiffAt_ofReal_comp contDiffAt_fst))
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => exp (P.twistedCoordinate q.1 1 q.2 - j * q.1)) (l, x) := hF.cexp
  have hw0 : exp (P.twistedCoordinate l 1 x - j * l) ≠ 0 := exp_ne_zero _
  have hpp := MonopoleEquations.CutoffProfile.cutoffOneSub_ne_zero _ hw0 hx
  have h1 := contDiffAt_exp_neg_smoothRamp_logNorm P.constants.initialDepth hw hw0
  have hre : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2.re / P.baseModulus - j) (l, x) :=
    ((Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).div_const _).sub contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => exp (-π * P.twists.areaTwist (q.2.re / P.baseModulus - j) * I)) (l, x) :=
    ((contDiffAt_const.mul (contDiffAt_ofReal_comp (P.twists.contDiff_areaTwist.contDiffAt.comp _ hre))).mul contDiffAt_const).cexp
  have h3a : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => cutoffOneSubAtThreePoints (exp (P.twistedCoordinate q.1 1 q.2 - j * q.1))) (l, x) :=
    ContDiffAt.comp (g := cutoffOneSubAtThreePoints) (l, x) (MonopoleEquations.CutoffProfile.contDiffAt_cutoffOneSub _ hw0) hw
  have h3b : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => unitVector (cutoffOneSubAtThreePoints (exp (P.twistedCoordinate q.1 1 q.2 - j * q.1)))) (l, x) :=
    ContDiffAt.comp (g := unitVector) (l, x) (contDiffAt_unitVector hpp) h3a
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (unitVector (cutoffOneSubAtThreePoints (exp (P.twistedCoordinate q.1 1 q.2 - j * q.1))))⁻¹) (l, x) :=
    h3b.inv (unitVector_ne_zero hpp)
  constructor
  · have := (h1.mul h2).mul h3
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [fibreFactorHorizontalDeck_eq]
  · rw [fibreFactorHorizontalDeck_eq]
    refine mul_ne_zero (mul_ne_zero ?_ (exp_ne_zero _)) (inv_ne_zero (unitVector_ne_zero hpp))
    exact_mod_cast (Real.exp_pos _).ne'

lemma contDiffAt_twistCoordOfLog (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) {W : ℂ} (hW : ‖W‖ < 2) (hW' : W ≠ -puncturePos l) :
    ContDiffAt ℝ ∞ (twistCoordOfLog l) W :=
  (((h.punctureEstimatesHold l hl).analyticAt_twistCoordOfLog W hW hW').1.contDiffAt).restrict_scalars ℝ

lemma fibreFactorHorizontalNeg_eq (j k : ℤ) (x : ℂ) : P.fibreFactorHorizontalNeg j k x =
    ((Real.exp (-smoothRamp P.constants.initialDepth (2 * logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) / 2) : ℝ) : ℂ) *
      conj (unitVector (cutoffOneSubAtThreePoints (conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)))⁻¹)) *
      exp ((P.twists.radialTwist (logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) / 2 : ℝ) * I) := by
  simp only [LengthIndependentData.fibreFactorHorizontalNeg, rampedDepthCorrection_horizontalNeg]

lemma contDiffAt_fibreFactorHorizontalNeg_and_ne_zero (h : AdmissibilityHypotheses P) (j k : ℤ) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hd : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 2) :
    ContDiffAt ℝ ∞ (P.fibreFactorHorizontalNeg j k) x ∧ P.fibreFactorHorizontalNeg j k x ≠ 0 := by
  have hl : 10 < P.baseModulus := by linarith [two_thousand_le_baseModulus h]
  obtain ⟨hp, hm⟩ := sub_latticePoint_ne_puncturePos_of_mem_offPunctures h hx hd
  have ana := (h.punctureEstimatesHold P.baseModulus hl).analyticAt_twistCoordOfLog _ hd hm
  have hv0 : twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k) ≠ 0 := fun e => hp (ana.2.2.2.1.1 e)
  have hv1 := ana.2.2.1
  have hs : ContDiffAt ℝ ∞ (fun y : ℂ => y - rectangularLatticePoint P.baseModulus j k) x := contDiffAt_id.sub contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun y => twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) x :=
    ContDiffAt.comp (g := twistCoordOfLog P.baseModulus) (f := fun y : ℂ => y - rectangularLatticePoint P.baseModulus j k) x (contDiffAt_twistCoordOfLog h hl hd hm) hs
  have hc : ContDiffAt ℝ ∞ (fun y => conj (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k))) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x hv
  have hc0 : conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) ≠ 0 := by simpa using hv0
  have hu0 : (conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)))⁻¹ ≠ 0 := inv_ne_zero hc0
  have hu1 : (conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)))⁻¹ ≠ 1 := by
    intro e; apply hv1
    have : conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) = 1 := by rw [← inv_inv (conj _), e, inv_one]
    simpa using congrArg conj this
  have hpp := MonopoleEquations.CutoffProfile.cutoffOneSub_ne_zero _ hu0 hu1
  have h1 := contDiffAt_exp_neg_smoothRamp_logNorm P.constants.initialDepth hv hv0
  have h2a : ContDiffAt ℝ ∞ (fun y => cutoffOneSubAtThreePoints (conj (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)))⁻¹) x :=
    ContDiffAt.comp (g := cutoffOneSubAtThreePoints) x (MonopoleEquations.CutoffProfile.contDiffAt_cutoffOneSub _ hu0) (hc.inv hc0)
  have h2b : ContDiffAt ℝ ∞ (fun y => unitVector (cutoffOneSubAtThreePoints (conj (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)))⁻¹)) x :=
    ContDiffAt.comp (g := unitVector) x (contDiffAt_unitVector hpp) h2a
  have h2 : ContDiffAt ℝ ∞ (fun y => conj (unitVector (cutoffOneSubAtThreePoints (conj (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)))⁻¹))) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x h2b
  have h3 : ContDiffAt ℝ ∞ (fun y => exp ((P.twists.radialTwist (logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k))) / 2 : ℝ) * I)) x :=
    ((contDiffAt_ofReal_comp (((P.twists.contDiff_radialTwist.contDiffAt.comp x ((contDiffAt_logNorm hv0).comp x hv))).div_const _)).mul
      contDiffAt_const).cexp
  constructor
  · have := (h1.mul h2).mul h3
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [fibreFactorHorizontalNeg_eq]
  · rw [fibreFactorHorizontalNeg_eq]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (exp_ne_zero _)
    · exact_mod_cast (Real.exp_pos _).ne'
    · simpa using unitVector_ne_zero hpp

end MonopoleEquations.LatticeFibreFactor
