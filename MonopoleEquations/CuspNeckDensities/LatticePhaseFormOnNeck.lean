import MonopoleEquations.CuspNeckDensities.FibreFactorExponentialForm
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma contDiffAt_fibreFactorHorizontalDeck (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (j : ℤ) {x : ℂ} (hx : exp (P.twistedCoordinate l 1 x - j * l) ≠ 1) :
    ContDiffAt ℝ ∞ (P.fibreFactorHorizontalDeck l j) x :=
  ContDiffAt.comp (g := fun q : ℝ × ℂ => P.fibreFactorHorizontalDeck q.1 j q.2) (f := fun y : ℂ => (l, y)) x
    (contDiffAt_fibreFactorHorizontalDeck_prod_and_ne_zero h hl j hx).1 (contDiffAt_const.prodMk contDiffAt_id)

lemma latticeNeck_mem_nhds (h : AdmissibilityHypotheses P) {j k : ℤ} {y : ℂ} (hy : y ∈ latticeNeck P j k) : latticeNeck P j k ∈ 𝓝 y := by
  obtain ⟨hy1, hy2⟩ := hy
  have hc : ContinuousAt (fun y' => localCoordAtOne (exp (y' - rectangularLatticePoint P.baseModulus j k))) y := by
    have := ((h.twoArtanhHalfProperties.twoArtanhHalf_localCoord_exp (y - rectangularLatticePoint P.baseModulus j k) (by linarith)).2.1).continuousAt
    exact ContinuousAt.comp (g := fun w => localCoordAtOne (exp w)) (f := fun y' => y' - rectangularLatticePoint P.baseModulus j k) this
      ((continuous_id.sub continuous_const).continuousAt)
  have h1 : ∀ᶠ y' in 𝓝 y, ‖y' - rectangularLatticePoint P.baseModulus j k‖ < 1 / 400 :=
    (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hy1)
  have h2 : ∀ᶠ y' in 𝓝 y, Real.exp (-(2 * P.baseModulus) + P.baseModulus / 8) < ‖localCoordAtOne (exp (y' - rectangularLatticePoint P.baseModulus j k))‖ :=
    hc.norm.eventually (lt_mem_nhds hy2)
  filter_upwards [h1, h2] with y' a b using ⟨a, b⟩

lemma latticePhaseForm_eq_of_mem_latticeNeck (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) {j k : ℤ} {y : ℂ} (hy : y ∈ latticeNeck P j k) :
    P.latticePhaseForm l y = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) y - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) y ∧
      LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l j) y = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) y := by
  have hEq : P.fibreFactorHorizontalDeck l j =ᶠ[𝓝 y] P.fibreFactorHorizontalNeg j k := by
    filter_upwards [latticeNeck_mem_nhds h hy] with y' hy'
    rw [fibreFactorHorizontalDeck_eq_of_mem_latticeNeck h hl hy', fibreFactorHorizontalNeg_eq_of_mem_latticeNeck h hy']
  have hd : LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l j) y = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) y := by
    unfold LengthIndependentData.logDerivative; rw [hEq.eq_of_nhds, hEq.fderiv_eq]
  refine ⟨?_, hd⟩
  obtain ⟨a, b, -⟩ := latticeReduce_eq_sub_latticePoint_of_norm_lt h (by linarith [two_thousand_le_baseModulus h]) (by linarith [hy.1] : ‖y - rectangularLatticePoint P.baseModulus j k‖ < 2)
  unfold LengthIndependentData.latticePhaseForm
  split_ifs <;> rw [a] <;> try rw [b]
  rw [hd]

lemma logDerivative_mul_exp {F g : ℂ → ℂ} {x : ℂ} (hF : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ g x)
    (hF0 : F x ≠ 0) :
    LengthIndependentData.logDerivative (fun y => F y * exp (g y)) x = LengthIndependentData.logDerivative F x + fderiv ℝ g x := by
  unfold LengthIndependentData.logDerivative
  have hE : HasFDerivAt (fun y => exp (g y)) (exp (g x) • fderiv ℝ g x) x := hg.hasFDerivAt.cexp
  have H : HasFDerivAt (fun y => F y * exp (g y))
      (F x • (exp (g x) • fderiv ℝ g x) + exp (g x) • fderiv ℝ F x) x := hF.hasFDerivAt.mul hE
  rw [H.fderiv]
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  have := exp_ne_zero (g x)
  field_simp
  ring

lemma logDerivative_fibreFactorHorizontalDeck_eq_succ_sub (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (i : ℤ) {x : ℂ}
    (h1 : P.baseModulus / 4 < x.re - i * P.baseModulus) (h2 : x.re - i * P.baseModulus < 3 * P.baseModulus / 4) :
    LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l i) x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l (i + 1)) x - fderiv ℝ (P.twistedCoordinate l 1) x := by
  have hl10 : 10 < l := by linarith [two_thousand_le_baseModulus h]
  have hS : ∀ᶠ y in 𝓝 x, P.baseModulus / 4 < y.re - i * P.baseModulus ∧ y.re - i * P.baseModulus < 3 * P.baseModulus / 4 := by
    have c : Continuous (fun y : ℂ => y.re - i * P.baseModulus) := Complex.continuous_re.sub continuous_const
    exact (c.continuousAt.eventually (lt_mem_nhds h1)).and (c.continuousAt.eventually (gt_mem_nhds h2))
  have hEq : P.fibreFactorHorizontalDeck l i =ᶠ[𝓝 x] fun y => P.fibreFactorHorizontalDeck l (i + 1) y * exp (-(P.twistedCoordinate l 1 y - i * l)) := by
    filter_upwards [hS] with y hy using (fibreFactorHorizontalDeck_eq_succ_mul_exp h hl i y hy.1.le hy.2.le).1
  obtain ⟨-, hne, -⟩ := fibreFactorHorizontalDeck_eq_succ_mul_exp h hl i x h1.le h2.le
  have hF := (contDiffAt_fibreFactorHorizontalDeck h hl10 (i + 1) hne).differentiableAt (by simp)
  have hF0 := (contDiffAt_fibreFactorHorizontalDeck_prod_and_ne_zero h hl10 (i + 1) hne).2
  have hW := (contDiffAt_twistedCoordinate h hl10 x).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => -(P.twistedCoordinate l 1 y - i * l)) x := (hW.sub_const _).neg
  have e : LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l i) x = LengthIndependentData.logDerivative (fun y => P.fibreFactorHorizontalDeck l (i + 1) y * exp (-(P.twistedCoordinate l 1 y - i * l))) x := by
    unfold LengthIndependentData.logDerivative; rw [hEq.eq_of_nhds, hEq.fderiv_eq]
  rw [e, logDerivative_mul_exp hF hg hF0, fderiv_fun_neg, fderiv_sub_const]
  abel

lemma abs_re_sub_realLatticeIndex_mul_le {l : ℝ} (hl : 0 < l) (x : ℂ) : |x.re - realLatticeIndex l x * l| ≤ l / 2 := by
  have := abs_sub_round (x.re / l)
  unfold realLatticeIndex
  have e : x.re - (round (x.re / l) : ℝ) * l = (x.re / l - round (x.re / l)) * l := by field_simp
  rw [e, abs_mul, abs_of_pos hl]; nlinarith

lemma latticePhaseForm_eq_of_not_onBubbleSide (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (j : ℤ) {x : ℂ} (hB : ¬ OnBubbleSide P.baseModulus x)
    (hr : |x.re - j * P.baseModulus| < 3 / 4 * P.baseModulus) :
    P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l j) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := by
  have hl0 := two_thousand_le_baseModulus h
  have hA : 0 < P.baseModulus := by linarith
  have hJ := abs_re_sub_realLatticeIndex_mul_le hA x
  set J := realLatticeIndex P.baseModulus x with hJdef
  have hαA : P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l J) x - (J : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := by
    unfold LengthIndependentData.latticePhaseForm; rw [if_neg hB]
  rw [hαA]
  rw [abs_lt] at hr; rw [abs_le] at hJ
  have d1 : ((J - j : ℤ) : ℝ) < 2 := by
    push_cast; by_contra hc; push Not at hc; nlinarith
  have d2 : -2 < ((J - j : ℤ) : ℝ) := by
    push_cast; by_contra hc; push Not at hc; nlinarith
  have d1' : J - j < 2 := by exact_mod_cast d1
  have d2' : -2 < J - j := by exact_mod_cast d2
  have hc : J = j ∨ J = j + 1 ∨ J = j - 1 := by omega
  rcases hc with e | e | e
  · rw [e]
  · have hJr : (J : ℝ) = j + 1 := by exact_mod_cast e
    have := logDerivative_fibreFactorHorizontalDeck_eq_succ_sub h hl j (x := x) (by nlinarith) (by linarith)
    rw [← e] at this
    rw [this, e]; push_cast
    rw [add_smul, one_smul]; abel
  · have hJr : (J : ℝ) = j - 1 := by exact_mod_cast e
    have := logDerivative_fibreFactorHorizontalDeck_eq_succ_sub h hl (j - 1) (x := x) (by push_cast; nlinarith) (by push_cast; nlinarith)
    rw [show j - 1 + 1 = j by ring] at this
    rw [e, this]; push_cast
    rw [sub_smul, one_smul]; abel

end MonopoleEquations.LatticeFibreFactor
