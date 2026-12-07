import MonopoleEquations.CuspNeckDensities.LatticePhaseFormLogDerivative
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}
attribute [local irreducible] LengthIndependentData.twistedCoordinate

lemma isOpen_offPunctures (h : AdmissibilityHypotheses P) : IsOpen (offPunctures P.baseModulus) := (h.punctureEstimatesHold P.baseModulus (by linarith [two_thousand_le_baseModulus h])).isOpen_offPunctures_and_invariant.1

lemma contDiffOn_latticePhaseForm (h : AdmissibilityHypotheses P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) ({l | P.baseModulus / 2 < l} ×ˢ offPunctures P.baseModulus) := by
  rintro ⟨l, x⟩ ⟨hl, hx⟩
  simp only [mem_ofPred_eq] at hl
  have hl10 : 10 < l := by linarith [two_thousand_le_baseModulus h]
  obtain ⟨E, j, hev⟩ := exists_smooth_latticePhaseForm_eq_logDerivative_sub h hl hx
  obtain ⟨-, hE, hE0, -⟩ := hev.self_of_nhds
  have hp : ContDiffAt ℝ ∞ (fun p : (ℝ × ℂ) × ℂ => (p.1.1, p.2)) ((l, x), x) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hfE : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × ℂ) (y : ℂ) => E q.1 y) ((l, x), x) :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => E q.1 q.2) ((l, x), x) hE hp
  have hfW : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × ℂ) (y : ℂ) => P.twistedCoordinate q.1 1 y) ((l, x), x) :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => P.twistedCoordinate q.1 1 q.2) ((l, x), x) (contDiffAt_twistedCoordinate_prod h hl10 x) hp
  have d1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (E q.1) q.2) (l, x) :=
    ContDiffAt.fderiv (f := fun (q : ℝ × ℂ) (y : ℂ) => E q.1 y) hfE contDiffAt_snd (by simp)
  have d2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (P.twistedCoordinate q.1 1) q.2) (l, x) :=
    ContDiffAt.fderiv (f := fun (q : ℝ × ℂ) (y : ℂ) => P.twistedCoordinate q.1 1 y) hfW contDiffAt_snd (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
      LengthIndependentData.logDerivative (E q.1) q.2 - (j : ℂ) • fderiv ℝ (P.twistedCoordinate q.1 1) q.2) (l, x) := by
    unfold LengthIndependentData.logDerivative
    exact ((hE.inv hE0).smul d1).sub (d2.const_smul (j : ℂ))
  have hEq : (fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) =ᶠ[𝓝 (l, x)]
      (fun q : ℝ × ℂ => LengthIndependentData.logDerivative (E q.1) q.2 - (j : ℂ) • fderiv ℝ (P.twistedCoordinate q.1 1) q.2) :=
    hev.mono fun q hq => hq.2.2.2
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) (l, x) := h3.congr_of_eventuallyEq hEq
  exact h4.contDiffWithinAt

lemma fderiv_twistedCoordinate_add_latticePoint (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (x : ℂ) (j k : ℤ) :
    fderiv ℝ (P.twistedCoordinate l 1) (x + rectangularLatticePoint P.baseModulus j k) = fderiv ℝ (P.twistedCoordinate l 1) x := by
  rw [← fderiv_comp_add_right]
  have : (fun y => P.twistedCoordinate l 1 (y + rectangularLatticePoint P.baseModulus j k)) = fun y => P.twistedCoordinate l 1 y + rectangularLatticePoint l j k :=
    funext fun y => (h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 hl y j k).1
  rw [this, fderiv_add_const]

lemma fibreFactorHorizontalNeg_add_latticePoint (J K j k : ℤ) (y : ℂ) :
    P.fibreFactorHorizontalNeg (J + j) (K + k) (y + rectangularLatticePoint P.baseModulus j k) = P.fibreFactorHorizontalNeg J K y := by
  unfold LengthIndependentData.fibreFactorHorizontalNeg
  have : y + rectangularLatticePoint P.baseModulus j k - rectangularLatticePoint P.baseModulus (J + j) (K + k) = y - rectangularLatticePoint P.baseModulus J K := by
    simp only [rectangularLatticePoint]; push_cast; ring
  rw [this]

lemma fibreFactorHorizontalDeck_add_latticePoint (h : AdmissibilityHypotheses P) {l : ℝ} (hl : 10 < l) (J j k : ℤ) (y : ℂ) :
    P.fibreFactorHorizontalDeck l (J + j) (y + rectangularLatticePoint P.baseModulus j k) = P.fibreFactorHorizontalDeck l J y := by
  have hl0 := two_thousand_le_baseModulus h
  unfold LengthIndependentData.fibreFactorHorizontalDeck
  rw [(h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 hl y j k).1]
  have e1 : P.twistedCoordinate l 1 y + rectangularLatticePoint l j k - ((J + j : ℤ) : ℂ) * l = (P.twistedCoordinate l 1 y - J * l) + k * (2 * π * I) := by
    simp only [rectangularLatticePoint]; push_cast; ring
  have e2 : (y + rectangularLatticePoint P.baseModulus j k).re / P.baseModulus - ((J + j : ℤ) : ℝ) = y.re / P.baseModulus - J := by
    rw [Complex.add_re, latticePoint_re]; push_cast; field_simp; ring
  rw [e1, exp_add, exp_int_mul_two_pi_mul_I, mul_one, e2]

lemma logDerivative_add_of_forall_add_eq {E E' : ℂ → ℂ} (a : ℂ) (he : ∀ y, E' (y + a) = E y) (x : ℂ) :
    LengthIndependentData.logDerivative E' (x + a) = LengthIndependentData.logDerivative E x := by
  unfold LengthIndependentData.logDerivative
  rw [← fderiv_comp_add_right, he x]
  congr 2
  exact funext he

lemma latticePhaseForm_add_latticePoint (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (x : ℂ) (j k : ℤ) :
    P.latticePhaseForm l (x + rectangularLatticePoint P.baseModulus j k) = P.latticePhaseForm l x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := by
  have hl0 := two_thousand_le_baseModulus h
  have hl10 : 10 < l := by linarith
  obtain ⟨hj, hk, hred, -⟩ := (h.twoArtanhHalfProperties.abs_re_le_abs_im_le_reduce P.baseModulus (by linarith) x).2.2 j k
  have hB : OnBubbleSide P.baseModulus (x + rectangularLatticePoint P.baseModulus j k) ↔ OnBubbleSide P.baseModulus x := by unfold OnBubbleSide; rw [hred]
  unfold LengthIndependentData.latticePhaseForm
  rw [hj, hk, fderiv_twistedCoordinate_add_latticePoint h hl10]
  by_cases hb : OnBubbleSide P.baseModulus x
  · rw [if_pos (hB.2 hb), if_pos hb, logDerivative_add_of_forall_add_eq _ (fibreFactorHorizontalNeg_add_latticePoint (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) j k)]
    rw [Int.cast_add, add_smul, sub_add_eq_sub_sub]
  · rw [if_neg (fun e => hb (hB.1 e)), if_neg hb, logDerivative_add_of_forall_add_eq _ (fibreFactorHorizontalDeck_add_latticePoint h hl10 (realLatticeIndex P.baseModulus x) j k)]
    rw [Int.cast_add, add_smul, sub_add_eq_sub_sub]

lemma contDiffAt_neg_cuspDepth_div_two (h : AdmissibilityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) :
    ContDiffAt ℝ ∞ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) x :=
  contDiffAt_ofReal_comp ((h.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt ((isOpen_offPunctures h).mem_nhds hx)).neg.div_const 2)

lemma contDiffOn_phaseForm (h : AdmissibilityHypotheses P) : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P.phaseForm q.1 q.2) (univ ×ˢ offPunctures P.baseModulus) := by
  rintro ⟨τ, x⟩ ⟨-, hx⟩
  have hlτ := h.coordinateFamilySpec.contDiff_rampedModulus
  have hl : P.baseModulus / 2 < P.rampedModulus τ := by linarith [(hlτ.2 τ).1, two_thousand_le_baseModulus h]
  have hopen : IsOpen ({l : ℝ | P.baseModulus / 2 < l} ×ˢ offPunctures P.baseModulus) :=
    (isOpen_lt continuous_const continuous_id).prod (isOpen_offPunctures h)
  have hA : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) (P.rampedModulus τ, x) :=
    (contDiffOn_latticePhaseForm h).contDiffAt (hopen.mem_nhds ⟨hl, hx⟩)
  have hA' : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.latticePhaseForm (P.rampedModulus q.1) q.2) (τ, x) :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) (τ, x) hA
      ((hlτ.1.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ))) x :=
    (contDiffAt_neg_cuspDepth_div_two h hx).fderiv_right (by simp)
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => smoothStep q.1) (τ, x) :=
    Real.smoothTransition.contDiff.contDiffAt.comp _ contDiffAt_fst
  have c1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (1 - smoothStep q.1)) (τ, x) := contDiffAt_const.sub hs
  have c2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) q.2) (τ, x) :=
    hg'.comp (τ, x) contDiffAt_snd
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P.phaseForm q.1 q.2) (τ, x) := by
    unfold LengthIndependentData.phaseForm
    exact (c1.smul hA').add (hs.smul c2)
  exact h5.contDiffWithinAt

end MonopoleEquations.LatticeFibreFactor
