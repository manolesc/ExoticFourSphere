import MonopoleEquations.CuspNeckDensities.LatticeTransplantBubbleSide
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma ten_lt_baseModulus {P : LengthIndependentData} (h : P.IsAdmissible) : 10 < P.baseModulus := by linarith [le_baseModulus_of_isAdmissible h]

theorem twistedCoordinate_lattice_equivariant [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ l a, 10 < l → ∀ x j k, P.twistedCoordinate l a (x + rectangularLatticePoint P.baseModulus j k) = P.twistedCoordinate l a x + rectangularLatticePoint l j k ∧
      realLatticeIndex l (P.twistedCoordinate l a x) = realLatticeIndex P.baseModulus x ∧ imagLatticeIndex (P.twistedCoordinate l a x) = imagLatticeIndex x ∧ latticeReduce l (P.twistedCoordinate l a x) = P.twistedCoordinate l a (latticeReduce P.baseModulus x) ∧
      (OnBubbleSide l (P.twistedCoordinate l a x) ↔ OnBubbleSide P.baseModulus x) ∧ (P.twistedCoordinate l a x ∈ offPunctures l ↔ x ∈ offPunctures P.baseModulus) ∧
      (‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 ↔ ‖P.twistedCoordinate l a x - rectangularLatticePoint l j k‖ < 1) := by
  intro l a hl x j k
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have h0 := ten_lt_baseModulus h
  have hW : ∀ y, P.twistedCoordinate l a y = latticeTransplant l (scaledBubbleTwist P.twists.radialTwist l a) (P.modulusChange P.baseModulus l y) := fun _ => rfl
  have hi := hN.map_latticeIndex P.baseModulus l h0 hl x
  simp only [hW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN.map_add_latticePoint P.baseModulus l h0 hl, latticeTransplant_add_latticePoint P.twists hl]
  · rw [(latticeIndex_latticeTransplant P.twists hl a _).1, hi.1]
  · rw [(latticeIndex_latticeTransplant P.twists hl a _).2, hi.2.1]
  · rw [latticeReduce_latticeTransplant P.twists hl, hi.2.2.1]
  · rw [onBubbleSide_latticeTransplant_iff P.twists hl, hi.2.2.2.1]
  · rw [latticeTransplant_scaledBubbleTwist_mem_offPunctures_iff P.twists hl, hi.2.2.2.2]
  · rw [(hN.map_near_latticePoint P.baseModulus l h0 hl x j k).1, norm_sub_latticePoint_lt_one_iff_latticeTransplant P.twists hl a]

lemma latticeTransplant_id [Fact TwoArtanhHalfProperties] (l : ℝ) (z : ℂ) : latticeTransplant l id z = z := by
  unfold latticeTransplant; split_ifs with h
  · rw [id, twoArtanhHalf_localCoordAtOne_exp (by linarith)]; rw [latticeReduce]; ring
  · rfl

theorem twistedCoordinate_baseModulus_zero_apply [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] (P : LengthIndependentData) (h : P.IsAdmissible) : ∀ x, P.twistedCoordinate P.baseModulus 0 x = x := by
  intro x
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have h0 := ten_lt_baseModulus h
  show latticeTransplant P.baseModulus (scaledBubbleTwist P.twists.radialTwist P.baseModulus 0) (P.modulusChange P.baseModulus P.baseModulus x) = x
  rw [(hN.modulusChange_comp _ _ _ h0 h0 h0 x).2]
  have : scaledBubbleTwist P.twists.radialTwist P.baseModulus 0 = id := funext (scaledBubbleTwist_zero P.twists P.baseModulus)
  rw [this, latticeTransplant_id]

lemma rampedModulus_eq_baseModulus_of_nonneg {P : LengthIndependentData} (h : P.IsAdmissible) {τ : ℝ} (hτ : 0 ≤ τ) : P.rampedModulus τ = P.baseModulus := by
  rw [LengthIndependentData.rampedModulus, h.isSmoothPositivePart.eq_zero_of_le_neg_one _ (by linarith), Real.exp_zero, mul_one]

lemma smoothStep_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : smoothStep s = 0 := Real.smoothTransition.zero_of_nonpos hs
lemma smoothStep_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : smoothStep s = 1 := Real.smoothTransition.one_of_one_le hs

theorem shearedCoordinate_eq_add_angularTwist_of_three_le [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ τ, 3 ≤ τ → ∀ x, P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x = x + (P.baseModulus / 2 * P.twists.angularTwist x.im : ℝ) := by
  intro τ hτ x
  rw [rampedModulus_eq_baseModulus_of_nonneg h (by linarith), smoothStep_eq_one_of_one_le (by linarith)]
  simp only [LengthIndependentData.shearedCoordinate, Function.comp, horizontalShear, sub_self, twistedCoordinate_baseModulus_zero_apply P h, one_mul]

lemma collarStretch_zero_apply (P : LengthIndependentData) (B : ℝ) (z : ℂ) : P.collarStretch 0 B z = z := by
  simp [LengthIndependentData.collarStretch, periodicCollarStretch, Complex.re_add_im]

lemma shearedCoordinate_zero (P : LengthIndependentData) (l : ℝ) (x : ℂ) : P.shearedCoordinate l 0 x = P.twistedCoordinate l 1 x := by
  simp [LengthIndependentData.shearedCoordinate, horizontalShear]

lemma rotationAngle_eq_zero_of_le_five {τ : ℝ} (hτ : τ ≤ 5) : LengthIndependentData.rotationAngle τ = 0 := by
  rw [LengthIndependentData.rotationAngle, smoothStep_eq_zero_of_nonpos (by linarith : τ - 5 ≤ 0), mul_zero]

lemma complexCoordinate_eq_deformedCoordinate_of_le_five (P : LengthIndependentData) {τ B : ℝ} (hτ : τ ≤ 5) (x : ℂ) : P.complexCoordinate τ B x = P.deformedCoordinate τ B x := by
  simp [LengthIndependentData.complexCoordinate, rotationAngle_eq_zero_of_le_five hτ]

theorem complexCoordinate_eq_of_baseBound_sub_one_lt (P : LengthIndependentData) (h : P.IsAdmissible) : ∀ τ B, P.baseBound - 1 < B → ∀ x, (τ ≤ 2 → P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) 1 x) ∧
    (0 ≤ τ → P.deformedCoordinate τ B x = P.deformedCoordinateAtBaseModulus τ B x) ∧ (τ ≤ 5 → P.complexCoordinate τ B x = P.deformedCoordinate τ B x) := by
  intro τ B _ x
  refine ⟨fun hτ => ?_, fun hτ => ?_, fun hτ => complexCoordinate_eq_deformedCoordinate_of_le_five P hτ x⟩
  · rw [complexCoordinate_eq_deformedCoordinate_of_le_five P (by linarith)]
    simp only [LengthIndependentData.deformedCoordinate, Function.comp, smoothStep_eq_zero_of_nonpos (by linarith : τ - 4 ≤ 0), smoothStep_eq_zero_of_nonpos (by linarith : τ - 2 ≤ 0), collarStretch_zero_apply, shearedCoordinate_zero]
  · simp only [LengthIndependentData.deformedCoordinate, LengthIndependentData.deformedCoordinateAtBaseModulus, rampedModulus_eq_baseModulus_of_nonneg h hτ]

end MonopoleEquations.LatticeTransplantCoordinates
