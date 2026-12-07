import MonopoleEquations.CuspNeckDensities.SmoothDiffeoFamilyTwistedCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma basePuncture_mem_Ioc [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) : 0 < P.basePuncture ∧ P.basePuncture ≤ 1 := by
  have h0 := ten_lt_baseModulus h
  have := ((Fact.out : PunctureEstimatesHold) P.baseModulus h0).puncturePos_bounds; have := exp_neg_two_mul_le_of_ten_lt h0
  exact ⟨by simp only [LengthIndependentData.basePuncture]; nlinarith [Real.exp_pos (-(2 * P.baseModulus))], by simp only [LengthIndependentData.basePuncture]; linarith⟩

lemma contDiff_quasiPeriodicStep_and_add_int_mul [Fact CollarStretchFamilyProperties] [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) : ContDiff ℝ ∞ (quasiPeriodicStep P.basePuncture P.halfBaseModulus) ∧
    ∀ u, ∀ j : ℤ, quasiPeriodicStep P.basePuncture P.halfBaseModulus (u + j * P.halfBaseModulus) = quasiPeriodicStep P.basePuncture P.halfBaseModulus u + j := by
  obtain ⟨_, _, _, hs, hp, _⟩ := (Fact.out : CollarStretchFamilyProperties) P.basePuncture P.halfBaseModulus P.sliceParam (basePuncture_mem_Ioc P h).1 (basePuncture_mem_Ioc P h).2
    (by simp only [LengthIndependentData.halfBaseModulus]; linarith [le_baseModulus_of_isAdmissible h]) (by linarith [h.one_le_neckShift])
  exact ⟨hs, fun u => (hp u).1⟩

lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

lemma angularTwist_add_int_mul_two_pi (t : TwistFunctions) (θ : ℝ) (k : ℤ) : t.angularTwist (θ + 2 * π * k) = t.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := t.angularTwist_add_two_pi (θ + 2 * π * (n : ℤ))
    push_cast at this ih ⊢
    rw [show θ + 2 * π * ((n : ℝ) + 1) = θ + 2 * π * n + 2 * π by ring, this, ih]; ring
  | pred n ih =>
    have := t.angularTwist_add_two_pi (θ + 2 * π * ((-(n : ℤ) - 1 : ℤ) : ℝ))
    push_cast at this ih ⊢
    rw [show θ + 2 * π * (-(n : ℝ) - 1) + 2 * π = θ + 2 * π * (-(n : ℝ)) by ring, ih] at this
    linarith

lemma horizontalShear_add_latticePoint (t : TwistFunctions) (a L : ℝ) (w : ℂ) (j k : ℤ) :
    horizontalShear t.angularTwist a (w + rectangularLatticePoint L j k) = horizontalShear t.angularTwist a w + rectangularLatticePoint L j k + ((a * k : ℝ) : ℂ) := by
  have him : (w + rectangularLatticePoint L j k).im = w.im + 2 * π * k := by simp [rectangularLatticePoint]; ring
  simp only [horizontalShear, him, angularTwist_add_int_mul_two_pi]; push_cast; ring

lemma periodicCollarStretch_add_int_mul {s0 P0 s b B u : ℝ} (hP : P0 ≠ 0) (m : ℤ) :
    periodicCollarStretch s0 P0 s b B (u + m * P0) = periodicCollarStretch s0 P0 s b B u + m * (P0 + b * B) := by
  have h1 : round ((u + m * P0) / P0) = round (u / P0) + m := by
    rw [add_div, mul_div_cancel_right₀ _ hP, round_add_intCast]
  have h2 : centeredRemainder P0 (u + m * P0) = centeredRemainder P0 u := by simp only [centeredRemainder, h1]; push_cast; ring
  simp only [periodicCollarStretch, h1, h2]; push_cast; ring

section
variable [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact SmoothDiffeoFamilyOfRealCoord] [Fact CollarStretchFamilyProperties] [Fact PunctureEstimatesHold]

theorem isSmoothDiffeoFamily_coordinates (P : LengthIndependentData) (h : P.IsAdmissible) : IsSmoothDiffeoFamily P.admissibleParams (fun p => P.deformedCoordinate p.1 p.2) ∧ IsSmoothDiffeoFamily P.admissibleParams (fun p => P.deformedCoordinateAtBaseModulus p.1 p.2) ∧
    IsSmoothDiffeoFamily P.admissibleParams fun p => P.complexCoordinate p.1 p.2 := by
  have h0 := ten_lt_baseModulus h
  have hl := rampedModulus_spec P h
  have hst := contDiff_smoothStep
  have hXi : IsSmoothDiffeoFamily P.admissibleParams (fun p : ℝ × ℝ => P.collarStretch (smoothStep (p.1 - 4)) p.2) := by
    have := isSmoothDiffeoFamily_comp_contDiffOn h.isSmoothDiffeoFamily_collarStretch.1 P.admissibleParams (fun p : ℝ × ℝ => (p.1 - 4, p.2)) (ContDiff.contDiffOn (by fun_prop))
      (fun p hp => hp)
    exact isSmoothDiffeoFamily_of_re _ this
  have hW : IsSmoothDiffeoFamily P.admissibleParams (fun p : ℝ × ℝ => P.shearedCoordinate (P.rampedModulus p.1) (smoothStep (p.1 - 2))) := by
    have := hl.1
    exact isSmoothDiffeoFamily_comp_contDiffOn (isSmoothDiffeoFamily_shearedCoordinate P h) P.admissibleParams (fun p : ℝ × ℝ => (P.rampedModulus p.1, smoothStep (p.1 - 2))) (ContDiff.contDiffOn (by fun_prop))
      (fun p _ => by show 10 < P.rampedModulus p.1; linarith [(hl.2 p.1).1])
  have hW0 : IsSmoothDiffeoFamily P.admissibleParams (fun p : ℝ × ℝ => P.shearedCoordinate P.baseModulus (smoothStep (p.1 - 2))) :=
    isSmoothDiffeoFamily_comp_contDiffOn (isSmoothDiffeoFamily_shearedCoordinate P h) P.admissibleParams (fun p : ℝ × ℝ => (P.baseModulus, smoothStep (p.1 - 2))) (ContDiff.contDiffOn (by fun_prop))
      (fun p _ => h0)
  have hS : IsSmoothDiffeoFamily P.admissibleParams (fun p (z : ℂ) => z + ((LengthIndependentData.rotationAngle p.1 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus z.re) : ℝ) : ℂ) * I) := by
    have hs := (contDiff_quasiPeriodicStep_and_add_int_mul P h).1
    exact (isSmoothDiffeoFamily_add_of_contDiffOn (W := P.admissibleParams) (fun p : ℝ × ℝ => fun u => LengthIndependentData.rotationAngle p.1 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus u))
      (ContDiff.contDiffOn (by simp only [LengthIndependentData.rotationAngle]; fun_prop))).2
  refine ⟨isSmoothDiffeoFamily_comp hW hXi, isSmoothDiffeoFamily_comp hW0 hXi, ?_⟩
  have e : (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) = fun p => P.collarStretch (smoothStep (p.1 - 4)) p.2 ∘
      ((fun z : ℂ => z + ((LengthIndependentData.rotationAngle p.1 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus z.re) : ℝ) : ℂ) * I) ∘ P.shearedCoordinate (P.rampedModulus p.1) (smoothStep (p.1 - 2))) := by
    funext p x
    apply Complex.ext <;> simp [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, LengthIndependentData.collarStretch]
  rw [e]; exact isSmoothDiffeoFamily_comp (isSmoothDiffeoFamily_comp hW hS) hXi

lemma shearedCoordinate_add_latticePoint (P : LengthIndependentData) (h : P.IsAdmissible) {L σ : ℝ} (hL : 10 < L) (x : ℂ) (j k : ℤ) :
    P.shearedCoordinate L σ (x + rectangularLatticePoint P.baseModulus j k) = P.shearedCoordinate L σ x + rectangularLatticePoint L j k + ((σ * L / 2 * k : ℝ) : ℂ) := by
  show horizontalShear P.twists.angularTwist (σ * L / 2) (P.twistedCoordinate L (1 - σ) (x + rectangularLatticePoint P.baseModulus j k)) =
    horizontalShear P.twists.angularTwist (σ * L / 2) (P.twistedCoordinate L (1 - σ) x) + _ + _
  rw [(twistedCoordinate_lattice_equivariant P h L (1 - σ) hL x j k).1, horizontalShear_add_latticePoint]

end
end MonopoleEquations.LatticeTransplantCoordinates
