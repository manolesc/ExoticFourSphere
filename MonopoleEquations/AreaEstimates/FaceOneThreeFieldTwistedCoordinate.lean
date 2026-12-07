import MonopoleEquations.AreaEstimates.FaceOneThreeFieldModulusChange
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceOneThreeField
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem lengthFamily_baseData_zero {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) :
    ((P.lengthFamily g).baseData 0).coord = P.twistedCoordinate g.depth 1 ∘ P.modulusChange g.depth P.baseModulus ∧
    ((P.lengthFamily g).baseData 0).logDensity = (fun y => initialDensity P.constants g.depth (scaleParameter P.constants g.depth) (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus y))) ∧
    ((P.lengthFamily g).baseData 0).phaseDifferential = fun y => (P.latticePhaseForm g.depth (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) := by
  have ht := (par.rampTime_spec 0).1 le_rfl
  have hlτ := (par.rampTime_spec 0).2.2.2.2
  obtain ⟨-, -, -, hd1, -, -⟩ := par.scaleParameter_spec
  have hB : P.interpolatedBound g.depth 0 = P.baseBound := (par.collarLength_spec 0).2.2.2.1 (by unfold LengthIndependentData.totalDepth; linarith)
  have hτ : P.shiftedDepth g.depth 0 ≤ -2 := by rw [ht]; linarith
  have s1 : smoothStep (P.shiftedDepth g.depth 0 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have s0 : smoothStep (P.shiftedDepth g.depth 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp]
    rw [hB, (hT.standardHypotheses.coordinateFamilySpec.complexCoordinate_eq_of_small_time _ _ (by linarith) _).1 (by linarith), hlτ]
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp, LengthIndependentData.density]
    rw [s1, hlτ]; ring
  · funext y
    simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, LengthIndependentData.phaseForm]
    rw [s0, hlτ]; simp

theorem contDiff_twistedCoordinate {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) : ContDiff ℝ ∞ (P.twistedCoordinate g.depth 1) := by
  obtain ⟨hL, -⟩ := depth_baseModulus_bounds hT par
  obtain ⟨g', hd⟩ := hT.standardHypotheses.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
  have hopen : IsOpen ({p : ℝ × ℝ | 10 < p.1} ×ˢ (univ : Set ℂ)) :=
    (isOpen_lt continuous_const continuous_fst).prod isOpen_univ
  rw [contDiff_iff_contDiffAt]; intro x
  have h1 : (((g.depth, 1) : ℝ × ℝ), x) ∈ ({p : ℝ × ℝ | 10 < p.1} ×ˢ (univ : Set ℂ)) := ⟨hL, mem_univ x⟩
  have := hd.contDiffOn_map.contDiffAt (hopen.mem_nhds h1)
  exact this.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem twistCoordOfLog_neg_puncturePos (l : ℝ) (p : LengthIndependentData.PunctureCoordSpec l) : twistCoordOfLog l (-(puncturePos l : ℂ)) = 0 := by
  unfold twistCoordOfLog twistCoordinate
  rw [p.localCoordAtOne_exp_puncturePos.2]
  have hab : ((Real.exp (2 * l) : ℝ) : ℂ) * ((Real.exp (-(2 * l)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have : 2 * (((Real.exp (2 * l) : ℝ) : ℂ) * -((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)) + 1 = 0 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]; linear_combination (-1 : ℂ) * hab
  rw [this, div_zero]

theorem eq_faceOneThreeField_twistCoordOfLog {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (dict : P.CoordinateCorrespondence g) (y : ℂ) :
    (Real.exp (rampedDepthCorrection P.constants.initialDepth .horizontalNeg (g.twistedBaseCoord y)) : ℝ) * conj (unitVector (cutoffOneSubAtThreePoints (g.normalizedBaseCoord y)⁻¹)) *
      exp ((g.twists.radialTwist (logNorm (g.normalizedBaseCoord y)) / 2 : ℝ) * I) = faceOneThreeField P (twistCoordOfLog g.depth y) := by
  have hw3 : logNorm (g.twistedBaseCoord y) = logNorm (twistCoordOfLog g.depth y) := by
    rw [← logNorm_conj, (dict.normalizedBaseCoord_eq y).2]
    unfold LengthIndependentData.radialTwistMap logNorm
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold faceOneThreeField
  rw [rampedDepthCorrection_horizontalNeg, rampedDepthCorrection_horizontalNeg, hw3, (dict.normalizedBaseCoord_eq y).1, logNorm_conj, hT.twists_eq]

theorem modulusChange_sub_torusLattice {P : LengthIndependentData} {g : GluingData} (hT : P.GluingHypotheses g) (par : P.PathParameterBounds g.depth) (dict : P.CoordinateCorrespondence g) (hpun : PunctureEstimatesHold)
    (j k : ℤ) (y : ℂ) (hyZ : y ∈ g.cuspComplement) (hy : ‖y - g.torusLattice j k‖ < 1) :
    P.modulusChange g.depth P.baseModulus y = P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k) + rectangularLatticePoint P.baseModulus j k ∧
    ‖P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)‖ < 1 ∧
    P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus y) = P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) + g.torusLattice j k ∧
    ‖P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))‖ < 1 ∧
    P.modulusChange g.depth P.baseModulus y ∈ offPunctures P.baseModulus ∧ P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) ∈ offPunctures g.depth ∧
    y - g.torusLattice j k ∈ offPunctures g.depth ∧
    twistCoordOfLog g.depth (P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k))) = conj (g.twistedBaseCoord (y - g.torusLattice j k)) := by
  obtain ⟨hL, hl0, -⟩ := depth_baseModulus_bounds hT par
  have hlat := (dict.modulusChange_add_lattice j k).1
  have e1 : P.modulusChange g.depth P.baseModulus y = P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k) + rectangularLatticePoint P.baseModulus j k := by
    have := (dict.modulusChange_add_lattice j k).2 (y - g.torusLattice j k); rwa [sub_add_cancel] at this
  have n1 := (modulusChange_eq_twoArtanhHalf_of_norm_lt_one hT par _ hy).1
  have dW := hT.standardHypotheses.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint g.depth 1 hL (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) j k
  have d0 := hT.standardHypotheses.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint g.depth 1 hL (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) 0 0
  simp only [latticePoint_zero_zero, sub_zero] at d0
  have hNy : P.modulusChange g.depth P.baseModulus y ∈ offPunctures P.baseModulus := ((dict.mem_cuspComplement_iff y).1.1 hyZ).1
  have hNy' : P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k) ∈ offPunctures P.baseModulus := by
    have := ((hpun P.baseModulus hl0).isOpen_offPunctures_and_invariant.2 (P.modulusChange g.depth P.baseModulus (y - g.torusLattice j k)) j k).1
    rw [← e1] at this; exact this.1 hNy
  refine ⟨e1, n1, ?_, d0.2.2.2.2.2.2.1 n1, hNy, d0.2.2.2.2.2.1.2 hNy',
    (hT.standardHypotheses.modulusChangeSpec.map_latticeIndex g.depth P.baseModulus hL hl0 _).2.2.2.2.1 hNy', ?_⟩
  · rw [e1, dW.1, hlat]
  · rw [(hT.standardHypotheses.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate g.depth 1 hL _).1 n1, dict.contDiff_modulusChange.2.2.1, (dict.normalizedBaseCoord_eq _).2]

end MonopoleEquations.FaceOneThreeField
