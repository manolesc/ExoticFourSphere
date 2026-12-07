import MonopoleEquations.CuspNeckDensities.CuspDensityHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma ten_lt_baseModulus (h : DensityHypotheses P) : 10 < P.baseModulus := by linarith [le_baseModulus h]

lemma isOpen_offPunctures (h : DensityHypotheses P) : IsOpen (offPunctures P.baseModulus) := (h.punctureEstimatesHold P.baseModulus (ten_lt_baseModulus h)).isOpen_offPunctures_and_invariant.1

theorem isOpen_setOf_baseBound_lt_and_mem_densityDomain (h : DensityHypotheses P) : IsOpen {q : (ℝ × ℝ × ℝ) × ℂ | P.baseBound - 1 < q.1.2.2 ∧
    |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} := by
  have hc : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℂ => |q.1.1| * (P.constants.lengthOffset + P.cuspDepthOfData q.2))
      (Prod.snd ⁻¹' offPunctures P.baseModulus) := by
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_const.add (h.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.comp continuous_snd.continuousOn fun q hq => hq)
  have ho := hc.isOpen_inter_preimage ((isOpen_offPunctures h).preimage continuous_snd) (isOpen_Iio (a := (1:ℝ)))
  have e : {q : (ℝ × ℝ × ℝ) × ℂ | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} =
      {q | P.baseBound - 1 < q.1.2.2} ∩ {q | |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus} ∩
        (Prod.snd ⁻¹' offPunctures P.baseModulus ∩ (fun q : (ℝ × ℝ × ℝ) × ℂ => |q.1.1| * (P.constants.lengthOffset + P.cuspDepthOfData q.2)) ⁻¹' Iio 1) := by
    ext q; simp only [LengthIndependentData.densityDomain, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio]; tauto
  rw [e]
  exact ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)).inter ho

lemma baseModulus_add_two_mul_smoothStep_mul_pos (h : DensityHypotheses P) (τ B : ℝ) (hB : 0 ≤ B) : 0 < P.baseModulus + 2 * smoothStep (τ - 4) * B := by
  have := smoothStep_nonneg (τ - 4); have := le_baseModulus h; positivity

lemma im_secondPeriod_mul_conj_firstPeriod_ne_zero (h : DensityHypotheses P) (τ B : ℝ) (hB : 0 ≤ B) : (P.secondPeriod τ B * conj (P.firstPeriod τ B)).im ≠ 0 := by
  have := baseModulus_add_two_mul_smoothStep_mul_pos h τ B hB
  simp only [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, Complex.mul_im, Complex.conj_ofReal, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  simp; positivity

lemma pos_of_baseBound_sub_one_lt (h : DensityHypotheses P) {B : ℝ} (hB : P.baseBound - 1 < B) : 0 < B := by
  have := le_baseBound h; have := le_baseModulus h; linarith

lemma four_lt_neckPeriod (h : DensityHypotheses P) (τ : ℝ) {B : ℝ} (hB : 0 ≤ B) : 4 < P.neckPeriod τ B := by
  have := smoothStep_nonneg (τ - 4); have := le_baseModulus h
  have : 0 ≤ smoothStep (τ - 4) * B := mul_nonneg (smoothStep_nonneg _) hB
  simp only [LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus]; linarith

lemma latticePoint_periods_re (τ B : ℝ) (hτ : 3 ≤ τ) (j k : ℤ) :
    (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k)).re = (2 * j + k) * P.neckPeriod τ B := by
  have : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus, this]; ring

lemma periodicCosecantProfile_add_int_mul (h : DensityHypotheses P) {Q : ℝ} (hQ : 4 < Q) (x : ℝ) (n : ℤ) :
    periodicCosecantProfile P.smoothing P.sliceParam Q (x + n * Q) = periodicCosecantProfile P.smoothing P.sliceParam Q x := by
  obtain ⟨C, -, hk⟩ := h.periodicCosecantProfileProperties P.smoothing h.isAdmissible.isSmoothAbs
  exact ((hk P.sliceParam h.isAdmissible.one_le_neckShift).2 Q hQ).2.1 x n

lemma latticeNeckDensity_add_latticePoint (h : DensityHypotheses P) (τ : ℝ) {B : ℝ} (hB : P.baseBound - 1 < B) (X : ℂ) (j k : ℤ) :
    P.latticeNeckDensity τ B (X + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k)) = P.latticeNeckDensity τ B X := by
  have hB0 := (pos_of_baseBound_sub_one_lt h hB).le
  have hR : 0 < P.bumpRadius := by have := le_baseModulus h; simp only [LengthIndependentData.bumpRadius]; linarith
  have hu := ((h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR).2.2.2 _ _ (P.polePosition τ B) (im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B hB0)).1 X (j, k)
  simp only [LengthIndependentData.latticeNeckDensity]
  rw [hu]
  congr 1
  rcases le_or_gt τ 3 with hτ | hτ
  · simp [smoothStep_of_nonpos (show τ - 3 ≤ 0 by linarith)]
  · congr 1
    rw [Complex.add_re, latticePoint_periods_re τ B hτ.le, show X.re + (2 * (j : ℝ) + k) * P.neckPeriod τ B - P.neckPeriod τ B / 2 =
      (X.re - P.neckPeriod τ B / 2) + ((2 * j + k : ℤ) : ℝ) * P.neckPeriod τ B by push_cast; ring]
    rw [periodicCosecantProfile_add_int_mul h (four_lt_neckPeriod h τ hB0)]

theorem density_add_latticePoint (h : DensityHypotheses P) : ∀ t τ B, P.baseBound - 1 < B → ∀ x j k,
    P.density t τ B (x + rectangularLatticePoint P.baseModulus j k) = P.density t τ B x := by
  intro t τ B hB x j k
  have hl : ∀ τ, P.baseModulus ≤ P.rampedModulus τ := fun τ => (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have h10 := ten_lt_baseModulus h
  have hW := fun l a (hl : 10 < l) => (h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l a hl x j k).1
  simp only [LengthIndependentData.density, LengthIndependentData.cuspMaxDensity]
  rw [hW _ _ (by linarith [hl τ]), h.initialDensityProperties.initialDensity_add_latticePoint _ _ (by linarith [hl τ]), h.cuspDepthProperties.cuspDepth_add_latticePoint,
    hW _ _ h10, latticeReduce_add_latticePoint h.twoArtanhHalfProperties (by linarith), (h.coordinateFamilySpec.complexCoordinate_map_add_latticePoint τ B hB x j k).2, latticeNeckDensity_add_latticePoint h τ hB]

lemma basePuncture_pos_and_le_exp (h : DensityHypotheses P) : 0 < P.basePuncture ∧ P.basePuncture ≤ Real.exp (-(2 * P.baseModulus)) ∧ Real.exp (-(2 * P.baseModulus)) ≤ 1 / 1000 := by
  have hp := (h.punctureEstimatesHold P.baseModulus (ten_lt_baseModulus h)).puncturePos_bounds
  have he : Real.exp (-(2 * P.baseModulus)) ≤ 1 / 1000 := by
    have := le_baseModulus h
    calc Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 1000 := by
        rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (7:ℝ)
        have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 := Real.exp_one_gt_d9
        have h4 := pow_le_pow_left₀ (by norm_num) h3.le 7
        rw [h2]; linarith [h4, (by norm_num : (1000:ℝ) ≤ 2.7182818283 ^ 7)]
  exact ⟨lt_of_lt_of_le (by positivity) hp.1, hp.2, he⟩

lemma deformedCoordinateAtBaseModulus_eq_latticeReduce_add (h : DensityHypotheses P) {τ B : ℝ} (hB : P.baseBound - 1 < B) (x : ℂ) :
    P.deformedCoordinateAtBaseModulus τ B x = P.deformedCoordinateAtBaseModulus τ B (latticeReduce P.baseModulus x) + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (realLatticeIndex P.baseModulus x, imagLatticeIndex x) := by
  conv_lhs => rw [eq_latticeReduce_add_latticePoint P.baseModulus x]
  exact (h.coordinateFamilySpec.complexCoordinate_map_add_latticePoint τ B hB _ _ _).2

end MonopoleEquations.CuspDensityBounds
