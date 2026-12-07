import MonopoleEquations.CuspNeckDensities.TwistedCoordinateSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma initialDensity_twistedCoordinate_eq_cuspDensity (h : DensityHypotheses P) (t a : ℝ) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hb : P.constants.terminalDepth + 1 ≤ P.cuspDepthOfData x) :
    initialDensity P.constants P.baseModulus t (P.twistedCoordinate P.baseModulus a x) = cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus a x)) := by
  have h10 := ten_lt_baseModulus h
  refine h.initialDensityProperties.initialDensity_eq_cuspDensity_of_deep P.baseModulus t (by linarith) _ (((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 x 0 0).2.2.2.2.2.1).mpr hx) ?_
  rw [(h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate P.baseModulus a h10 x).2.2]; exact hb

lemma latticeBumpSum_deformedCoordinate_nonneg (h : DensityHypotheses P) {τ B : ℝ} (hB : P.baseBound - 1 < B) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) :
    0 ≤ latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.deformedCoordinateAtBaseModulus τ B x) := by
  have hR : 0 < P.bumpRadius := by have := le_baseModulus h; simp only [LengthIndependentData.bumpRadius]; linarith
  exact (((h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR).2.2.2 _ _ (P.polePosition τ B) (im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B (pos_of_baseBound_sub_one_lt h hB).le)).2.2.2.2.1 _
    ((h.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain τ B hB x).mp hx)).1

theorem contDiffOn_density_of_initialDensityBounded (h : DensityHypotheses P) {M : ℝ} (hM : InitialDensityBoundedNearThreshold P M) (hMc : M + 1 + 2 * Real.log (P.baseModulus / 4 + 2 + P.sliceParam) ≤ P.massConst) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.density q.1.1 q.1.2.1 q.1.2.2 q.2)
      {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} := by
  set Dm := {q : (ℝ × ℝ × ℝ) × ℂ | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1}
    with hDm
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hof : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hl : ContDiff ℝ ∞ P.rampedModulus := h.coordinateFamilySpec.contDiff_rampedModulus.1
  have hlge : ∀ τ, P.baseModulus ≤ P.rampedModulus τ := fun τ => (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have h10 := ten_lt_baseModulus h
  have T1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ =>
      initialDensity P.constants (P.rampedModulus q.1.2.1) q.1.1 (P.twistedCoordinate (P.rampedModulus q.1.2.1) 1 q.2)) Dm := by
    have hW : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.twistedCoordinate (P.rampedModulus q.1.2.1) 1 q.2) Dm :=
      (contDiffOn_twistedCoordinate h).comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => ((P.rampedModulus q.1.2.1, (1:ℝ)), q.2)) (by fun_prop)
        fun q _ => ⟨show (10:ℝ) < P.rampedModulus q.1.2.1 by linarith [hlge q.1.2.1], trivial⟩
    exact h.initialDensityProperties.contDiffOn_initialDensity.comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => (P.rampedModulus q.1.2.1, q.1.1, P.twistedCoordinate (P.rampedModulus q.1.2.1) 1 q.2))
      ((by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℂ => P.rampedModulus q.1.2.1).contDiffOn.prodMk
        ((by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℂ => q.1.1).contDiffOn.prodMk hW))
      fun q hq => twistedCoordinate_mem_cuspDensityDomain h (hlge _) 1 q.1.1 hq.2.2.1 hq.2.2.2
  have T3 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ =>
      initialDensity P.constants P.baseModulus q.1.1 (P.twistedCoordinate P.baseModulus (1 - smoothStep (q.1.2.1 - 2)) q.2)) Dm := by
    have hW : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.twistedCoordinate P.baseModulus (1 - smoothStep (q.1.2.1 - 2)) q.2) Dm :=
      (contDiffOn_twistedCoordinate h).comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => ((P.baseModulus, 1 - smoothStep (q.1.2.1 - 2)), q.2))
        (by fun_prop) fun q _ => ⟨show (10:ℝ) < P.baseModulus from h10, trivial⟩
    exact h.initialDensityProperties.contDiffOn_initialDensity.comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => (P.baseModulus, q.1.1, P.twistedCoordinate P.baseModulus (1 - smoothStep (q.1.2.1 - 2)) q.2))
      (contDiffOn_const.prodMk
        ((by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℂ => q.1.1).contDiffOn.prodMk hW))
      fun q hq => twistedCoordinate_mem_cuspDensityDomain h le_rfl _ q.1.1 hq.2.2.1 hq.2.2.2
  have hX : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2) Dm :=
    (contDiffOn_deformedCoordinateAtBaseModulus h).comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => ((q.1.2.1, q.1.2.2), q.2)) (by fun_prop)
      fun q hq => ⟨show P.baseBound - 1 < q.1.2.2 from hq.1, trivial⟩
  have hR : 0 < P.bumpRadius := by have := le_baseModulus h; simp only [LengthIndependentData.bumpRadius]; linarith
  have hE : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => (P.firstPeriod q.1.2.1 q.1.2.2, P.secondPeriod q.1.2.1 q.1.2.2,
      P.polePosition q.1.2.1 q.1.2.2, P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2)) Dm := by
    refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ hX)) <;>
      (apply ContDiff.contDiffOn; simp only [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition]; fun_prop)
  have hbump := ((h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR).2.1).comp hE fun q hq => (h.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain _ _ hq.1 q.2).mp hq.2.2.1
  obtain ⟨Ck, -, hk⟩ := h.periodicCosecantProfileProperties P.smoothing h.isAdmissible.isSmoothAbs
  have hper : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.neckPeriod q.1.2.1 q.1.2.2) := by
    simp only [LengthIndependentData.neckPeriod, LengthIndependentData.halfBaseModulus]; fun_prop
  have hprofile : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod q.1.2.1 q.1.2.2)
      ((P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2).re - P.neckPeriod q.1.2.1 q.1.2.2 / 2)) Dm :=
    ((hk P.sliceParam h.isAdmissible.one_le_neckShift).1).comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => (P.neckPeriod q.1.2.1 q.1.2.2,
      (P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2).re - P.neckPeriod q.1.2.1 q.1.2.2 / 2))
      (hper.contDiffOn.prodMk ((hre.comp_contDiffOn hX).sub (hper.contDiffOn.div_const 2)))
      fun q hq => four_lt_neckPeriod h _ (pos_of_baseBound_sub_one_lt h hq.1).le
  have hst : ∀ c : ℝ, ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => smoothStep (q.1.2.1 - c)) Dm :=
    fun c => (by fun_prop : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℂ => smoothStep (q.1.2.1 - c)).contDiffOn
  have hNeck : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.latticeNeckDensity q.1.2.1 q.1.2.2 (P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2)) Dm :=
    (hbump.add ((hst 3).mul hprofile)).add contDiffOn_const
  have T5 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => regularizedMax P.cutoff
      (initialDensity P.constants P.baseModulus q.1.1 (P.twistedCoordinate P.baseModulus (1 - smoothStep (q.1.2.1 - 2)) q.2))
      (P.latticeNeckDensity q.1.2.1 q.1.2.2 (P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2))) Dm :=
    T3.add (h.isAdmissible.isSmoothPositivePart.contDiff.comp_contDiffOn (hNeck.sub T3))
  have hreg : ∀ q ∈ Dm, P.cuspDepthThreshold - 1 ≤ P.cuspDepthOfData q.2 → P.cuspDepthOfData q.2 ≤ P.cuspDepthThreshold + 1 →
      1 ≤ P.latticeNeckDensity q.1.2.1 q.1.2.2 (P.deformedCoordinateAtBaseModulus q.1.2.1 q.1.2.2 q.2) -
        initialDensity P.constants P.baseModulus q.1.1 (P.twistedCoordinate P.baseModulus (1 - smoothStep (q.1.2.1 - 2)) q.2) := by
    intro q hq hb1 hb2
    have h1 := hM q.1.1 (1 - smoothStep (q.1.2.1 - 2)) q.2 (by linarith [hq.2.1])
      (by linarith [smoothStep_le_one (q.1.2.1 - 2)]) (by linarith [smoothStep_nonneg (q.1.2.1 - 2)]) hq.2.2.1 hb1 hb2
    have h2 := neg_two_mul_log_le_smoothStep_mul_profile h (τ := q.1.2.1) hq.1 hq.2.2.1 hb1
    have h3 := latticeBumpSum_deformedCoordinate_nonneg h (τ := q.1.2.1) hq.1 hq.2.2.1
    simp only [LengthIndependentData.latticeNeckDensity]
    linarith
  have hs3 : P.constants.terminalDepth + 1 ≤ P.cuspDepthThreshold - 1 := by simp only [LengthIndependentData.cuspDepthThreshold]; linarith
  have hU0 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.cuspMaxDensity q.1.1 q.1.2.1 q.1.2.2 q.2) Dm := by
    apply contDiffOn_of_locally_contDiffOn
    intro q hq
    have hx := hq.2.2.1
    have hbc := h.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn
    rcases lt_or_ge (P.cuspDepthOfData q.2) (P.cuspDepthThreshold + 1) with hb | hb
    · refine ⟨Prod.snd ⁻¹' (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' Iio (P.cuspDepthThreshold + 1)),
        ((hbc.isOpen_inter_preimage (isOpen_offPunctures h) isOpen_Iio).preimage continuous_snd), ⟨hx, hb⟩, ?_⟩
      refine (hNeck.mono inter_subset_left).congr ?_
      rintro q' ⟨hq', -, hb'⟩
      simp only [LengthIndependentData.cuspMaxDensity]
      split_ifs with hlt
      · rw [← initialDensity_twistedCoordinate_eq_cuspDensity h _ _ hq'.2.2.1 (by linarith)]
        exact regularizedMax_eq_right_of_one_le_sub h.isAdmissible.isSmoothPositivePart (hreg q' hq' (by linarith) hb'.le)
      · rfl
    · refine ⟨Prod.snd ⁻¹' (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' Ioi (P.cuspDepthThreshold - 1)),
        ((hbc.isOpen_inter_preimage (isOpen_offPunctures h) isOpen_Ioi).preimage continuous_snd),
        ⟨hx, show P.cuspDepthThreshold - 1 < P.cuspDepthOfData q.2 by linarith⟩, ?_⟩
      refine (T5.mono inter_subset_left).congr ?_
      rintro q' ⟨hq', -, hb'⟩
      simp only [LengthIndependentData.cuspMaxDensity]
      split_ifs with hlt
      · rw [← initialDensity_twistedCoordinate_eq_cuspDensity h _ _ hq'.2.2.1 (by linarith)]
      · exact (regularizedMax_eq_right_of_one_le_sub h.isAdmissible.isSmoothPositivePart (hreg q' hq' (le_of_lt hb') (by linarith))).symm
  have e : (fun q : (ℝ × ℝ × ℝ) × ℂ => P.density q.1.1 q.1.2.1 q.1.2.2 q.2) = fun q =>
      (1 - smoothStep (q.1.2.1 - 1)) * initialDensity P.constants (P.rampedModulus q.1.2.1) q.1.1 (P.twistedCoordinate (P.rampedModulus q.1.2.1) 1 q.2) +
        smoothStep (q.1.2.1 - 1) * P.cuspMaxDensity q.1.1 q.1.2.1 q.1.2.2 q.2 := rfl
  rw [e]
  exact ((contDiffOn_const.sub (hst 1)).mul T1).add ((hst 1).mul hU0)

end MonopoleEquations.CuspDensityBounds
