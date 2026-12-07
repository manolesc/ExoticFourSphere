import MonopoleEquations.CuspNeckDensities.CoordinateDomainsOpenAndSmooth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section

namespace MonopoleEquations.DepthSublevelSet
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity MonopoleEquations.CuspDensityMaxSubsolution

variable {P : LengthIndependentData}

def depthSublevelSet (P : LengthIndependentData) (b : ℝ) : Set ℂ := {x | x ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData x ≤ b}

lemma isClosed_depthSublevelSet (h : EndRegionHypotheses P) (b : ℝ) : IsClosed (depthSublevelSet P b) := by
  have hl := baseModulus_ge h
  have hpun := h.punctureEstimatesHold P.baseModulus (by linarith)
  obtain ⟨hs0, -, hs01⟩ := basePuncture_bounds h
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hs : x ∈ offPunctures P.baseModulus
  · refine ⟨offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' Ioi b, ?_, ?_, ?_⟩
    · rintro y ⟨_, hy⟩ ⟨_, hy'⟩
      exact absurd hy' (not_le.2 hy)
    · exact h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.isOpen_inter_preimage (isOpen_offPunctures h) isOpen_Ioi
    · refine ⟨hs, ?_⟩
      by_contra hc
      exact hx ⟨hs, not_lt.1 hc⟩
  · have hK : IsClosed {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b} :=
      (h.standardHypotheses.cuspDepthProperties.isCompact_cuspDepth_sublevel b).isClosed
    have hbox : IsOpen {y : ℂ | |y.re| < P.baseModulus / 2 ∧ |y.im| < π} :=
      (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have key : ∀ z, z + rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) ∈ offPunctures P.baseModulus ↔ z ∈ offPunctures P.baseModulus :=
      fun z => (hpun.isOpen_offPunctures_and_invariant.2 z _ _).1
    have kbe : ∀ z, P.cuspDepthOfData (z + rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)) = P.cuspDepthOfData z := fun z => h.standardHypotheses.cuspDepthProperties.cuspDepth_add_latticePoint z _ _
    have hr : x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) = latticeReduce P.baseModulus x := rfl
    have hred : latticeReduce P.baseModulus x = ((puncturePos P.baseModulus : ℝ) : ℂ) ∨ latticeReduce P.baseModulus x = -((puncturePos P.baseModulus : ℝ) : ℂ) := by
      by_contra hc
      push Not at hc
      exact hs hc
    have hp : puncturePos P.baseModulus = P.basePuncture := rfl
    generalize rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) = c at key kbe hr
    refine ⟨(fun y => y - c) ⁻¹' ({y : ℂ | |y.re| < P.baseModulus / 2 ∧ |y.im| < π} ∩
      {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b}ᶜ), ?_, ?_, ?_⟩
    · rintro y ⟨hyb, hyK⟩ ⟨hyS, hyb'⟩
      apply hyK
      have hS : y - c ∈ offPunctures P.baseModulus := by
        have := key (y - c); rw [sub_add_cancel] at this; exact this.1 hyS
      have hbe : P.cuspDepthOfData (y - c) = P.cuspDepthOfData y := by
        have := kbe (y - c); rw [sub_add_cancel] at this; exact this.symm
      exact ⟨hS, hyb.1.le, hyb.2.le, hbe ▸ hyb'⟩
    · exact (hbox.inter hK.isOpen_compl).preimage (continuous_id.sub continuous_const)
    · refine ⟨?_, ?_⟩
      · show |(x - c).re| < P.baseModulus / 2 ∧ |(x - c).im| < π
        rw [hr]
        rcases hred with e | e <;> rw [e] <;> simp <;>
          exact ⟨by rw [hp, abs_of_pos hs0]; linarith, Real.pi_pos⟩
      · rintro ⟨hS, -⟩
        have := key (x - c); rw [sub_add_cancel] at this
        exact hs (this.2 hS)

end MonopoleEquations.DepthSublevelSet

namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity

variable {P : LengthIndependentData}

theorem isCompact_cuspDepthInCoord_sublevel (h : EndRegionHypotheses P) (b : ℝ) :
    IsCompact {Y ∈ thickOffPunctures P | Y ∈ closure (P.thickStrip 3) ∧ |Y.im| ≤ 2 * π ∧ cuspDepthInCoord P Y ≤ b} := by
  have hC3 : IsClosed {Y : ℂ | -(P.bumpRadius + P.sliceParam + 3) ≤ Y.re ∧ Y.re ≤ P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3} :=
    (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)
  have hcl : closure (P.thickStrip 3) ⊆ {Y : ℂ | -(P.bumpRadius + P.sliceParam + 3) ≤ Y.re ∧ Y.re ≤ P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3} :=
    closure_minimal (fun Y hY => ⟨hY.1.le, hY.2.le⟩) hC3
  have hC4 : ∀ Y ∈ closure (P.thickStrip 3), Y ∈ P.thickStrip 4 := by
    intro Y hY
    obtain ⟨h1, h2⟩ := hcl hY
    exact ⟨by linarith, by linarith⟩
  have hA : IsCompact (closure (P.thickStrip 3) ∩ {Y : ℂ | |Y.im| ≤ 2 * π}) := by
    apply Metric.isCompact_of_isClosed_isBounded
      (isClosed_closure.inter (isClosed_le (continuous_abs.comp continuous_im) continuous_const))
    refine (isBounded_closedBall (x := (0 : ℂ))
      (r := |P.bumpRadius + P.sliceParam + 3| + |P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3| + 2 * π)).subset ?_
    rintro Y ⟨hY1, hY2⟩
    obtain ⟨h1, h2⟩ := hcl hY1
    rw [mem_closedBall, dist_zero_right]
    have h3 := Complex.norm_le_abs_re_add_abs_im Y
    have h4 : |Y.re| ≤ |P.bumpRadius + P.sliceParam + 3| + |P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3| := by
      rw [abs_le]; constructor
      · linarith [le_abs_self (P.bumpRadius + P.sliceParam + 3), abs_nonneg (P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3)]
      · linarith [le_abs_self (P.halfBaseModulus + P.bumpRadius + P.sliceParam + 3), abs_nonneg (P.bumpRadius + P.sliceParam + 3)]
    have h5 : |Y.im| ≤ 2 * π := hY2
    linarith
  have hE : IsClosed (pointOverCoord P ⁻¹' MonopoleEquations.DepthSublevelSet.depthSublevelSet P b) :=
    (MonopoleEquations.DepthSublevelSet.isClosed_depthSublevelSet h b).preimage (contDiff_pointOverCoord h).continuous
  convert hA.inter_right hE using 1
  ext Y
  constructor
  · rintro ⟨⟨_, hN⟩, hc, him, hb⟩
    exact ⟨⟨hc, him⟩, hN, hb⟩
  · rintro ⟨⟨hc, him⟩, hN, hb⟩
    exact ⟨⟨hC4 Y hc, hN⟩, hc, him, hb⟩

end MonopoleEquations.CuspDensityMaxSubsolution
