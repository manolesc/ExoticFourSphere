import MonopoleEquations.CuspNeckDensities.DensityAsMaxWithCuspDensity
import MonopoleEquations.CuspNeckDensities.LatticePointNearNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma contDiff_pointOverCoord (h : EndRegionHypotheses P) : ContDiff ℝ ∞ (pointOverCoord P) := by
  obtain ⟨gg, hg⟩ := h.standardHypotheses.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hp : ((6 : ℝ), P.baseBound) ∈ P.admissibleParams := show P.baseBound - 1 < P.baseBound by linarith
  have e : pointOverCoord P = fun Y => gg (6, P.baseBound) (Y + ((P.baseBound / 2 : ℝ) : ℂ)) := by
    funext Y
    apply (complexCoordinate_six_bijective h (show P.baseBound - 1 < P.baseBound by linarith)).1
    rw [complexCoordinate_six_pointOverCoord h]; exact (hg.right_inv _ hp _).symm
  rw [e, contDiff_iff_contDiffAt]; intro Y
  have ho : IsOpen (P.admissibleParams ×ˢ (univ : Set ℂ)) :=
    (isOpen_lt continuous_const continuous_snd).prod isOpen_univ
  have h1 := hg.contDiffOn_inv.contDiffAt (ho.mem_nhds
    (show (((6 : ℝ), P.baseBound), Y + ((P.baseBound / 2 : ℝ) : ℂ)) ∈ P.admissibleParams ×ˢ univ from ⟨hp, trivial⟩))
  have h2 : ContDiffAt ℝ ∞ ((fun q : (ℝ × ℝ) × ℂ => gg q.1 q.2) ∘
      (fun Y : ℂ => (((6 : ℝ), P.baseBound), Y + ((P.baseBound / 2 : ℝ) : ℂ)))) Y := h1.comp Y (by fun_prop)
  exact h2

lemma isOpen_offPunctures (h : EndRegionHypotheses P) : IsOpen (offPunctures P.baseModulus) := (h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])).isOpen_offPunctures_and_invariant.1

lemma isOpen_thickStrip (a : ℝ) : IsOpen (P.thickStrip a) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

lemma isOpen_thickOffPunctures (h : EndRegionHypotheses P) : IsOpen (thickOffPunctures P) :=
  (isOpen_thickStrip 4).inter ((isOpen_offPunctures h).preimage (contDiff_pointOverCoord h).continuous)

lemma contDiffOn_cuspDepthInCoord (h : EndRegionHypotheses P) : ContDiffOn ℝ ∞ (cuspDepthInCoord P) (thickOffPunctures P) :=
  h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.comp (contDiff_pointOverCoord h).contDiffOn (fun _ hY => hY.2)

lemma isOpen_parameterDomain (h : EndRegionHypotheses P) : IsOpen (parameterDomain P) := by
  set s : Set ((ℝ × ℝ) × ℂ) := {q | |q.1.1| < 2 / P.collarLength P.baseBound} ∩ ({q | |q.1.2| < 2 * scaleOfModulus P.constants P.baseModulus} ∩
    (Prod.snd ⁻¹' thickOffPunctures P))
  have hs : IsOpen s :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const).inter
      ((isOpen_thickOffPunctures h).preimage continuous_snd))
  have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => |q.1.2| * (P.constants.lengthOffset + cuspDepthInCoord P q.2)) s := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.add continuousOn_const
    exact (contDiffOn_cuspDepthInCoord h).continuousOn.comp continuousOn_snd (fun q hq => hq.2.2)
  have := hc.isOpen_inter_preimage hs (isOpen_Iio (a := (1 : ℝ)))
  convert this using 1
  ext q; simp only [parameterDomain, s, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio]; tauto

lemma smoothing_add_sliceParam_mem_bounds (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ P.thickStrip 4) :
    1 ≤ P.sliceParam ∧ P.sliceParam ≤ P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam ∧ P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam ≤ twoLogCosecantArgBound P ∧
    5 * twoLogCosecantArgBound P ≤ P.collarLength P.baseBound := by
  obtain ⟨hb, hP0p, hP0, hR, hss, hl⟩ := parameter_bounds_of_baseBound_le h le_rfl
  have hya := abs_of_mem_thickStrip_four hY hP0p
  have hsm := (h.standardHypotheses.isAdmissible.isSmoothAbs.abs_bounds_and_deriv_bounds (Y.re - P.halfBaseModulus / 2))
  have h1 : |Y.re - P.halfBaseModulus / 2| ≤ |Y.re| + P.halfBaseModulus / 2 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le Y.re, le_abs_self Y.re]
  refine ⟨hss, by linarith [abs_nonneg (Y.re - P.halfBaseModulus / 2)], ?_, ?_⟩
  · unfold twoLogCosecantArgBound; linarith
  · unfold twoLogCosecantArgBound LengthIndependentData.collarLength; linarith

lemma mem_latticeBumpSumDomain (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) :
    (P.firstPeriod 6 P.baseBound, P.secondPeriod 6 P.baseBound, P.polePosition 6 P.baseBound, Y + ((P.baseBound / 2 : ℝ) : ℂ)) ∈ latticeBumpSumDomain := by
  have h1 := (h.standardHypotheses.coordinateFamilySpec.mem_offPunctures_iff_mem_latticeBumpSumDomain 6 P.baseBound (by linarith) (pointOverCoord P Y)).1 hY.2
  have h2 : P.complexCoordinate 6 P.baseBound (pointOverCoord P Y) - ((P.baseBound / 2 : ℝ) : ℂ) = Y := by rw [complexCoordinate_six_pointOverCoord h]; ring
  have h3 := complexCoordinate_six_eq_of_mem_thickStrip h le_rfl (x := pointOverCoord P Y) (by rw [h2]; exact hY.1)
  rw [← h3, complexCoordinate_six_pointOverCoord h] at h1
  exact h1

lemma bumpRadius_pos (h : EndRegionHypotheses P) : 0 < P.bumpRadius := by have := baseModulus_ge h; unfold LengthIndependentData.bumpRadius; linarith

lemma isSmoothNear_latticeSumInCoord (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) : IsSmoothNear (latticeSumInCoord P) Y :=
  isSmoothNear_comp_add_const (isSmoothNear_latticeBumpSum h.latticeBumpSumProperties h.standardHypotheses.isAdmissible.isSmoothConvexRamp (bumpRadius_pos h) (mem_latticeBumpSumDomain h hY))

lemma isOpen_pos_abs_mul_lt_one : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ |q.1 * q.2| < 1} :=
  (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_abs.comp (continuous_fst.mul continuous_snd)) continuous_const)

lemma contDiffAt_modelPotential (h : EndRegionHypotheses P) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ parameterDomain P) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => modelPotential P q.1.1 q.2) q := by
  obtain ⟨hτ, -, hY, -⟩ := hq
  obtain ⟨hss, ha1, ha2, hAB⟩ := smoothing_add_sliceParam_mem_bounds h hY.1
  have hABp : 0 < P.collarLength P.baseBound := by
    obtain ⟨-, hP0p, -, hR, -, hl⟩ := parameter_bounds_of_baseBound_le h le_rfl
    unfold twoLogCosecantArgBound at hAB; linarith
  have hsm : ContDiff ℝ ∞ (fun Y : ℂ => P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam) :=
    (h.standardHypotheses.isAdmissible.isSmoothAbs.contDiff.comp (reCLM.contDiff.sub contDiff_const)).add contDiff_const
  have hmem : (q.1.1, P.smoothing (q.2.re - P.halfBaseModulus / 2) + P.sliceParam) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ |q.1 * q.2| < 1} := by
    refine ⟨by linarith, ?_⟩
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < P.smoothing (q.2.re - P.halfBaseModulus / 2) + P.sliceParam)]
    have h1 : |q.1.1| * (P.smoothing (q.2.re - P.halfBaseModulus / 2) + P.sliceParam) ≤ 2 / P.collarLength P.baseBound * twoLogCosecantArgBound P :=
      mul_le_mul hτ.le ha2 (by linarith) (by positivity)
    have h2 : 2 / P.collarLength P.baseBound * twoLogCosecantArgBound P < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hABp]; have : 0 < twoLogCosecantArgBound P := by linarith
      linarith
    linarith
  have hin : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1.1, P.smoothing (q.2.re - P.halfBaseModulus / 2) + P.sliceParam)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (hsm.comp contDiff_snd)
  have hl := (h.twoLogCosecantProfileProperties.contDiffOn.contDiffAt (isOpen_pos_abs_mul_lt_one.mem_nhds hmem)).comp q hin.contDiffAt
  have hu := (SmoothAt.contDiffAt (isSmoothNear_latticeSumInCoord h hY)).comp q (contDiffAt_snd (p := q))
  unfold modelPotential
  exact (hu.add hl).add contDiffAt_const

end MonopoleEquations.CuspDensityMaxSubsolution
