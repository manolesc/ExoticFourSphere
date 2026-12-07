import MonopoleEquations.AreaEstimates.CuspComplement
import MonopoleEquations.AreaEstimates.ReflectionModulusChange
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData} {g : GluingData}

theorem norm_localCoordAtOne_ge_or_twistCoordOfLog_eq [Fact NeckRescalingFamilyProperties] (h : P.GluingHypotheses g) (z : ℂ) (hz : ‖z‖ < 1) :
    (3 * Real.exp (-(2 * g.depth)) ≤ ‖localCoordAtOne (exp z)‖ ∧ 3 * Real.exp (-(2 * P.baseModulus)) ≤ ‖localCoordAtOne (exp (P.modulusChange g.depth P.baseModulus z))‖) ∨
      twistCoordOfLog P.baseModulus (P.modulusChange g.depth P.baseModulus z) = twistCoordOfLog g.depth z := by
  obtain ⟨hl0, hL⟩ := ten_lt_baseModulus_and_depth h
  have hle : P.baseModulus ≤ g.depth := by linarith [(constants_bounds_of_gluingHypotheses h).2.1]
  have nm := h.standardHypotheses.modulusChangeSpec
  have hmin : min g.depth P.baseModulus = P.baseModulus := min_eq_right hle
  by_cases hb : ‖localCoordAtOne (exp z)‖ ≤ Real.exp (-(2 * g.depth) + min g.depth P.baseModulus / 2)
  · exact Or.inr (nm.twistCoordOfLog_map_of_deep _ _ hL hl0 z hz hb)
  left
  rw [not_le, hmin] at hb
  have e5 : 3 ≤ Real.exp (P.baseModulus / 2) := by linarith [Real.add_one_le_exp (P.baseModulus / 2)]
  have e6 : Real.exp (-(2 * g.depth) + P.baseModulus / 2) = Real.exp (-(2 * g.depth)) * Real.exp (P.baseModulus / 2) := Real.exp_add _ _
  have hpos := Real.exp_pos (-(2 * g.depth))
  refine ⟨by nlinarith, ?_⟩
  have hN : localCoordAtOne (exp (P.modulusChange g.depth P.baseModulus z)) = radialNeckMap P.profile P.profileInv g.depth P.baseModulus (localCoordAtOne (exp z)) := by
    have := ((nm.map_near_latticePoint _ _ hL hl0 z 0 0).2 (by simpa [rectangularLatticePoint] using hz)).2; simpa [rectangularLatticePoint] using this
  rw [hN]
  have hζ0 : localCoordAtOne (exp z) ≠ 0 := by
    intro e; rw [e, norm_zero] at hb; linarith [Real.exp_pos (-(2 * g.depth) + P.baseModulus / 2)]
  have K := (Fact.out : NeckRescalingFamilyProperties) P.profile P.profileInv h.standardHypotheses.isAdmissible.isNeckCoordinate
  have R := ((K.2.2.2.2 g.depth P.baseModulus (by linarith) (by linarith)).2.2 (localCoordAtOne (exp z))).2.2.2.1 hζ0
  have Km := (K.2.2.2.2 (2 * g.depth) (2 * P.baseModulus) (by linarith) (by linarith)).2.1
  have mono : StrictMono (lineNeckRescale P.profile P.profileInv (2 * g.depth) (2 * P.baseModulus)) :=
    strictMono_of_deriv_pos fun x => (Km x).2.2.1
  have hx0 : lineNeckRescale P.profile P.profileInv (2 * g.depth) (2 * P.baseModulus) (2 * g.depth - P.baseModulus / 2) = 2 * P.baseModulus - P.baseModulus / 2 := by
    rw [((Km (2 * g.depth - P.baseModulus / 2)).2.2.2.2.2.2.2.2.1 ?_)]
    · ring
    · rw [min_eq_right (by linarith)]; linarith
  have hlg : -logNorm (localCoordAtOne (exp z)) < 2 * g.depth - P.baseModulus / 2 := by
    have : -(2 * g.depth) + P.baseModulus / 2 < logNorm (localCoordAtOne (exp z)) := by
      rw [logNorm, Real.lt_log_iff_exp_lt (norm_pos_iff.2 hζ0)]; exact hb
    linarith
  have h1 := mono hlg
  rw [hx0, ← R.2.1] at h1
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hr0 := norm_pos_iff.2 R.1
  have : Real.log 3 - 2 * P.baseModulus ≤ logNorm (radialNeckMap P.profile P.profileInv g.depth P.baseModulus (localCoordAtOne (exp z))) := by linarith
  unfold logNorm at this
  calc 3 * Real.exp (-(2 * P.baseModulus)) = Real.exp (Real.log 3 - 2 * P.baseModulus) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log ‖radialNeckMap P.profile P.profileInv g.depth P.baseModulus (localCoordAtOne (exp z))‖) := Real.exp_le_exp.2 this
    _ = _ := Real.exp_log hr0

end MonopoleEquations.NeckGluingCoordinates

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.NeckGluingCoordinates

theorem gluingDictionary_of_properties [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact BubbleTwistProperties] [Fact NeckRescalingFamilyProperties] : GluingDictionary := by
  intro P g h
  obtain ⟨hl0, hL⟩ := ten_lt_baseModulus_and_depth h
  have C := constants_bounds_of_gluingHypotheses h
  have hs : 0 < P.constants.initialDepth := by linarith
  have hM : P.constants.initialDepth + 1 < 12 / 25 * g.depth := by linarith
  have nm := h.standardHypotheses.modulusChangeSpec
  have hSf : ∀ z, P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus ↔ z ∈ offPunctures g.depth := fun z => (nm.map_latticeIndex _ _ hL hl0 z).2.2.2.2
  have hZB : ∀ z, z ∈ g.cuspComplement ↔ P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) < g.depth / 2 := by
    intro z; rw [mem_cuspComplement_iff P.constants hs g hL hM z, hSf, cuspDepth_modulusChange_eq h]
  refine ⟨⟨(contDiff_modulusChange h).1, (contDiff_modulusChange h).2, (modulusChange_modulusChange_eq h).1, (modulusChange_modulusChange_eq h).2⟩,
    fun j k => ⟨rfl, fun z => nm.map_add_latticePoint _ _ hL hl0 z j k⟩, fun z => ⟨horizontalNegBaseCoord_localCoordAtOne_exp g z, ?_⟩,
    fun z hz => norm_localCoordAtOne_ge_or_twistCoordOfLog_eq h z hz, cuspDepth_modulusChange_eq h, fun z => ⟨hZB z, ?_, ?_⟩, ?_, isReflection_iff_modulusChange_eq h, ?_, ?_⟩
  · rw [GluingData.twistedBaseCoord, show g.normalizedBaseCoord z = conj (twistCoordOfLog g.depth z) from horizontalNegBaseCoord_localCoordAtOne_exp g z, logNorm_conj, h.twists_eq, map_mul,
      ← Complex.exp_conj, Complex.conj_conj]
    simp [LengthIndependentData.radialTwistMap, map_mul, Complex.conj_ofReal]
  · rw [mem_cuspComplementBoundedLog_iff P.constants hs g hL hM z, hSf, cuspDepth_modulusChange_eq h]
  · intro hz
    obtain ⟨hsf, hb⟩ := (hZB z).1 hz
    have b0 := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg (P.modulusChange g.depth P.baseModulus z)
    have hA := C.2.2.2.1
    have hT : scaleParameter P.constants g.depth * (2 * g.depth + 2 * P.constants.lengthOffset) = 1 := by
      rw [scaleParameter]; field_simp
    have hTp : 0 < scaleParameter P.constants g.depth := by rw [scaleParameter]; apply inv_pos.2; linarith
    have key : scaleParameter P.constants g.depth * (P.constants.lengthOffset + P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z)) ≤ 1 / 2 := by nlinarith
    refine ⟨key, hsf, ?_⟩
    rw [abs_of_pos hTp]; linarith
  · have hO : IsOpen (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' Iio (g.depth / 2)) :=
      h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.isOpen_inter_preimage ((Fact.out : PunctureEstimatesHold) P.baseModulus hl0).isOpen_offPunctures_and_invariant.1 isOpen_Iio
    have : g.cuspComplement = P.modulusChange g.depth P.baseModulus ⁻¹' (offPunctures P.baseModulus ∩ P.cuspDepthOfData ⁻¹' Iio (g.depth / 2)) := by
      ext z; rw [hZB z]; rfl
    rw [this]; exact hO.preimage (contDiff_modulusChange h).1.continuous
  · intro z; simp only [LengthIndependentData.twistedCoordinate, Function.comp, (modulusChange_modulusChange_eq h).1]
  · intro z
    show (realLatticeIndex g.depth z = 0 ∧ imagLatticeIndex z = 0) ↔ (realLatticeIndex P.baseModulus (P.modulusChange g.depth P.baseModulus z) = 0 ∧ imagLatticeIndex (P.modulusChange g.depth P.baseModulus z) = 0)
    rw [(nm.map_latticeIndex _ _ hL hl0 z).1, (nm.map_latticeIndex _ _ hL hl0 z).2.1]

instance instFactGluingDictionary [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact BubbleTwistProperties]
    [Fact NeckRescalingFamilyProperties] : Fact GluingDictionary := ⟨gluingDictionary_of_properties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
