import MonopoleEquations.NeckMetricEstimates.BlendedPotentialSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BlendedMetricSmoothness
open BubbleGluing IsSmoothNearCalculus

variable (K : BubblingData) (p σ : ℝ) (x : RealFourSpace)

theorem coframe_eq_ofComplexCoords : K.coframe σ x = ofComplexCoords (firstComplexCoord + (K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord)
    (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord) := rfl

theorem widthShiftedCoframe_eq_ofComplexCoords : K.widthShiftedCoframe p σ x = ofComplexCoords (firstComplexCoord + ((K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair x).2 + Complex.ofRealCLM ∘L
    (K.widthCutoff p x • fderiv ℝ (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) (realFourSpaceToComplexPair x).2)) ∘L secondComplexCoord)
    (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord) := by
  have e : K.widthAt p = fun y : RealFourSpace => (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) (realFourSpaceToComplexPair y).2 := rfl
  have h : fderiv ℝ (K.widthAt p) x = fderiv ℝ (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord := by
    rw [e]; exact fderiv_comp_realFourSpaceToComplexPair_snd (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) x
  show K.coframe σ x + ofComplexCoords (Complex.ofRealCLM ∘L (K.widthCutoff p x • fderiv ℝ (K.widthAt p) x)) 0 = _
  rw [h, ← ofComplexCoords_add_ofComplexCoords_zero, coframe_eq_ofComplexCoords]
  congr 2

variable {K p σ x}

section
variable (hN : K.NumericalHypotheses) (hP : K.IsRegularPoint p σ x)
include hN hP

theorem widthShiftedCoframe_isInvertible : (K.widthShiftedCoframe p σ x).IsInvertible := by
  rw [widthShiftedCoframe_eq_ofComplexCoords]; exact isInvertible_ofComplexCoords_triangular (det_ne_zero_of_isInvertible hP.1.2.2.1)

theorem det_widthShiftedCoframe : (K.widthShiftedCoframe p σ x).det = (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).det := by
  rw [widthShiftedCoframe_eq_ofComplexCoords, det_ofComplexCoords_triangular]

theorem coframe_isInvertible : (K.coframe σ x).IsInvertible := by
  rw [coframe_eq_ofComplexCoords]; exact isInvertible_ofComplexCoords_triangular (det_ne_zero_of_isInvertible hP.1.2.2.1)

theorem exists_isCoordinatePrimitive_coframe : ∃ ph : ℂ → ℂ, IsSmoothNear ph (realFourSpaceToComplexPair x).2 ∧ (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, (K.baseData.baseData σ).phaseDifferential y = fderiv ℝ ph y) ∧
    IsCoordinatePrimitive (K.coframe σ) (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2)) x := by
  obtain ⟨⟨hZ, -, -, ph, hph, hα⟩, -⟩ := id hP
  refine ⟨ph, hph, hα, isSmoothNear_triangularComplexMap hph hZ, ?_, coframe_isInvertible hN hP⟩
  filter_upwards [eventually_nhds_realFourSpaceToComplexPair_snd hα, eventually_nhds_realFourSpaceToComplexPair_snd hph, eventually_nhds_realFourSpaceToComplexPair_snd hZ] with y h1 h2 h3
  rw [(hasFDerivAt_triangularComplexMap (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp))).fderiv, coframe_eq_ofComplexCoords, h1]

theorem isSmoothNear_phaseDifferential : IsSmoothNear (K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair x).2 := by
  obtain ⟨⟨-, -, -, ph, hph, hα⟩, -⟩ := hP
  exact isSmoothNear_congr_eventuallyEq (isSmoothNear_fderiv hph) hα

theorem isSmoothNear_coframe : IsSmoothNear (K.coframe σ) x := by
  have e : K.coframe σ = fun y => ofComplexCoords (firstComplexCoord + (K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord)
      (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) := rfl
  rw [e]
  refine isSmoothNear_ofComplexCoords ?_ ?_
  · filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd (isSmoothNear_phaseDifferential hN hP)] with y h using contDiffAt_const.add (h.clm_comp contDiffAt_const)
  · filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd (isSmoothNear_fderiv hP.1.1)] with y h using h.clm_comp contDiffAt_const

theorem isSmoothNear_widthShiftedCoframe [Fact ProfileJetBounds] : IsSmoothNear (K.widthShiftedCoframe p σ) x := by
  have e : K.widthShiftedCoframe p σ = fun y => ofComplexCoords (firstComplexCoord + ((K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair y).2 + Complex.ofRealCLM ∘L
      (K.widthCutoff p y • fderiv ℝ (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) (realFourSpaceToComplexPair y).2)) ∘L secondComplexCoord)
      (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) := funext fun y => widthShiftedCoframe_eq_ofComplexCoords K p σ y
  have hg : IsSmoothNear (fun w : ℂ => K.widthOfDepth p (K.baseData.depth w)) (realFourSpaceToComplexPair x).2 := by
    have h := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hP.2.2.2).2.1
    have hi : IsSmoothNear (fun w : ℂ => ((p, K.baseData.depth w) : ℝ × ℝ)) (realFourSpaceToComplexPair x).2 := by
      filter_upwards [hP.2.1] with y hy using contDiffAt_const.prodMk hy
    exact UniformDerivBoundsComposition.isSmoothNear_comp (F := fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2)
      (h := fun w : ℂ => ((p, K.baseData.depth w) : ℝ × ℝ)) h hi
  rw [e]
  refine isSmoothNear_ofComplexCoords ?_ ?_
  · filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd (isSmoothNear_phaseDifferential hN hP), isSmoothNear_comp_realFourSpaceToComplexPair_snd (isSmoothNear_fderiv hg), isSmoothNear_widthCutoff hN hP] with y h1 h2 h3
    exact contDiffAt_const.add ((h1.add (contDiffAt_const.clm_comp (h3.smul h2))).clm_comp contDiffAt_const)
  · filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd (isSmoothNear_fderiv hP.1.1)] with y h using h.clm_comp contDiffAt_const

end

theorem eventually_isRegularFibreDataAt {D : HolomorphicFibreData} {z : ℂ} (h : IsRegularFibreDataAt D z) : ∀ᶠ y in 𝓝 z, IsRegularFibreDataAt D y := by
  obtain ⟨hZ, hU, hd, ph, hph, hα⟩ := h
  have hc : ContinuousAt (fun w => (fderiv ℝ D.coord w).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (isSmoothNear_fderiv hZ).self_of_nhds.continuousAt
  have hdet : ∀ᶠ w in 𝓝 z, (fderiv ℝ D.coord w).det ≠ 0 := hc.eventually (isOpen_ne.mem_nhds (det_ne_zero_of_isInvertible hd))
  filter_upwards [hZ.eventually_nhds, hU.eventually_nhds, hdet, hph.eventually_nhds, hα.eventually_nhds]
    with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, ⟨_, (fderiv ℝ D.coord y).coe_toContinuousLinearEquivOfDetNeZero h3⟩, ph, h4, h5⟩

theorem eventually_isRegularPoint_of_isAdmissibleHeightDepth (hP : K.IsRegularPoint p σ x) : ∀ᶠ y in 𝓝 x, K.IsAdmissibleHeightDepth p (BubblingData.height y) (K.baseDepth y) → K.IsRegularPoint p σ y := by
  filter_upwards [eventually_nhds_realFourSpaceToComplexPair_snd (eventually_isRegularFibreDataAt hP.1), eventually_nhds_realFourSpaceToComplexPair_snd hP.2.1.eventually_nhds, eventually_nhds_realFourSpaceToComplexPair_snd hP.2.2.1.eventually_nhds]
    with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem smoothStep_nonneg_and_le_one (s : ℝ) : 0 ≤ smoothStep s ∧ smoothStep s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

theorem interpolationWeight_nonneg_and_le_one : 0 ≤ K.interpolationWeight p x ∧ K.interpolationWeight p x ≤ 1 := by
  have m01 : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 := fun a b ha hb =>
    ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  have hk : 0 ≤ K.neckCutoff p x ∧ K.neckCutoff p x ≤ 1 :=
    m01 _ _ (m01 _ _ (m01 _ _ (smoothStep_nonneg_and_le_one _) (smoothStep_nonneg_and_le_one _)) (smoothStep_nonneg_and_le_one _)) (smoothStep_nonneg_and_le_one _)
  have h := m01 _ _ (smoothStep_nonneg_and_le_one (p + 1)) hk
  show 0 ≤ 1 - smoothStep (p + 1) * K.neckCutoff p x ∧ 1 - smoothStep (p + 1) * K.neckCutoff p x ≤ 1
  constructor <;> linarith [h.1, h.2]

end MonopoleEquations.BlendedMetricSmoothness
