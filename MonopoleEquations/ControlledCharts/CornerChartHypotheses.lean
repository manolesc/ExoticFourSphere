import MonopoleEquations.ControlledCharts.LogBoxDepth
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

structure CornerChartHypotheses (c : ConstantChoice) : Prop where
  admissibleConstants : AdmissibleConstants c
  two_mul_depthThreshold_add_two_le : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth
  radius_pos : 0 < c.radius
  radius_le : c.radius ≤ 1 / 10 ^ 6
  terminalDepth_nonneg : 0 ≤ c.terminalDepth
  cornerCoordinates_spec : ∀ (D : TubeFace) (j : Fin 3),
    (∀ z : ComplexTwoSpace, z.1 ≠ 0 → z.2 ≠ 0 → c.initialDepth + 1 < -(faceMultiplicity D * logNorm z.1) → c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z.2) →
      cornerCoordinates D j z ∈ c.deepLocus D ∧ IsHolomorphicWithSignAt (cornerCoordinates D j) 1 z ∧ IsHolomorphicWithSignAt (cornerChart c.parameters D j) 1 z ∧ cornerChart c.parameters D j z ∈ genericLocus ∧
      tubeLogWeight c.initialDepth D (cornerCoordinates D j z) = -(faceMultiplicity D * logNorm z.1) ∧ endDepth D j (cornerCoordinates D j z).2 = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
      c.depth D (cornerChart c.parameters D j z) = -(faceMultiplicity D * logNorm z.1) ∧ c.depth (neighborFace D j) (cornerChart c.parameters D j z) = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
      (∀ E, E ≠ D → E ≠ neighborFace D j → c.depth E (cornerChart c.parameters D j z) = 0) ∧ (∀ i, i ≠ j → c.neighbourDepth D i (cornerCoordinates D j z).2 = 0) ∧
      ∀ z' : ComplexTwoSpace, cornerCoordinates D j z' = cornerCoordinates D j z → z' = z ∨ z' = -z) ∧
    (∀ p ∈ c.deepLocus D, c.initialDepth + 1 < endDepth D j p.2 → ∃ z : ComplexTwoSpace, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ cornerCoordinates D j z = p ∧
      tubeLogWeight c.initialDepth D p = -(faceMultiplicity D * logNorm z.1) ∧ endDepth D j p.2 = -(neighborFaceMultiplicity D j * logNorm z.2)) ∧
    (∀ u ∈ genericLocus, ∀ E, E ≠ D → 2 * c.initialDepth + 3 ≤ c.depth D u → c.depth E u ≠ 0 → ∃ i, E = neighborFace D i) ∧
    neighborFace D j ≠ D ∧ (∀ i, neighborFace D i = neighborFace D j → i = j) ∧ ∃ j', neighborFace (neighborFace D j) j' = D ∧ cornerInTriangle (neighborFace D j) j' = cornerInTriangle D j
  pullbackPotential_cornerChart_eq : ∀ (D : TubeFace) (j : Fin 3), ∃ κ : ℝ, ∀ (t : ℝ) (z : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 →
    c.terminalDepth + 1 ≤ -(faceMultiplicity D * logNorm z.1) → c.terminalDepth + 1 ≤ -(neighborFaceMultiplicity D j * logNorm z.2) →
    volumeFormPullback (c.potential t) (cornerChart c.parameters D j) z = κ - 2 * logNorm z.1 - 2 * logNorm z.2 + selfInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) +
      selfInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2)) + if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1) + -(neighborFaceMultiplicity D j * logNorm z.2))
        else farInteractionTerm c.lengthOffset t (-(faceMultiplicity D * logNorm z.1)) + farInteractionTerm c.lengthOffset t (-(neighborFaceMultiplicity D j * logNorm z.2))
  tubeChart_holomorphic_off_transitionAnnuli : ∀ D : TubeFace, (∀ p ∈ tubeDomain c.parameters D, p.2 ∉ transitionAnnuli c.parameters → IsHolomorphicWithSignAt (tubeChart c.parameters D) 1 p) ∧
    ∀ w ∈ transitionAnnuli c.parameters, ∀ j, endDepth D j w < depthThreshold c.parameters

lemma eventually_parameters_of_eventually {P : Parameters → Prop} (h : ∀ᶠ k in smallRadiusThenLargeLength, P k) : ∀ᶠ c in constantChoiceFilter, P c.parameters := by
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards [h] with k hk
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hk

theorem eventually_cornerChartHypotheses [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] [Fact CornerChartProperties] [Fact CornerToricForm]
    [Fact TubeChartProperties] : ∀ᶠ c in constantChoiceFilter, CornerChartHypotheses c := by
  filter_upwards [eventually_admissibleConstants, (Fact.out : DepthFunctionProperties), (Fact.out : CornerChartProperties), (Fact.out : CornerToricForm),
    eventually_parameters_of_eventually (Fact.out : TubeChartProperties)] with c hq hdb hcc hct htc
  obtain ⟨-, hs0, -, hr0, hr1, hS2, -, -, hs3, -⟩ := hdb
  refine ⟨hq, hs0, hr0, hr1, ?_, hcc, hct, fun D => (htc D).2⟩
  have := hq.one_le_initialDepth
  linarith

lemma one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  unfold faceMultiplicity; split_ifs <;> norm_num

lemma lt_of_lt_smoothRamp (a b s : ℝ) (hs : 0 ≤ s) (h : s < smoothRamp a b) : s < b := by
  by_contra hc; push Not at hc
  have a1 := Real.smoothTransition.nonneg (b - a)
  have a2 := Real.smoothTransition.le_one (b - a)
  have e : smoothRamp a b = b * smoothStep (b - a) := rfl
  rcases le_or_gt b 0 with hb | hb
  · nlinarith [mul_nonneg (neg_nonneg.2 hb) a1]
  · nlinarith [mul_nonneg hb.le (sub_nonneg.2 a2)]

def firstExpScale (c : ConstantChoice) (D : TubeFace) (z : ComplexTwoSpace) : ℝ := c.lengthOffset + -(faceMultiplicity D * logNorm z.1)
def secondExpScale (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : ℝ := c.lengthOffset + -(neighborFaceMultiplicity D j * logNorm z.2)
def scaledExpChart (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : ComplexTwoSpace → ComplexTwoSpace := diagonalExpChart z (c.radius * firstExpScale c D z) (c.radius * secondExpScale c D j z)
def cornerExpChart (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : ComplexTwoSpace → ComplexTwoSpace := cornerChart c.parameters D j ∘ scaledExpChart c D j z

lemma neg_mul_logNorm_scaledExpChart_fst (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (hz : z.1 ≠ 0) (x : RealFourSpace) :
    -(faceMultiplicity D * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).1) = -(faceMultiplicity D * logNorm z.1) - faceMultiplicity D * c.radius * firstExpScale c D z * x 0 := by
  unfold scaledExpChart; rw [logNorm_diagonalExpChart_fst _ _ _ _ hz]; show _ = _ - _ * _ * _ * (realFourSpaceToComplexPair x).1.re; ring

lemma neg_mul_logNorm_scaledExpChart_snd (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (hz : z.2 ≠ 0) (x : RealFourSpace) :
    -(neighborFaceMultiplicity D j * logNorm (scaledExpChart c D j z (realFourSpaceToComplexPair x)).2) = -(neighborFaceMultiplicity D j * logNorm z.2) - neighborFaceMultiplicity D j * c.radius * secondExpScale c D j z * x 2 := by
  unfold scaledExpChart; rw [logNorm_diagonalExpChart_snd _ _ _ _ hz]; show _ = _ - _ * _ * _ * (realFourSpaceToComplexPair x).2.re; ring

lemma sub_mul_mul_mem_bounds_of_abs_lt_one (A r l m x : ℝ) (hA : 0 ≤ A) (hl : 0 ≤ l) (hr0 : 0 < r) (hr : r ≤ 1 / 10 ^ 6) (hm : 1 ≤ m ∧ m ≤ 2)
    (hx : |x| < 1) : l - m * r * (A + l) * x ≤ l + 2 * r * (A + l) ∧ l / 2 - A / 2 ≤ l - m * r * (A + l) * x := by
  have hm0 : 0 ≤ m := by linarith [hm.1]
  have hAl : 0 ≤ A + l := by linarith
  have hp : 0 ≤ m * r * (A + l) := mul_nonneg (mul_nonneg hm0 hr0.le) hAl
  have h1 : |m * r * (A + l) * x| ≤ 2 * r * (A + l) := by
    rw [abs_mul, abs_of_nonneg hp]
    have h4 : m * r ≤ 2 * r := by nlinarith [hm.2]
    have h5 : m * r * (A + l) ≤ 2 * r * (A + l) := mul_le_mul_of_nonneg_right h4 hAl
    have h6 : m * r * (A + l) * |x| ≤ m * r * (A + l) * 1 := mul_le_mul_of_nonneg_left hx.le hp
    linarith
  have h2 := le_abs_self (m * r * (A + l) * x)
  have h3 := neg_abs_le (m * r * (A + l) * x)
  constructor
  · linarith
  · have : 2 * r * (A + l) ≤ (A + l) / 2 := by nlinarith
    linarith

end MonopoleEquations.CornerChartEstimates
