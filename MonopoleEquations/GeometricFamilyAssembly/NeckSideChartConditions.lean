import MonopoleEquations.GeometricFamilyAssembly.NeckFrameVolumeBound
import MonopoleEquations.GeometricFamilyAssembly.NeckExponentialChart
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing.NeckCharts

structure ConstantChoiceConditions (c : ConstantChoice) : Prop where
  one_le_initialDepth : 1 ≤ c.initialDepth
  initialDepth_le_terminalDepth : c.initialDepth ≤ c.terminalDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  mem_deepLocus_of_initialDepth_lt_neg_logNorm : ∀ D, IsNeckFace D → ∀ p : ComplexTwoSpace, IsNearPlusMinusI p.2 → p.1 ≠ 0 → c.initialDepth + 1 < -logNorm p.1 → p ∈ c.deepLocus D ∧ p ∈ tubeDomain c.parameters D ∧
    c.depth .horizontalNeg (tubeChart c.parameters D p) = 0 ∧ c.depth .horizontalDeck (tubeChart c.parameters D p) = 0 ∧ IsHolomorphicWithSignAt (tubeChart c.parameters D) 1 p
  isSmoothNear_tubeModelPotential : ∀ (t : ℝ) D, 0 ≤ t → ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain t → IsSmoothNear (c.tubeModelPotential t D) p

theorem eventually_parameters_of_eventually {P : Parameters → Prop} (h : ∀ᶠ k in smallRadiusThenLargeLength, P k) : ∀ᶠ c in constantChoiceFilter, P c.parameters :=
  eventually_constantChoiceFilter_iff.mpr (h.mono fun _ hk => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
    .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => hk)
theorem eventually_cutoffRadius_pos_lt : ∀ᶠ k in smallRadiusThenLargeLength, 0 < k.cutoffRadius ∧ k.cutoffRadius < 1 / 1000 := by
  simp only [smallRadiusThenLargeLength, eventually_bind, eventually_map]
  exact (show ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioo (0 : ℝ) (1 / 1000) from Ioo_mem_nhdsGT (by norm_num)).mono
    fun c hc => .of_forall fun _ => hc

theorem eventually_constantChoiceConditions [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact PotentialsSmooth] : ∀ᶠ c in constantChoiceFilter, ConstantChoiceConditions c := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), eventually_parameters_of_eventually (Fact.out : TubeChartProperties), (Fact.out : PotentialsSmooth),
    eventually_parameters_of_eventually eventually_cutoffRadius_pos_lt] with c DB LA TC PS cs
  obtain ⟨-, h1, hA, -, -, h2, -, -, h3, DB⟩ := DB
  have s0 : 1 ≤ depthThreshold c.parameters := by
    have := Real.log_nonneg (show 1 ≤ 10 / c.parameters.cutoffRadius by rw [le_div_iff₀ cs.1]; linarith [cs.2])
    unfold BubbleGluing.depthThreshold; linarith
  have a1 : 1 ≤ c.initialDepth := by linarith
  refine ⟨a1, by linarith, hA, fun D hD p hw h0 hl => ?_, fun t D ht p hp hr =>
    PS.2.2.2 t D ht p hp ((PS.2.1 t ht).2.2.1 hr)⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hw.norm_bounds
  have r := tubeLogWeight_eq_neg_logNorm hD hw s0
  have dp : p ∈ c.deepLocus D := ⟨h0, b4, b5, by rwa [r]⟩
  have dm := ((DB D).2.1 p h0 b4 b5 (by rw [r]; linarith)).1
  obtain ⟨-, n1, n2⟩ := (LA D).2.1 p dp
  have n3 := (n1 2).trans (neighbourDepth_eq_zero c hD hw a1 2)
  refine ⟨dp, dm, ?_, ?_, (TC D).2.1 p dm ?_⟩
  · rcases hD with rfl | rfl
    · exact n2 _ (by decide) (by decide)
    · exact n3
  · rcases hD with rfl | rfl
    · exact n3
    · exact n2 _ (by decide) (by decide)
  · rintro (h | h | h) <;> linarith [h.1, h.2, cs.2]

variable {c : ConstantChoice} {g : GluingData}
def divFirstByExpNegDepth (g : GluingData) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 / g.expNegDepth, p.2)
theorem normalize_divFirstByExpNegDepth {D : TubeFace} (hD : IsNeckFace D) (p : ComplexTwoSpace) : g.fromNormalized D (divFirstByExpNegDepth g p) = p := by
  rcases hD with rfl | rfl <;> exact Prod.ext (div_mul_cancel₀ _ (ofReal_expNegDepth_ne_zero g)) rfl
theorem scaledLogNorm_divFirstByExpNegDepth_fst {p : ComplexTwoSpace} (h : p.1 ≠ 0) : g.scaledLogNorm (divFirstByExpNegDepth g p).1 = (logNorm p.1 + g.depth) / g.heightUnit := by
  simp only [GluingData.scaledLogNorm, divFirstByExpNegDepth, logNorm, norm_div, Complex.norm_real, GluingData.expNegDepth, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Real.log_div (norm_ne_zero_iff.mpr h) (Real.exp_pos _).ne', Real.log_exp]; ring_nf

structure GluingDataAssumptions (g : GluingData) : Prop where
  isAdmissible : g.IsAdmissible
  cutoffProfileProperties : g.CutoffProfileProperties
  normalizedTubeChartProperties : g.NormalizedTubeChartProperties
  fromNormalizedProperties : g.FromNormalizedProperties

theorem normalizedTubeChart_divFirstByExpNegDepth_eq_tubeChart (X : ConstantChoiceConditions c) (a : GluingDataAssumptions g) (hk : g.params = c.parameters) {D : TubeFace} (hD : IsNeckFace D) {p : ComplexTwoSpace} (hw : IsNearPlusMinusI p.2) (h0 : p.1 ≠ 0)
    (h1 : c.initialDepth + 1 < -logNorm p.1) (h2 : -logNorm p.1 < g.depth + 1) :
    divFirstByExpNegDepth g p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (divFirstByExpNegDepth g p) = tubeChart c.parameters D p ∧ tubeChart c.parameters D p ∈ modelFrameRegion c g 2 (2 / 5) ∧
      IsShallow c (3 / 2 * g.depth) (tubeChart c.parameters D p) := by
  obtain ⟨-, dm, l1, l2, -⟩ := X.mem_deepLocus_of_initialDepth_lt_neg_logNorm D hD p hw h0 h1
  have L := a.cutoffProfileProperties.depth_ge
  have d : divFirstByExpNegDepth g p ∈ g.normalizedTubeDomain D := ⟨hw.norm_bounds.2.2.2.1, hw.norm_bounds.2.2.2.2, by rw [normalize_divFirstByExpNegDepth hD, hk]; exact dm⟩
  have e : g.normalizedTubeChart D (divFirstByExpNegDepth g p) = tubeChart c.parameters D p := by rw [GluingData.normalizedTubeChart, normalize_divFirstByExpNegDepth hD, hk]
  have r : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  have m := normalizedTubeChart_mem_middleDomain a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties hD d hw (by
    rw [scaledLogNorm_divFirstByExpNegDepth_fst h0, lt_div_iff₀ r]; unfold GluingData.heightUnit; linarith)
  have am : 0 < sixteenthRoot g.depth := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨d, e, ⟨e ▸ m, ⟨?_, ?_⟩, ?_, Or.inl ?_⟩, ?_, ?_⟩ <;> simp only [l1, l2] <;> linarith

theorem expFirst_fst_ne_zero (z : ComplexTwoSpace) : (expFirst z).1 ≠ 0 := Complex.exp_ne_zero _
theorem gluedExpFirst_fst_ne_zero (z : ComplexTwoSpace) : (gluedExpFirst g z).1 ≠ 0 := by simp [gluedExpFirst, GluingData.normalizedHorizontalGluingMap, expFirst, GluingData.expNegDepth]
theorem expFirst_eq_of_gluedExpFirst_eq {z z' : ComplexTwoSpace} (h : gluedExpFirst g z = gluedExpFirst g z') : expFirst z = expFirst z' := by
  simp only [gluedExpFirst, GluingData.normalizedHorizontalGluingMap, Prod.mk.injEq, div_eq_mul_inv] at h
  have := mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 (ofReal_expNegDepth_ne_zero g))) h.1
  exact Prod.ext (star_injective (inv_injective this)) (star_injective h.2)
theorem horizontalGluingMap_divFirstByExpNegDepth_expFirst (_a : GluingDataAssumptions g) (z : ComplexTwoSpace) : horizontalGluingMap (divFirstByExpNegDepth g (expFirst z)) = divFirstByExpNegDepth g (gluedExpFirst g z) := by
  have q := ofReal_expNegDepth_ne_zero g
  have := expFirst_fst_ne_zero z
  simp only [horizontalGluingMap, divFirstByExpNegDepth, gluedExpFirst, GluingData.normalizedHorizontalGluingMap, map_div₀, Complex.conj_ofReal, Prod.mk.injEq, and_true]
  field_simp

def IsAdmissibleNeckPoint (c : ConstantChoice) (g : GluingData) (b : Bool) (z : ComplexTwoSpace) : Prop := IsNearPlusMinusI z.2 ∧ c.terminalDepth + 2 < -z.1.re ∧ -z.1.re < 2 * g.depth - (c.terminalDepth + 2) ∧
  if b then -z.1.re < g.depth + 1 else g.depth - 1 < -z.1.re
def sideFace (b : Bool) : TubeFace := if b then .horizontal else .horizontalNegDeck
def sideExp (g : GluingData) (b : Bool) : ComplexTwoSpace → ComplexTwoSpace := if b then expFirst else gluedExpFirst g
def sideChart (c : ConstantChoice) (g : GluingData) (b : Bool) : ComplexTwoSpace → ComplexTwoSpace := tubeChart c.parameters (sideFace b) ∘ sideExp g b
theorem IsAdmissibleNeckPoint.sideExp_bounds (_X : ConstantChoiceConditions c) {b : Bool} {z : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g b z) : IsNeckFace (sideFace b) ∧ IsNearPlusMinusI (sideExp g b z).2 ∧ (sideExp g b z).1 ≠ 0 ∧
    c.terminalDepth + 1 < -logNorm (sideExp g b z).1 ∧ -logNorm (sideExp g b z).1 < g.depth + 1 := by
  obtain ⟨hw, h1, h2, h3⟩ := h
  cases b <;> simp only [sideFace, sideExp, if_true, if_false, Bool.false_eq_true] at h3 ⊢
  · refine ⟨Or.inr rfl, hw.conj, gluedExpFirst_fst_ne_zero z, ?_, ?_⟩ <;> rw [logNorm_gluedExpFirst_fst] <;> linarith
  · refine ⟨Or.inl rfl, hw, expFirst_fst_ne_zero z, ?_, ?_⟩ <;> rw [logNorm_expFirst_fst] <;> linarith
theorem IsAdmissibleNeckPoint.normalizedTubeChart_eq_sideChart (X : ConstantChoiceConditions c) (a : GluingDataAssumptions g) (hk : g.params = c.parameters) {b : Bool} {z : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g b z) :
    divFirstByExpNegDepth g (sideExp g b z) ∈ g.normalizedTubeDomain (sideFace b) ∧ g.normalizedTubeChart (sideFace b) (divFirstByExpNegDepth g (sideExp g b z)) = sideChart c g b z ∧
      sideChart c g b z ∈ modelFrameRegion c g 2 (2 / 5) ∧ IsShallow c (3 / 2 * g.depth) (sideChart c g b z) :=
  have ⟨h1, h2, h3, h4, h5⟩ := h.sideExp_bounds X
  NeckCharts.normalizedTubeChart_divFirstByExpNegDepth_eq_tubeChart X a hk h1 h2 h3 (by linarith [X.initialDepth_le_terminalDepth]) h5

theorem relAfterSectors_sideChart_left_right (X : ConstantChoiceConditions c) (a : GluingDataAssumptions g) (hk : g.params = c.parameters) {z : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g true z) (h' : IsAdmissibleNeckPoint c g false z) :
    g.RelAfterSectors ((.middle, true), sideChart c g true z) ((.middle, false), sideChart c g false z) := by
  obtain ⟨d, e, u, -⟩ := h.normalizedTubeChart_eq_sideChart X a hk
  obtain ⟨d', e', u', -⟩ := h'.normalizedTubeChart_eq_sideChart X a hk
  refine Or.inl (Or.inl (Or.inr ⟨_, ((.middle, false), sideChart c g false z), ⟨u.1, rfl⟩, Or.inl (Or.inl ⟨rfl, rfl, rfl, u.1, u'.1, _, d, _, d', e, e', ?_,
    (horizontalGluingMap_divFirstByExpNegDepth_expFirst a z).symm⟩), ⟨u'.1, rfl⟩⟩))
  have r : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [a.cutoffProfileProperties.depth_ge]
  have := h'.2.2.2
  simp only [sideExp, if_true, if_false, Bool.false_eq_true] at this ⊢
  rw [scaledLogNorm_divFirstByExpNegDepth_fst (expFirst_fst_ne_zero z), logNorm_expFirst_fst, div_lt_one r]; unfold GluingData.heightUnit; linarith [a.cutoffProfileProperties.depth_ge]

theorem expFirst_eq_of_relAfterSectors_sideChart (X : ConstantChoiceConditions c) (a : GluingDataAssumptions g) (hk : g.params = c.parameters) {b b' l l' : Bool} {z z' : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g b z)
    (h' : IsAdmissibleNeckPoint c g b' z') (r : g.RelAfterSectors ((.middle, l), sideChart c g b z) ((.middle, l'), sideChart c g b' z')) : expFirst z = expFirst z' := by
  obtain ⟨d, e, -⟩ := h.normalizedTubeChart_eq_sideChart X a hk
  obtain ⟨d', e', -⟩ := h'.normalizedTubeChart_eq_sideChart X a hk
  have w := h.sideExp_bounds X; have w' := h'.sideExp_bounds X
  have nzi : ∀ {p p' : ComplexTwoSpace}, divFirstByExpNegDepth g p = divFirstByExpNegDepth g p' → p = p' := fun {p p'} h => by
    rw [← normalize_divFirstByExpNegDepth (g := g) (Or.inl rfl) p, h, normalize_divFirstByExpNegDepth (Or.inl rfl)]
  have same : ∀ {b : Bool} {y y' : ComplexTwoSpace}, divFirstByExpNegDepth g (sideExp g b y) = divFirstByExpNegDepth g (sideExp g b y') → expFirst y = expFirst y' := fun {b y y'} h => by
    cases b
    · exact expFirst_eq_of_gluedExpFirst_eq (nzi h)
    · exact nzi h
  rcases eq_or_pairGluingSymm_of_relAfterSectors_of_isNeckPoint a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties rfl ⟨_, w.1, _, d, w.2.1, e⟩ r with q | q
  · obtain ⟨q1, q2⟩ := eq_of_normalizedTubeChart_eq a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties w.1 d w.2.1 d' (e'.trans ((congrArg Prod.snd q).symm.trans e.symm))
    have : b' = b := by cases b <;> cases b' <;> simp [sideFace] at q1 ⊢
    subst this; exact (same q2).symm
  · obtain ⟨-, ⟨q0, q1, q2⟩ | ⟨q0, p', q1, q3, q2⟩⟩ := horizontalGluingMap_of_pairGluingSymm a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties w.1 d w.2.1 e q
    · obtain ⟨q4, q5⟩ := eq_of_normalizedTubeChart_eq a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties w'.1 d' w'.2.1 q1 (q2.trans e'.symm)
      obtain rfl : b = true := by cases b <;> simp [sideFace] at q0 ⊢
      obtain rfl : b' = false := by cases b' <;> simp [sideFace] at q4 ⊢
      exact same (b := false) ((horizontalGluingMap_divFirstByExpNegDepth_expFirst a z).symm.trans q5)
    · obtain ⟨q4, q5⟩ := eq_of_normalizedTubeChart_eq a.isAdmissible a.cutoffProfileProperties a.normalizedTubeChartProperties w'.1 d' w'.2.1 q1 (q2.trans e'.symm)
      obtain rfl : b = false := by cases b <;> simp [sideFace] at q0 ⊢
      obtain rfl : b' = true := by cases b' <;> simp [sideFace] at q4 ⊢
      subst q5
      exact (same (b := false) ((horizontalGluingMap_divFirstByExpNegDepth_expFirst a z').symm.trans q3)).symm

theorem isHolomorphicWithSignAt_sideExp (b : Bool) (z : ComplexTwoSpace) : IsHolomorphicWithSignAt (sideExp g b) (boolSign (!b)) z := by
  cases b
  · exact isHolomorphicWithSignAt_gluedExpFirst g z
  · exact isHolomorphicWithSignAt_expFirst z

theorem frameChangeDerivative_sideChart_of_mem_neckRegion [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] [Fact FaceSymmetryProperties] [Fact CarriesFrameFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties]
    [Fact OrthogonalComplexStructureFacts] [Fact NeckPotentialBounds] (X : ConstantChoiceConditions c) (a : GluingDataAssumptions g) (hk : g.params = c.parameters) {e : Frame} {f : RealFourSpace → ℝ} {C : ℝ}
    (G : GluedFrameData c g e f C) {b : Bool} {z : ComplexTwoSpace} (h : IsAdmissibleNeckPoint c g b z) (hW : complexPairToRealFourSpace z ∈ neckSlabRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset)) :
    IsSmoothNear (realMapOfComplexPairMap (sideChart c g b)) (complexPairToRealFourSpace z) ∧
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame (neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset))) e (realMapOfComplexPairMap (sideChart c g b)) (complexPairToRealFourSpace z)) True ∧
      complexStructureSign (frameChangeDerivative (potentialFrame (neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset))) e (realMapOfComplexPairMap (sideChart c g b)) (complexPairToRealFourSpace z)) = boolSign (!b) := by
  obtain ⟨-, -, u, sh⟩ := h.normalizedTubeChart_eq_sideChart X a hk
  obtain ⟨w1, w2, w3, w4, -⟩ := h.sideExp_bounds X
  obtain ⟨dp, -, -, -, hol⟩ := X.mem_deepLocus_of_initialDepth_lt_neg_logNorm _ w1 _ w2 w3 (by linarith [X.initialDepth_le_terminalDepth])
  have L := a.cutoffProfileProperties.depth_ge
  have reg := G.mem_potentialDomain_of_isShallow _ u.1 sh
  have an : AnalyticAt ℂ (tubeChart c.parameters (sideFace b)) (sideExp g b z) := by
    rcases hol with h | h
    · exact h.2.1
    · norm_num at h
  obtain ⟨m1, m2⟩ := G.carries_tubeModel_of_deep _ _ dp reg (Or.inr ⟨by rwa [tubeLogWeight_eq_neg_logNorm w1 w2 X.one_le_initialDepth], an⟩)
  obtain ⟨op, np⟩ := (Fact.out : NeckPotentialBounds) c.lengthOffset (2 * g.depth + 2 * c.lengthOffset)
  obtain ⟨LE, hE, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have ev : ∀ᶠ y in 𝓝 z, complexPairToRealFourSpace y ∈ neckSlabRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) :=
    (hE ▸ LE.continuous.continuousAt : ContinuousAt complexPairToRealFourSpace z).eventually (op.mem_nhds hW)
  refine frameChangeDerivative_comp_of_eq_pullbackPotential (κ := loopLogConstant c.lengthOffset (2 * g.depth + 2 * c.lengthOffset)) (isHolomorphicWithSignAt_sideExp b z)
    (X.isSmoothNear_tubeModelPotential _ _ (by unfold scaleParameter; have := X.one_le_lengthOffset; positivity) _ dp reg) (np _ hW).1 (ev.mono fun y hy => ?_) m1 m2
  have := neckPotential_add_eq_pullbackPotential c g X.one_le_initialDepth (by linarith [X.one_le_initialDepth, X.initialDepth_le_terminalDepth]) (by linarith [X.one_le_lengthOffset]) (by linarith) hy
  cases b
  · exact this.2
  · exact this.1
end MonopoleEquations.BubbleGluing.NeckCharts
