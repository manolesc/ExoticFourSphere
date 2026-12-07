import MonopoleEquations.NeckMetricEstimates.FoldReflectionCoframeIdentities
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

section
variable {A B E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSmoothNear_comp {g : A → B} {f : E → A} {x : E} (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) : IsSmoothNear (g ∘ f) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  filter_upwards [hc.tendsto.eventually hg, hf] with y h1 h2 using h1.comp y h2

theorem differentiableAt_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) : DifferentiableAt ℝ f x :=
  h.self_of_nhds.differentiableAt (by simp)

theorem isSmoothNear_continuousLinearMap (L : A →L[ℝ] B) (x : A) : IsSmoothNear L x := Filter.Eventually.of_forall fun _ => L.contDiff.contDiffAt
end

section
variable (K : BubblingData) (σ : ℝ)
def foldPrimitiveFirstCoord (y : RealFourSpace) : ℂ := (realFourSpaceToComplexPair y).1 + ((-(K.baseDepth y) / 2 : ℝ) : ℂ)
def foldPrimitiveSecondCoord (y : RealFourSpace) : ℂ := (K.baseData.baseData σ).coord (secondComplexCoord y)
def foldPrimitive (y : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace (foldPrimitiveFirstCoord K y, foldPrimitiveSecondCoord K σ y)
def negHalfBaseDepth (v : ℂ) : ℂ := ((-(K.baseData.depth v) / 2 : ℝ) : ℂ)
end

variable {K : BubblingData}

theorem baseDepth_eq_comp_secondComplexCoord : K.baseDepth = K.baseData.depth ∘ secondComplexCoord := by
  funext y; simp [BubblingData.baseDepth, secondComplexCoord_apply]

theorem foldPrimitiveFirstCoord_eq : foldPrimitiveFirstCoord K = fun y => firstComplexCoord y + negHalfBaseDepth K (secondComplexCoord y) := by
  funext y; simp [foldPrimitiveFirstCoord, negHalfBaseDepth, firstComplexCoord_apply, secondComplexCoord_apply, BubblingData.baseDepth]

theorem isSmoothNear_negHalfBaseDepth {v : ℂ} (h : IsSmoothNear K.baseData.depth v) : IsSmoothNear (negHalfBaseDepth K) v := by
  have : negHalfBaseDepth K = ⇑Complex.ofRealCLM ∘ fun u => -(K.baseData.depth u) / 2 := by funext u; simp [negHalfBaseDepth]
  rw [this]
  refine isSmoothNear_comp (isSmoothNear_continuousLinearMap _ _) ?_
  filter_upwards [h] with u hu using (hu.neg).div_const 2

theorem isSmoothNear_foldPrimitiveFirstCoord {y : RealFourSpace} (h : IsSmoothNear K.baseData.depth (secondComplexCoord y)) : IsSmoothNear (foldPrimitiveFirstCoord K) y := by
  rw [foldPrimitiveFirstCoord_eq]
  have h2 : IsSmoothNear (negHalfBaseDepth K ∘ secondComplexCoord) y := isSmoothNear_comp (isSmoothNear_negHalfBaseDepth h) (isSmoothNear_continuousLinearMap _ _)
  filter_upwards [h2] with w hw using firstComplexCoord.contDiff.contDiffAt.add hw

theorem fderiv_foldPrimitiveFirstCoord {y : RealFourSpace} (h : IsSmoothNear K.baseData.depth (secondComplexCoord y)) :
    fderiv ℝ (foldPrimitiveFirstCoord K) y = firstComplexCoord + fderiv ℝ (negHalfBaseDepth K) (secondComplexCoord y) ∘L secondComplexCoord := by
  rw [foldPrimitiveFirstCoord_eq]
  exact (firstComplexCoord.hasFDerivAt.add ((differentiableAt_of_isSmoothNear (isSmoothNear_negHalfBaseDepth h)).hasFDerivAt.comp y secondComplexCoord.hasFDerivAt)).fderiv

theorem fderiv_foldPrimitiveSecondCoord {σ : ℝ} {y : RealFourSpace} (h : DifferentiableAt ℝ (K.baseData.baseData σ).coord (secondComplexCoord y)) :
    fderiv ℝ (foldPrimitiveSecondCoord K σ) y = fderiv ℝ (K.baseData.baseData σ).coord (secondComplexCoord y) ∘L secondComplexCoord :=
  (h.hasFDerivAt.comp y secondComplexCoord.hasFDerivAt).fderiv

theorem isSmoothNear_foldPrimitiveSecondCoord {σ : ℝ} {y : RealFourSpace} (h : IsSmoothNear (K.baseData.baseData σ).coord (secondComplexCoord y)) : IsSmoothNear (foldPrimitiveSecondCoord K σ) y :=
  isSmoothNear_comp h (isSmoothNear_continuousLinearMap _ _)

theorem isSmoothNear_baseDepth {y : RealFourSpace} (h : IsSmoothNear K.baseData.depth (secondComplexCoord y)) : IsSmoothNear K.baseDepth y := by
  rw [baseDepth_eq_comp_secondComplexCoord]; exact isSmoothNear_comp h (isSmoothNear_continuousLinearMap _ _)

theorem coframe_eq_ofComplexCoords_fderiv {D : ℝ × ℝ → ℂ} {CB σ : ℝ} (hB : BaseGeometry K.constants K.gluing D K.baseData CB) (hd : K.baseData.deformationTime ≤ σ) {y : RealFourSpace}
    (hz : (realFourSpaceToComplexPair y).2 ∈ K.gluing.cuspComplement) (hb : IsSmoothNear K.baseData.depth (secondComplexCoord y)) (hZ : DifferentiableAt ℝ (K.baseData.baseData σ).coord (secondComplexCoord y)) :
    K.coframe σ y = ofComplexCoords (fderiv ℝ (foldPrimitiveFirstCoord K) y) (fderiv ℝ (foldPrimitiveSecondCoord K σ) y) := by
  rw [fderiv_foldPrimitiveFirstCoord hb, fderiv_foldPrimitiveSecondCoord hZ, BubblingData.coframe, hB.form_eq_fderiv_neg_half_depth σ hd _ hz, ← secondComplexCoord_apply]
  rfl

theorem widthShiftedCoframe_eq_ofComplexCoords_fderiv {D : ℝ × ℝ → ℂ} {CB σ : ℝ} (hB : BaseGeometry K.constants K.gluing D K.baseData CB) (hd : K.baseData.deformationTime ≤ σ) (p : ℝ) {y : RealFourSpace}
    (hz : (realFourSpaceToComplexPair y).2 ∈ K.gluing.cuspComplement) (hb : IsSmoothNear K.baseData.depth (secondComplexCoord y)) (hZ : DifferentiableAt ℝ (K.baseData.baseData σ).coord (secondComplexCoord y)) :
    K.widthShiftedCoframe p σ y = ofComplexCoords (fderiv ℝ (foldPrimitiveFirstCoord K) y + Complex.ofRealCLM ∘L (K.widthCutoff p y • fderiv ℝ (K.widthAt p) y))
      (fderiv ℝ (foldPrimitiveSecondCoord K σ) y) := by
  rw [BubblingData.widthShiftedCoframe, coframe_eq_ofComplexCoords_fderiv hB hd hz hb hZ, ofComplexCoords_add, add_zero, add_comm (fderiv ℝ (foldPrimitiveFirstCoord K) y)]

theorem eventually_nhds_comp_secondComplexCoord {P : ℂ → Prop} {y : RealFourSpace} (h : ∀ᶠ v in 𝓝 (realFourSpaceToComplexPair y).2, P v) : ∀ᶠ w in 𝓝 y, P (realFourSpaceToComplexPair w).2 := by
  rw [← secondComplexCoord_apply] at h
  have := secondComplexCoord.continuous.continuousAt.tendsto.eventually h
  filter_upwards [this] with w hw; rwa [← secondComplexCoord_apply]

theorem fderiv_foldPrimitive {σ : ℝ} {w : RealFourSpace} (h1 : IsSmoothNear K.baseData.depth (secondComplexCoord w)) (h2 : IsSmoothNear (K.baseData.baseData σ).coord (secondComplexCoord w)) :
    fderiv ℝ (foldPrimitive K σ) w = ofComplexCoords (fderiv ℝ (foldPrimitiveFirstCoord K) w) (fderiv ℝ (foldPrimitiveSecondCoord K σ) w) :=
  (hasFDerivAt_complexPairToRealFourSpace (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveFirstCoord h1)).hasFDerivAt (differentiableAt_of_isSmoothNear (isSmoothNear_foldPrimitiveSecondCoord h2)).hasFDerivAt).fderiv

theorem isCoordinatePrimitive_foldPrimitive [Fact CoframeSpec] {D : ℝ × ℝ → ℂ} {CB σ p : ℝ} (hN : K.NumericalHypotheses) (hB : BaseGeometry K.constants K.gluing D K.baseData CB)
    (hd : K.baseData.deformationTime ≤ σ) {y : RealFourSpace} (hPt : K.IsRegularPoint p σ y) (hz : (realFourSpaceToComplexPair y).2 ∈ K.gluing.cuspComplement) : IsCoordinatePrimitive (K.coframe σ) (foldPrimitive K σ) y := by
  obtain ⟨⟨ph, -, -, hPr⟩, -⟩ := (Fact.out : CoframeSpec) K p σ y hN hPt
  have hInv := hPr.2.2
  obtain ⟨hReg, hbe, -, -⟩ := hPt
  have hb' : ∀ᶠ w in 𝓝 y, IsSmoothNear K.baseData.depth (secondComplexCoord w) := by
    filter_upwards [eventually_nhds_comp_secondComplexCoord hbe.eventually_nhds] with w hw; rwa [secondComplexCoord_apply]
  have hZ' : ∀ᶠ w in 𝓝 y, IsSmoothNear (K.baseData.baseData σ).coord (secondComplexCoord w) := by
    filter_upwards [eventually_nhds_comp_secondComplexCoord hReg.1.eventually_nhds] with w hw; rwa [secondComplexCoord_apply]
  have hzZB : ∀ᶠ w in 𝓝 y, (realFourSpaceToComplexPair w).2 ∈ K.gluing.cuspComplement := eventually_nhds_comp_secondComplexCoord (hB.isOpen_cuspComplement.mem_nhds hz)
  refine ⟨?_, ?_, hInv⟩
  · filter_upwards [hb', hZ'] with w h1 h2
    exact contDiffAt_complexPairToRealFourSpace (isSmoothNear_foldPrimitiveFirstCoord h1).self_of_nhds (isSmoothNear_foldPrimitiveSecondCoord h2).self_of_nhds
  · filter_upwards [hb', hZ', hzZB] with w h1 h2 h3
    rw [coframe_eq_ofComplexCoords_fderiv hB hd h3 h1 (differentiableAt_of_isSmoothNear h2), fderiv_foldPrimitive h1 h2]

theorem isSmoothNear_widthAt_of_isRegularPoint [Fact ProfileJetBounds] (hN : K.NumericalHypotheses) {p σ : ℝ} {y : RealFourSpace} (hPt : K.IsRegularPoint p σ y) : IsSmoothNear (K.widthAt p) y := by
  have hP := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hPt.2.2.2).2.1
  have hbe : IsSmoothNear K.baseDepth y := isSmoothNear_baseDepth (by rw [secondComplexCoord_apply]; exact hPt.2.1)
  have : K.widthAt p = (fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) ∘ fun w => (p, K.baseDepth w) := rfl
  rw [this]
  refine isSmoothNear_comp hP ?_
  filter_upwards [hbe] with w hw using contDiffAt_const.prodMk hw

theorem isSmoothNear_height (y : RealFourSpace) : IsSmoothNear BubblingData.height y := by
  have : BubblingData.height = fun w : RealFourSpace => -(piLpProj ℝ (0 : Fin 4) w) := rfl
  rw [this]
  exact Filter.Eventually.of_forall fun _ => (piLpProj ℝ (0 : Fin 4)).contDiff.contDiffAt.neg

theorem isSmoothNear_shiftedHeight {y : RealFourSpace} (h : IsSmoothNear K.baseDepth y) : IsSmoothNear K.shiftedHeight y := by
  filter_upwards [isSmoothNear_height y, h] with w h1 h2 using h1.add (h2.div_const 2)

theorem isSmoothNear_foldMap {p : ℝ} {r : ℂ → ℂ} {y : RealFourSpace} (hM : IsSmoothNear (K.widthAt p) y) (hb : IsSmoothNear K.baseDepth y) (hr : IsSmoothNear r (secondComplexCoord y)) :
    IsSmoothNear (K.foldMap p r) y := by
  have e : K.foldMap p r = fun w => complexPairToRealFourSpace (Complex.ofRealCLM (-(K.widthAt p w - K.baseDepth w - BubblingData.height w)) +
      Complex.ofRealCLM (piLpProj ℝ (1 : Fin 4) w) * Complex.I, (r ∘ secondComplexCoord) w) := by
    funext w; simp [BubblingData.foldMap, BubblingData.oppositeHeight, secondComplexCoord_apply]
  rw [e]
  have hr' : IsSmoothNear (r ∘ secondComplexCoord) y := isSmoothNear_comp hr (isSmoothNear_continuousLinearMap _ _)
  filter_upwards [hM, hb, isSmoothNear_height y, hr'] with w h1 h2 h3 h4
  refine contDiffAt_complexPairToRealFourSpace ?_ h4
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w ((h1.sub h2).sub h3).neg).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp w (piLpProj ℝ (1 : Fin 4)).contDiff.contDiffAt).mul contDiffAt_const)

structure IsFoldZonePoint (K : BubblingData) (p σ : ℝ) (r : ℂ → ℂ) (a : ℂ) (w : RealFourSpace) : Prop where
  mem_gluingRegion : w ∈ K.gluingRegion p
  foldMap_mem_gluingRegion : K.foldMap p r w ∈ K.gluingRegion p
  isReflection : K.gluing.IsReflection (realFourSpaceToComplexPair w).2 (r (realFourSpaceToComplexPair w).2)
  coord_reflection_eq : (K.baseData.baseData σ).coord (r (realFourSpaceToComplexPair w).2) = -conj ((K.baseData.baseData σ).coord (realFourSpaceToComplexPair w).2) + a
  isSmoothNear_reflection : IsSmoothNear r (realFourSpaceToComplexPair w).2

structure FoldZonePointProperties (K : BubblingData) (p σ : ℝ) (r : ℂ → ℂ) (w : RealFourSpace) : Prop where
  depth_reflection_eq : K.baseData.depth (r (realFourSpaceToComplexPair w).2) = K.baseDepth w
  logDensity_reflection_eq : (K.baseData.baseData σ).logDensity (r (realFourSpaceToComplexPair w).2) = (K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair w).2
  isRegularPoint : K.IsRegularPoint p σ w
  isRegularPoint_foldMap : K.IsRegularPoint p σ (K.foldMap p r w)
  widthAt_pos : 0 < K.widthAt p w
  two_mul_kappa_mul_depth_le_height : 2 * K.kappa * K.gluing.depth ≤ BubblingData.height w
  two_mul_kappa_mul_depth_le_oppositeHeight : 2 * K.kappa * K.gluing.depth ≤ K.oppositeHeight p w
  baseDepth_nonneg : 0 ≤ K.baseDepth w
  one_le_height_div_widthAt_div_kappa_sub_one : 1 ≤ BubblingData.height w / K.widthAt p w / K.kappa - 1
  one_le_oppositeHeight_div_widthAt_div_kappa_sub_one : 1 ≤ K.oppositeHeight p w / K.widthAt p w / K.kappa - 1

theorem foldZonePointProperties_of_isFoldZonePoint [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] {D : ℝ × ℝ → ℂ} {CB p σ : ℝ} {r : ℂ → ℂ} {a : ℂ}
    (hH : K.StandingHypotheses D CB) (hd : K.baseData.deformationTime ≤ σ) {w : RealFourSpace} (hg : IsFoldZonePoint K p σ r a w) : FoldZonePointProperties K p σ r w := by
  have hN : K.NumericalHypotheses := hH.1
  have hB : BaseGeometry K.constants K.gluing D K.baseData CB := hH.2.2.2.2.2.2.2
  have hz : (realFourSpaceToComplexPair w).2 ∈ K.gluing.cuspComplement := hg.mem_gluingRegion.1
  have hbR := hB.depth_eq_of_isReflection _ hz _ hg.isReflection
  have hpt := (Fact.out : StandingHypothesesConsequences) K D CB hH |>.2 p σ w hg.mem_gluingRegion
  have hptf := (Fact.out : StandingHypothesesConsequences) K D CB hH |>.2 p σ _ hg.foldMap_mem_gluingRegion
  have hb : K.baseData.depth (r (realFourSpaceToComplexPair w).2) = K.baseDepth w := hbR.2
  have hU := ((hB.potential_eq_of_isReflection σ hd _ hz _ hg.isReflection).1)
  obtain ⟨-, hb0, hbL, -⟩ := hpt.2.2.2
  have hML := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hpt.2.2.2).2.2.1
  have hX2 : K.shiftedHeight w < 11 / 20 * K.widthAt p w := hg.mem_gluingRegion.2.2
  have hX1 := hg.foldMap_mem_gluingRegion.2.2
  rw [shiftedHeight_foldMap hb, widthAt_foldMap hb] at hX1
  simp only [BubblingData.shiftedHeight] at hX1 hX2
  obtain ⟨hM0, h1, h2, h3, k1, k2⟩ := foldZone_bounds_of_numericalHypotheses hN (M := K.widthAt p w) (ah := BubblingData.height w) hML hb0 hbL
    (by linarith) (by linarith)
  exact ⟨hb, hU, hpt, hptf, hM0, by linarith, by simp only [BubblingData.oppositeHeight]; linarith, hb0, k1, k2⟩

end MonopoleEquations.FoldReflection
