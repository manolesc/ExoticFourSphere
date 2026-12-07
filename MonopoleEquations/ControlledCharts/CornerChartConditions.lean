import MonopoleEquations.ControlledCharts.CornerAdjacentFacesOverlap
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

def CornerChartConditions (c : ConstantChoice) : Prop := ∀ (D : TubeFace) (j : Fin 3),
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

def TubeDepthConditions (c : ConstantChoice) : Prop := ∀ D : TubeFace,
  (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
  ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}

def DepthFunctionConditions (c : ConstantChoice) : Prop := TubeAtlas c.parameters ∧ 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth ∧ 1 ≤ c.lengthOffset ∧ 0 < c.radius ∧ c.radius ≤ 1 / 10 ^ 6 ∧
  2 * c.initialDepth + 4 ≤ c.depthBound ∧ 0 < c.smallRadius ∧ c.smallRadius ≤ 1 ∧ 4 * c.depthBound ≤ c.terminalDepth ∧ ∀ D : TubeFace,
  (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
  (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
    p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
  (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
  (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
  ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p

def CornerDensityDecompositionAt (k : Parameters) (D : TubeFace) (j : Fin 3) (Rc : ComplexTwoSpace → ℝ) (z : ComplexTwoSpace) : Prop := z.1 ≠ 0 → z.2 ≠ 0 →
  pantsEndLogDensity D j (cornerCoordinates D j z).2 = Rc (0, z.2) ∧
  tubeLogDensityRatio k D (cornerCoordinates D j z) = Rc z - Rc (0, z.2) ∧ extendByZero k (neighborFace D j) (tubeLogDensityRatio k (neighborFace D j)) (cornerChart k D j z) = Rc z - Rc (z.1, 0) ∧
  ∀ j', neighborFace (neighborFace D j) j' = D → extendByZero k (neighborFace D j) (fun p => pantsEndLogDensity (neighborFace D j) j' p.2) (cornerChart k D j z) = Rc (z.1, 0)

theorem cornerChartProperties_iff_eventually : CornerChartProperties ↔ ∀ᶠ c in constantChoiceFilter, CornerChartConditions c := Iff.rfl
theorem tubeDepthProperties_iff_eventually : TubeDepthProperties ↔ ∀ᶠ c in constantChoiceFilter, TubeDepthConditions c := Iff.rfl
theorem depthFunctionProperties_iff_eventually : DepthFunctionProperties ↔ ∀ᶠ c in constantChoiceFilter, DepthFunctionConditions c := Iff.rfl

theorem one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  unfold faceMultiplicity; split_ifs <;> norm_num

theorem exists_cornerChart_eq_of_terminalDepth_le_depth (c : ConstantChoice) (hCor : CornerChartConditions c) (hLam : TubeDepthConditions c) (hDep : DepthFunctionConditions c) (hs1 : 0 ≤ c.initialDepth)
    (D : TubeFace) (j : Fin 3) (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (h1 : c.terminalDepth ≤ c.depth D u) (h2 : c.depthBound < c.depth (neighborFace D j) u) :
    ∃ z : ComplexTwoSpace, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ cornerChart c.parameters D j z = u ∧ c.depth D u = -(faceMultiplicity D * logNorm z.1) ∧
      c.depth (neighborFace D j) u = -(neighborFaceMultiplicity D j * logNorm z.2) ∧ c.initialDepth + 1 < -(faceMultiplicity D * logNorm z.1) ∧
      c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z.2) := by
  obtain ⟨-, -, hA, -, -, hS2s, -, -, hs3S, -⟩ := hDep
  obtain ⟨hc1, hc2, -, -, -, -⟩ := hCor D j
  obtain ⟨p, hp, hpu⟩ := ((hLam D).1 u hu).2.2.1 (by linarith)
  obtain ⟨hlp, hlbp, -⟩ := (hLam D).2.1 p hp
  have hbd : c.initialDepth + 1 < endDepth D j p.2 := by
    have e : c.depth (neighborFace D j) u = smoothRamp c.initialDepth (endDepth D j p.2) := by rw [← hpu, hlbp j]; rfl
    rw [e, smoothRamp] at h2
    by_contra hcon
    push_neg at hcon
    have st0 := Real.smoothTransition.nonneg (endDepth D j p.2 - c.initialDepth)
    have st1 := Real.smoothTransition.le_one (endDepth D j p.2 - c.initialDepth)
    rcases le_or_gt (endDepth D j p.2) 0 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h st0
      linarith
    · have := mul_le_mul_of_nonneg_left st1 h.le
      linarith
  obtain ⟨z, hz1, hz2, hcm, hraw, hbdz⟩ := hc2 p hp hbd
  have hco : cornerChart c.parameters D j z = u := by simp only [cornerChart, Function.comp, hcm, hpu]
  have hlD : c.depth D u = -(faceMultiplicity D * logNorm z.1) := by rw [← hpu, hlp, hraw]
  have cnd1 : c.initialDepth + 1 < -(faceMultiplicity D * logNorm z.1) := by rw [← hlD]; linarith
  have cnd2 : c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z.2) := by rw [← hbdz]; exact hbd
  obtain ⟨-, -, -, -, -, -, -, hlE', -⟩ := hc1 z hz1 hz2 cnd1 cnd2
  exact ⟨z, hz1, hz2, hco, hlD, by rw [← hco]; exact hlE', cnd1, cnd2⟩

theorem eventually_ne_zero_and_lt_neg_mul_logNorm {z : ComplexTwoSpace} (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {s m m' δ : ℝ} (c1 : s < -(m * logNorm z.1))
    (c2 : s < -(m' * logNorm z.2)) (hn : ‖z‖ < δ) :
    ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 ∧ z'.2 ≠ 0 ∧ s < -(m * logNorm z'.1) ∧ s < -(m' * logNorm z'.2) ∧ ‖z'‖ < δ := by
  have k1 : ContinuousAt (fun z' : ComplexTwoSpace => -(m * logNorm z'.1)) z := by
    unfold logNorm
    exact (continuousAt_const.mul ((continuous_fst.norm.continuousAt).log (norm_ne_zero_iff.mpr hz1))).neg
  have k2 : ContinuousAt (fun z' : ComplexTwoSpace => -(m' * logNorm z'.2)) z := by
    unfold logNorm
    exact (continuousAt_const.mul ((continuous_snd.norm.continuousAt).log (norm_ne_zero_iff.mpr hz2))).neg
  filter_upwards [continuousAt_fst.eventually_ne hz1, continuousAt_snd.eventually_ne hz2,
    Filter.Tendsto.eventually_const_lt c1 k1, Filter.Tendsto.eventually_const_lt c2 k2,
    Filter.Tendsto.eventually_lt_const hn continuous_norm.continuousAt] with z' a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

theorem overlapCorrection_cornerChart_eq (c : ConstantChoice) (hCor : CornerChartConditions c) (hDep : DepthFunctionConditions c) (hs1 : 0 ≤ c.initialDepth) (D : TubeFace) (j : Fin 3)
    {Rc : ComplexTwoSpace → ℝ} {δ : ℝ} (hId : ∀ z : ComplexTwoSpace, ‖z‖ < δ → CornerDensityDecompositionAt c.parameters D j Rc z) (z' : ComplexTwoSpace)
    (a1 : z'.1 ≠ 0) (a2 : z'.2 ≠ 0) (a3 : c.initialDepth + 1 < -(faceMultiplicity D * logNorm z'.1))
    (a4 : c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z'.2)) (a5 : ‖z'‖ < δ) :
    c.overlapCorrection (cornerChart c.parameters D j z') = smoothStep (-(faceMultiplicity D * logNorm z'.1) - c.terminalDepth) * (Rc z' - Rc (0, z'.2)) +
      smoothStep (-(neighborFaceMultiplicity D j * logNorm z'.2) - c.terminalDepth) * (Rc z' - Rc (z'.1, 0)) -
      smoothStep (-(faceMultiplicity D * logNorm z'.1) - c.terminalDepth) * (smoothStep (-(neighborFaceMultiplicity D j * logNorm z'.2) - c.terminalDepth) *
        (Rc z' - Rc (z'.1, 0) - Rc (0, z'.2))) := by
  obtain ⟨-, -, hA, -, -, hS2s, -, -, hs3S, hDD⟩ := hDep
  obtain ⟨-, hdom, -, -, -, hext⟩ := hDD D
  obtain ⟨hc1, -, -, -, hu1, j', hj', -⟩ := hCor D j
  have hne : ∀ (D' : TubeFace) i, neighborFace D' i ≠ D' := fun D' i => (hCor D' i).2.2.2.1
  have hu2 : ∀ i, neighborFace (neighborFace D j) i = neighborFace (neighborFace D j) j' → i = j' := (hCor (neighborFace D j) j').2.2.2.2.1
  obtain ⟨hD', -, -, -, -, -, l1, l2, l0, -⟩ := hc1 z' a1 a2 a3 a4
  obtain ⟨i1, i2, i3, i4⟩ := hId z' a5 a1 a2
  have hdm : cornerCoordinates D j z' ∈ tubeDomain c.parameters D := (hdom _ hD'.1 hD'.2.1 hD'.2.2.1 (by linarith [hD'.2.2.2])).1
  have e1 : extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (cornerChart c.parameters D j z') = tubeLogDensityRatio c.parameters D (cornerCoordinates D j z') := hext _ _ hdm
  have e2 : extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) (cornerChart c.parameters D j z') = pantsEndLogDensity D j (cornerCoordinates D j z').2 := hext _ _ hdm
  rw [overlapCorrection_eq_of_two_adjacent_faces c D j j' _ hne hu1 hj' hu2 l0 (by linarith), e1, e2, i2, i1, i3, i4 j' hj', ConstantChoice.depthCutoff, ConstantChoice.depthCutoff,
    l1, l2]
  ring

end MonopoleEquations.CornerOverlapCorrection
