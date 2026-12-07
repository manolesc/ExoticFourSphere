import MonopoleEquations.ControlledCharts.QuadraticFormDomination
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

def TubeDepthPropertiesFor (c : ConstantChoice) : Prop := ∀ D : TubeFace,
  (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
  ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}

def DepthFunctionPropertiesFor (c : ConstantChoice) : Prop := TubeAtlas c.parameters ∧ 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth ∧ 1 ≤ c.lengthOffset ∧ 0 < c.radius ∧ c.radius ≤ 1 / 10 ^ 6 ∧
  2 * c.initialDepth + 4 ≤ c.depthBound ∧ 0 < c.smallRadius ∧ c.smallRadius ≤ 1 ∧ 4 * c.depthBound ≤ c.terminalDepth ∧ ∀ D : TubeFace,
  (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
  (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
    p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
  (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
  (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
  ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p

def CornerChartPropertiesFor (c : ConstantChoice) : Prop := ∀ (D : TubeFace) (j : Fin 3),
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

def TubeChartPropertiesFor (k : Parameters) : Prop := ∀ D : TubeFace,
  (∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (tubeCoordChangeFactor k D) (0, w) ∧ IsSmoothNear (tubeCoordChangeSnd k D) (0, w) ∧ tubeCoordChangeFactor k D (0, w) = 1 ∧
    tubeCoordChangeSnd k D (0, w) = w ∧ IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) (0, w) ∧
    ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧
      tubeChart k D p = faceChart D (tubeCoordChange k D p)) ∧
  (∀ p ∈ tubeDomain k D, p.2 ∉ transitionAnnuli k → IsHolomorphicWithSignAt (tubeChart k D) 1 p) ∧
  ∀ w ∈ transitionAnnuli k, ∀ j, endDepth D j w < depthThreshold k

theorem properties_of_depthFunctionPropertiesFor {c : ConstantChoice} (h : DepthFunctionPropertiesFor c) (D : TubeFace) :
    (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
    (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
      p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
    (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
    (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
    ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p :=
  h.2.2.2.2.2.2.2.2.2 D

theorem complexSecondDeriv_add_logNorm_eq_zero [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] (a b : ℝ) {x : RealFourSpace} (h1 : (realFourSpaceToComplexPair x).1 ≠ 0) (h2 : (realFourSpaceToComplexPair x).2 ≠ 0) :
    complexSecondDeriv (fun y => a * logNorm (realFourSpaceToComplexPair y).1 + b * logNorm (realFourSpaceToComplexPair y).2) x = 0 := by
  have hA := isSmoothNear_and_complexSecondDeriv_logNorm_eq_zero a h1
  have hB := ((Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt (h := fun q : ℂ × ℂ => q.2) (x := x) analyticAt_snd).2.2.2.1 h2
  have hBs : IsSmoothNear (fun y => b * logNorm (realFourSpaceToComplexPair y).2) x := by
    filter_upwards [hB.1] with y hy; exact contDiffAt_const.mul hy
  have hBl : complexSecondDeriv (fun y => b * logNorm (realFourSpaceToComplexPair y).2) x = 0 := by
    have e : (fun y => b * logNorm (realFourSpaceToComplexPair y).2) = fun y => b * Real.log ‖(realFourSpaceToComplexPair y).2‖ := rfl
    rw [e, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_mul b hB.1, hB.2, smul_zero]
  rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub hA.1 hBs).1, hA.2, hBl, add_zero]

theorem continuousAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContinuousAt logNorm z :=
  (Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt

theorem inner_complexSecondDeriv_depth_tubeChart_eq_zero [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] {c : ConstantChoice} (hL : TubeDepthPropertiesFor c)
    (hDB : DepthFunctionPropertiesFor c) (hC : CornerChartPropertiesFor c) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ c.deepLocus D) {j : Fin 3}
    (hj : c.initialDepth + 1 < endDepth D j p.2) (E : TubeFace) :
    ∀ w, ⟪complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) w, w⟫ = 0 := by
  obtain ⟨z, hz1, hz2, hcm, hraw, hbd⟩ := (hC D j).2.1 p hp hj
  have hr0 := (properties_of_depthFunctionPropertiesFor hDB D).2.2.1 p
  have hz1' : c.initialDepth + 1 < -(faceMultiplicity D * logNorm z.1) := by rw [← hraw]; exact lt_of_lt_of_le hp.2.2.2 hr0
  have hz2' : c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z.2) := by rw [← hbd]; exact hj
  have ev : ∀ᶠ z' in 𝓝 z, z'.1 ≠ 0 ∧ z'.2 ≠ 0 ∧ c.initialDepth + 1 < -(faceMultiplicity D * logNorm z'.1) ∧
      c.initialDepth + 1 < -(neighborFaceMultiplicity D j * logNorm z'.2) := by
    have c1 : ContinuousAt (fun z' : ComplexTwoSpace => -(faceMultiplicity D * logNorm z'.1)) z :=
      ((continuousAt_logNorm hz1).comp continuous_fst.continuousAt).const_mul _ |>.neg
    have c2 : ContinuousAt (fun z' : ComplexTwoSpace => -(neighborFaceMultiplicity D j * logNorm z'.2)) z :=
      ((continuousAt_logNorm hz2).comp continuous_snd.continuousAt).const_mul _ |>.neg
    filter_upwards [continuous_fst.continuousAt.eventually_ne hz1,
      continuous_snd.continuousAt.eventually_ne hz2,
      continuousAt_const.eventually_lt c1 hz1', continuousAt_const.eventually_lt c2 hz2'] with z' h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hco : cornerChart c.parameters D j z = tubeChart c.parameters D p := by simp [cornerChart, hcm]
  obtain ⟨-, -, hHol, hMp, -⟩ := (hC D j).1 z hz1 hz2 hz1' hz2'
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ᶠ z' in 𝓝 z, c.depth E (cornerChart c.parameters D j z') = a * logNorm z'.1 + b * logNorm z'.2 := by
    by_cases hED : E = D
    · subst hED
      refine ⟨-faceMultiplicity E, 0, ?_⟩
      filter_upwards [ev] with z' ⟨h1, h2, h3, h4⟩
      rw [((hC E j).1 z' h1 h2 h3 h4).2.2.2.2.2.2.1]; ring
    · by_cases hEn : E = neighborFace D j
      · subst hEn
        refine ⟨0, -neighborFaceMultiplicity D j, ?_⟩
        filter_upwards [ev] with z' ⟨h1, h2, h3, h4⟩
        rw [((hC D j).1 z' h1 h2 h3 h4).2.2.2.2.2.2.2.1]; ring
      · refine ⟨0, 0, ?_⟩
        filter_upwards [ev] with z' ⟨h1, h2, h3, h4⟩
        rw [((hC D j).1 z' h1 h2 h3 h4).2.2.2.2.2.2.2.2.1 E hED hEn]; ring
  have hsmooth : IsSmoothNear (c.depth E) (cornerChart c.parameters D j z) := ((hL E).1 _ hMp).1
  have hl := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.depth E) (cornerChart c.parameters D j) 1 z hHol hsmooth
  have hinv := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ z ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ z hHol).1).2.2
  have hcong : complexSecondDeriv (c.depth E ∘ cornerChart c.parameters D j ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace z) =
      complexSecondDeriv (fun y => a * logNorm (realFourSpaceToComplexPair y).1 + b * logNorm (realFourSpaceToComplexPair y).2) (complexPairToRealFourSpace z) := by
    refine ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq ?_).self_of_nhds
    have := eventually_comp_realFourSpaceToComplexPair hab
    filter_upwards [this] with y hy
    exact hy
  have h0 : complexSecondDeriv (fun y => a * logNorm (realFourSpaceToComplexPair y).1 + b * logNorm (realFourSpaceToComplexPair y).2) (complexPairToRealFourSpace z) = 0 :=
    complexSecondDeriv_add_logNorm_eq_zero a b (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hz1) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hz2)
  have hcg : adjointConj (fderiv ℝ (realMapOfComplexPairMap (cornerChart c.parameters D j)) (complexPairToRealFourSpace z)) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (cornerChart c.parameters D j z))) = 0 := by
    rw [← hl.2.1, ← hl.2.2.1, hcong, h0]
  rw [← hco]
  exact inner_apply_self_eq_zero_of_adjointConj_eq_zero hinv hcg

theorem lt_neg_logNorm_of_norm_lt_exp {z : ℂ} {t : ℝ} (hz : z ≠ 0) (h : ‖z‖ < Real.exp (-t)) : t < -logNorm z := by
  have := Real.log_lt_log (norm_pos_iff.2 hz) h
  rw [Real.log_exp] at this; unfold logNorm; linarith

theorem lt_logNorm_of_exp_lt_norm {z : ℂ} {t : ℝ} (h : Real.exp t < ‖z‖) : t < logNorm z := by
  have := Real.log_lt_log (Real.exp_pos t) h
  rw [Real.log_exp] at this; exact this

end MonopoleEquations.DepthFunctionDomination
