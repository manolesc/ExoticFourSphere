import MonopoleEquations.ControlledCharts.SectorCellCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

theorem smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
theorem smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothRamp_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  rw [smoothRamp, smoothStep_of_one_le (by linarith), mul_one]
theorem smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  rw [smoothRamp, smoothStep_of_nonpos (by linarith), mul_zero]

theorem selfInteractionTerm_zero {A t : ℝ} (hA : A ≠ 0) : selfInteractionTerm A t 0 = 0 := by simp [selfInteractionTerm, div_self hA]
theorem farInteractionTerm_zero (A t : ℝ) : farInteractionTerm A t 0 = 0 := by simp [farInteractionTerm]

theorem tubeLogWeight_of_isVertical (a : ℝ) (D : TubeFace) (hD : isVertical D = true) (p : ComplexTwoSpace) :
    tubeLogWeight a D p = -2 * logNorm p.1 - smoothRamp a (endDepth D 2 p.2) := by
  simp only [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, hD, if_true]; ring

theorem tubeModelPotential_of_cornerInTriangle [Fact ProfileFunctionProperties] (c : ConstantChoice) (L : ℝ) (D : TubeFace) (j0 : Fin 3) (p : ComplexTwoSpace)
    (htri : cornerInTriangle D j0 = true) (hA : 0 < c.lengthOffset) (hL : 0 < L) (hs3 : 0 ≤ c.terminalDepth)
    (hoth : ∀ j, j ≠ j0 → endDepth D j p.2 ≤ c.initialDepth)
    (hb : c.initialDepth + 1 ≤ endDepth D j0 p.2) (hb3 : c.terminalDepth + 1 ≤ endDepth D j0 p.2) (hb' : endDepth D j0 p.2 < 2 * L)
    (hr : 0 ≤ tubeLogWeight c.initialDepth D p) (hr' : tubeLogWeight c.initialDepth D p < 2 * L) :
    c.tubeModelPotential (scaleParameter c L) D p = -2 * logNorm p.1 + 2 * logNorm (deriv (endCoordinate D j0) p.2 / endCoordinate D j0 p.2) +
      symmetricToricPart c.lengthOffset L (tubeLogWeight c.initialDepth D p) (endDepth D j0 p.2) (2 * L - tubeLogWeight c.initialDepth D p - endDepth D j0 p.2) := by
  have hlb : ∀ j, c.neighbourDepth D j p.2 = if j = j0 then endDepth D j0 p.2 else 0 := by
    intro j; unfold ConstantChoice.neighbourDepth; split_ifs with h
    · subst h; exact smoothRamp_of_add_one_le hb
    · exact smoothRamp_of_le (hoth j h)
  have hs : ∀ j, j ≠ j0 → (-(smoothStep (c.neighbourDepth D j p.2 - c.terminalDepth) * pantsEndLogDensity D j p.2) + selfInteractionTerm c.lengthOffset (scaleParameter c L) (c.neighbourDepth D j p.2) +
      if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset (scaleParameter c L) (c.neighbourDepth D j p.2)) = 0 := by
    intro j hj
    rw [hlb j, if_neg hj, smoothStep_of_nonpos (by linarith), selfInteractionTerm_zero hA.ne', farInteractionTerm_zero]
    simp
  have hs' : ∀ j, j ≠ j0 → (if cornerInTriangle D j then c.neighbourDepth D j p.2 else 0) = 0 := by
    intro j hj; rw [hlb j, if_neg hj]; simp
  unfold ConstantChoice.tubeModelPotential ConstantChoice.basePotential ConstantChoice.triangularEndDepthSum
  rw [Finset.sum_eq_single j0 (fun j _ hj => hs j hj) (by simp),
    Finset.sum_eq_single j0 (fun j _ hj => hs' j hj) (by simp), hlb j0, if_pos rfl,
    smoothStep_of_one_le (by linarith)]
  simp only [htri, ↓reduceIte]
  have key := interactionTerms_sum_eq_symmetricToricPart hA hL hr hr' (by linarith : 0 ≤ endDepth D j0 p.2) hb'
  rw [show scaleParameter c L = (2 * L + 2 * c.lengthOffset)⁻¹ from rfl, pantsEndLogDensity]
  linarith [key]

theorem cellPotential_of_mem_endDomain [Fact ProfileFunctionProperties] (c : ConstantChoice) (g : GluingData) (κ : ComplexTwoSpace) (hK : κ ∈ g.endDomain) (hA : 0 < c.lengthOffset) (hL : 0 < g.depth) :
    cellPotential c g κ = -2 * logNorm κ.1 - 2 * logNorm κ.2 + symmetricToricPart c.lengthOffset g.depth (2 * g.depth / 3 - logNorm κ.2)
      (2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2) (2 * g.depth / 3 + 2 * logNorm κ.1) := by
  obtain ⟨-, -, h1, h2⟩ := ne_zero_and_abs_logNorm_lt_of_mem_endDomain g hK hL
  rw [abs_lt] at h1 h2
  have e0 : cellDepths g κ 0 = 2 * g.depth / 3 - logNorm κ.2 := by simp [cellDepths]
  have e1 : cellDepths g κ 1 = 2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2 := by simp [cellDepths]
  have key := interactionTerms_sum_eq_symmetricToricPart hA hL (a := cellDepths g κ 0) (b := cellDepths g κ 1) (by rw [e0]; linarith) (by rw [e0]; linarith)
    (by rw [e1]; linarith) (by rw [e1]; linarith)
  have h3 : 2 * g.depth - cellDepths g κ 0 - cellDepths g κ 1 = 2 * g.depth / 3 + 2 * logNorm κ.1 := by rw [e0, e1]; ring
  rw [h3, e0, e1] at key
  unfold cellPotential; rw [e0, e1, show scaleParameter c g.depth = (2 * g.depth + 2 * c.lengthOffset)⁻¹ from rfl]
  linarith [key]

def skewProdMap (f F g : ℂ → ℂ) : ComplexTwoSpace → ComplexTwoSpace := fun p => (f p.1, F p.1 * g p.2)

theorem complexDerivDet_skewProdMap (f F g : ℂ → ℂ) (f' F' g' : ℂ) (z : ComplexTwoSpace) (hf : HasDerivAt f f' z.1)
    (hF : HasDerivAt F F' z.1) (hg : HasDerivAt g g' z.2) : complexDerivDet (skewProdMap f F g) z = f' * (F z.1 * g') :=
  complexDerivDet_prodMk_mul f F g f' F' g' z hf hF hg

theorem analyticAt_skewProdMap {f F g : ℂ → ℂ} {z : ComplexTwoSpace} (hf : AnalyticAt ℂ f z.1) (hF : AnalyticAt ℂ F z.1)
    (hg : AnalyticAt ℂ g z.2) : AnalyticAt ℂ (skewProdMap f F g) z := analyticAt_prodMk_mul hf hF hg

theorem analyticAt_localCoordAtOne_and_deriv_ne_zero (w : ℂ) (h : localCoordAtOne w ≠ 0) : AnalyticAt ℂ localCoordAtOne w ∧ HasDerivAt localCoordAtOne (deriv localCoordAtOne w) w ∧ deriv localCoordAtOne w ≠ 0 := by
  have h1 : w + 1 ≠ 0 := fun h0 => h (by simp [localCoordAtOne, h0])
  have hd : HasDerivAt localCoordAtOne ((2 * 1 * (w + 1) - 2 * (w - 1) * 1) / (w + 1) ^ 2) w :=
    (((hasDerivAt_id' w).sub_const 1).const_mul (2 : ℂ)).div ((hasDerivAt_id' w).add_const 1) h1
  refine ⟨?_, hd.differentiableAt.hasDerivAt, ?_⟩
  · show AnalyticAt ℂ (fun y : ℂ => 2 * (y - 1) / (y + 1)) w
    exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_id.add analyticAt_const) h1
  · rw [hd.deriv, show (2 * 1 * (w + 1) - 2 * (w - 1) * 1 : ℂ) = 4 by ring]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ h1)

theorem analyticAt_transitionAtZero_and_deriv_ne_zero (w : ℂ) (h : transitionAtZero w ≠ 0) : AnalyticAt ℂ transitionAtZero w ∧ HasDerivAt transitionAtZero (deriv transitionAtZero w) w ∧ deriv transitionAtZero w ≠ 0 := by
  have h1 : 2 - w ≠ 0 := fun h0 => h (by simp [transitionAtZero, h0])
  have hd : HasDerivAt transitionAtZero ((2 * 1 * (2 - w) - 2 * w * (0 - 1)) / (2 - w) ^ 2) w :=
    ((hasDerivAt_id' w).const_mul (2 : ℂ)).div ((hasDerivAt_const w (2 : ℂ)).sub (hasDerivAt_id' w)) h1
  refine ⟨?_, hd.differentiableAt.hasDerivAt, ?_⟩
  · show AnalyticAt ℂ (fun y : ℂ => 2 * y / (2 - y)) w
    exact (analyticAt_const.mul analyticAt_id).div (analyticAt_const.sub analyticAt_id) h1
  · rw [hd.deriv, show (2 * 1 * (2 - w) - 2 * w * (0 - 1) : ℂ) = 4 by ring]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ h1)

theorem analyticAt_transitionAtInfinity_and_deriv_ne_zero (w : ℂ) (h : transitionAtInfinity w ≠ 0) : AnalyticAt ℂ transitionAtInfinity w ∧ HasDerivAt transitionAtInfinity (deriv transitionAtInfinity w) w ∧ deriv transitionAtInfinity w ≠ 0 := by
  have h1 : 2 * w - 1 ≠ 0 := fun h0 => h (by simp [transitionAtInfinity, h0])
  have hd : HasDerivAt transitionAtInfinity ((0 * (2 * w - 1) - 2 * (2 * 1)) / (2 * w - 1) ^ 2) w :=
    (hasDerivAt_const w (2 : ℂ)).div (((hasDerivAt_id' w).const_mul (2 : ℂ)).sub_const 1) h1
  refine ⟨?_, hd.differentiableAt.hasDerivAt, ?_⟩
  · show AnalyticAt ℂ (fun y : ℂ => 2 / (2 * y - 1)) w
    exact analyticAt_const.div ((analyticAt_const.mul analyticAt_id).sub analyticAt_const) h1
  · rw [hd.deriv, show (0 * (2 * w - 1) - 2 * (2 * 1) : ℂ) = -4 by ring]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ h1)

theorem exists_contDiff_localInverse_tubeChart (k : Parameters) (D : TubeFace) (hopen : IsOpen (tubeDomain k D)) (p : ComplexTwoSpace) (hp : p ∈ tubeDomain k D)
    (hloc : IsSmoothLocalDiffeomorphAt (tubeChart k D) p) : ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, ψ (tubeChart k D p) = p ∧ ContinuousAt ψ (tubeChart k D p) ∧
      ∀ᶠ u in 𝓝 (tubeChart k D p), ψ u ∈ tubeDomain k D ∧ tubeChart k D (ψ u) = u ∧ ContDiffAt ℝ ∞ ψ u := by
  obtain ⟨Φ, hs, heq⟩ := hloc
  have hpt : tubeChart k D p = Φ.toPartialEquiv p := heq hs
  have htg : Φ.toPartialEquiv p ∈ Φ.target := Φ.toPartialEquiv.map_source hs
  have hcd : ContDiffOn ℝ ∞ Φ.invFun Φ.target := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  have hT : Φ.target ∈ 𝓝 (Φ.toPartialEquiv p) := Φ.open_target.mem_nhds htg
  have hleft : Φ.invFun (Φ.toPartialEquiv p) = p := Φ.toPartialEquiv.left_inv hs
  have hc : ContinuousAt Φ.invFun (Φ.toPartialEquiv p) := hcd.continuousOn.continuousAt hT
  refine ⟨Φ.invFun, by rw [hpt, hleft], by rw [hpt]; exact hc, ?_⟩
  rw [hpt]
  have hd : ∀ᶠ u in 𝓝 (Φ.toPartialEquiv p), Φ.invFun u ∈ tubeDomain k D :=
    hc.preimage_mem_nhds (by rw [hleft]; exact hopen.mem_nhds hp)
  filter_upwards [hT, hd] with u hu hdu
  have hsrc : Φ.invFun u ∈ Φ.source := Φ.toPartialEquiv.map_target hu
  refine ⟨hdu, ?_, hcd.contDiffAt (Φ.open_target.mem_nhds hu)⟩
  rw [heq hsrc]; exact Φ.toPartialEquiv.right_inv hu

end MonopoleEquations.SectorCellGluing
