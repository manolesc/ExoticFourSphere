import MonopoleEquations.ControlledCharts.OneSubConjDeckSymmetry
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma isHolomorphicWithSignAt_normalizedHorizontalGluingMap {g : GluingData} {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) : IsHolomorphicWithSignAt g.normalizedHorizontalGluingMap (-1) p := by
  set Ψ : ComplexTwoSpace → ComplexTwoSpace := fun p => (-(g.expNegDepth : ℂ) ^ 2 / p.1, p.2) with hΨ
  have hW : g.normalizedHorizontalGluingMap = conjComplexPair ∘ Ψ := by funext p; simp [GluingData.normalizedHorizontalGluingMap, conjComplexPair, Ψ, map_div₀]
  have han : AnalyticAt ℂ Ψ p := (analyticAt_const.div analyticAt_fst hp1).prod analyticAt_snd
  have hJ : complexDerivDet Ψ p = (g.expNegDepth : ℂ) ^ 2 / p.1 ^ 2 := by
    rw [complexDerivDet_eq_mul_sub_mul han.differentiableAt (by simp only [Ψ]; exact hasDerivAt_neg_div _ _ hp1)
      (by simp only [Ψ]; exact hasDerivAt_const _ _) (by simp only [Ψ]; exact hasDerivAt_const _ _)
      (by simp only [Ψ]; exact hasDerivAt_id _)]
    ring
  refine Or.inr ⟨rfl, Ψ, by rw [hW], han, ?_⟩
  rw [hJ]; exact div_ne_zero (pow_ne_zero 2 (expNegDepth_ne_zero g)) (pow_ne_zero 2 hp1)

lemma isHolomorphicWithSignAt_normalizedVerticalFoldingMap {g : GluingData} {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) : IsHolomorphicWithSignAt g.normalizedVerticalFoldingMap (-1) p := by
  set Ψ : ComplexTwoSpace → ComplexTwoSpace := fun p => (-(g.expNegDepth : ℂ) / p.1, 1 - p.2) with hΨ
  have hW : g.normalizedVerticalFoldingMap = conjComplexPair ∘ Ψ := by funext p; simp [GluingData.normalizedVerticalFoldingMap, conjComplexPair, Ψ, map_div₀]
  have han : AnalyticAt ℂ Ψ p :=
    (analyticAt_const.div analyticAt_fst hp1).prod (analyticAt_const.sub analyticAt_snd)
  have hJ : complexDerivDet Ψ p = (g.expNegDepth : ℂ) / p.1 ^ 2 * (-1) := by
    rw [complexDerivDet_eq_mul_sub_mul han.differentiableAt (by simp only [Ψ]; exact hasDerivAt_neg_div _ _ hp1)
      (by simp only [Ψ]; exact hasDerivAt_const _ _) (by simp only [Ψ]; exact hasDerivAt_const _ _)
      (by simp only [Ψ]; exact (hasDerivAt_id' _).const_sub _)]
    ring
  refine Or.inr ⟨rfl, Ψ, by rw [hW], han, ?_⟩
  rw [hJ]; exact mul_ne_zero (div_ne_zero (expNegDepth_ne_zero g) (pow_ne_zero 2 hp1)) (by norm_num)

lemma eventually_tubeLogWeight_bounds_of_mem_deepLocus {c : ConstantChoice} {t : ℝ} {D : TubeFace} {p : ComplexTwoSpace} (hs1 : 2 ≤ c.initialDepth) (hA : 1 ≤ c.lengthOffset) (hs0 : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth)
    (hsm : ∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w)
    (hraw : ∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p)
    (hone : ∀ (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2)
    (hlam : c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p) (hlamj : ∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2)
    (hp : p ∈ c.deepLocus D) (hreg : tubeChart c.parameters D p ∈ c.potentialDomain t) :
    ∀ᶠ p' in 𝓝 p, p'.1 ≠ 0 ∧ p'.2 ≠ 0 ∧ p'.2 ≠ 1 ∧ 0 < c.lengthOffset + tubeLogWeight c.initialDepth D p' ∧
      t * (c.lengthOffset + tubeLogWeight c.initialDepth D p') < 1 ∧ 0 < c.lengthOffset + (tubeLogWeight c.initialDepth D p' + c.triangularEndDepthSum D p'.2) ∧
      t * (c.lengthOffset + (tubeLogWeight c.initialDepth D p' + c.triangularEndDepthSum D p'.2)) < 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := tubeLogWeight_bounds_of_mem_deepLocus hs1 hA hs0 (hraw p) hone hlam hlamj hp hreg
  obtain ⟨hp1, hp2, hp3, -⟩ := hp
  have hsm' := hsm c.initialDepth (by linarith) p.2 hp2 hp3
  have hrc : ContinuousAt (tubeLogWeight c.initialDepth D) p := continuousAt_tubeLogWeight hsm'.1.self_of_nhds.continuousAt hp1
  have hlc : ContinuousAt (fun p' : ComplexTwoSpace => c.triangularEndDepthSum D p'.2) p :=
    (continuousAt_triangularEndDepthSum (fun j => (hsm'.2 j).self_of_nhds.continuousAt)).comp continuousAt_snd
  have hc1 : ContinuousAt (fun p' => c.lengthOffset + tubeLogWeight c.initialDepth D p') p := continuousAt_const.add hrc
  have hc2 : ContinuousAt (fun p' : ComplexTwoSpace => c.lengthOffset + (tubeLogWeight c.initialDepth D p' + c.triangularEndDepthSum D p'.2)) p :=
    continuousAt_const.add (hrc.add hlc)
  filter_upwards [continuousAt_fst.eventually_ne hp1, continuousAt_snd.eventually_ne hp2,
    continuousAt_snd.eventually_ne hp3, hc1.eventually (lt_mem_nhds b1),
    (continuousAt_const.mul hc1).eventually (gt_mem_nhds (b2.trans (by norm_num : (4 / 5 : ℝ) < 1))),
    hc2.eventually (lt_mem_nhds b3),
    (continuousAt_const.mul hc2).eventually (gt_mem_nhds (b4.trans (by norm_num : (4 / 5 : ℝ) < 1)))]
    with p' e1 e2 e3 e4 e5 e6 e7
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

end MonopoleEquations.FoldingMapLogDeterminant

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldingMapLogDeterminant

theorem gluingTubeModelPotentialsAgree [Fact ProfileFunctionProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus]
    [Fact OrthogonalComplexStructureFacts] : GluingTubeModelPotentialsAgree := by
  have hP : ProfileFunctionProperties := Fact.out
  have hSI : FaceSymmetryProperties := Fact.out
  have hs : ∀ᶠ c in constantChoiceFilter, 2 ≤ c.initialDepth := by
    rw [eventually_constantChoiceFilter_iff]
    refine Eventually.of_forall fun k => ?_
    filter_upwards [eventually_ge_atTop 2] with s1 hs1
    exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => hs1
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), hs] with c hDB hLA hs1
  filter_upwards [eventually_ge_atTop 0] with L hL
  intro g _ hgL
  subst hgL
  obtain ⟨-, hs0, hA, -, -, hS2, -, -, hs3, hD⟩ := hDB
  have hs3' : 0 ≤ c.terminalDepth := by linarith
  have hs1' : 0 ≤ c.initialDepth := by linarith
  have hA0 : 0 < c.lengthOffset := by linarith
  have nr := fun (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ c.deepLocus D) (hr : tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth)) =>
    eventually_tubeLogWeight_bounds_of_mem_deepLocus hs1 hA hs0 (hD D).1 (hD D).2.2.1 (hD D).2.2.2.2.1 ((hLA D).2.1 p hp).1 ((hLA D).2.1 p hp).2.1 hp hr
  have e14 : ∀ t, c.tubeModelPotential t .horizontalNegDeck = c.tubeModelPotential t .horizontal := fun t => rfl
  have r14 : tubeLogWeight c.initialDepth .horizontalNegDeck = tubeLogWeight c.initialDepth .horizontal := rfl
  have l14 : c.triangularEndDepthSum .horizontalNegDeck = c.triangularEndDepthSum .horizontal := rfl
  have e25 : ∀ t, c.tubeModelPotential t .verticalInv = c.tubeModelPotential t .verticalDeck := fun t => rfl
  have r25 : tubeLogWeight c.initialDepth .verticalInv = tubeLogWeight c.initialDepth .verticalDeck := rfl
  have l25 : c.triangularEndDepthSum .verticalInv = c.triangularEndDepthSum .verticalDeck := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp _ hr _
    have hp1 : p.1 ≠ 0 := hp.1
    refine ⟨isHolomorphicWithSignAt_normalizedHorizontalGluingMap hp1, ?_⟩
    filter_upwards [nr .horizontal p hp hr] with p' ⟨q1, q2, q3, a0, a1, b0, b1⟩
    rw [e14]; exact tubeModelPotential_horizontal_eq_pullback_gluing hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1
  · intro p hp _ hr _
    have hp1 : p.1 ≠ 0 := hp.1
    refine ⟨isHolomorphicWithSignAt_normalizedHorizontalGluingMap hp1, ?_⟩
    filter_upwards [nr .horizontalNegDeck p hp hr] with p' ⟨q1, q2, q3, a0, a1, b0, b1⟩
    rw [r14, l14] at *
    rw [e14]; exact tubeModelPotential_horizontal_eq_pullback_gluing hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1
  · intro p hp _ hr _
    have hev := nr .verticalInvDeck p hp hr
    obtain ⟨q1, q2, q3, a0, a1, b0, b1⟩ := hev.self_of_nhds
    refine ⟨(isHolomorphicWithSignAt_and_tubeModelPotential_verticalInvDeck_eq hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1).1, ?_⟩
    filter_upwards [hev] with p' ⟨q1, q2, q3, a0, a1, b0, b1⟩
    exact (isHolomorphicWithSignAt_and_tubeModelPotential_verticalInvDeck_eq hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1).2
  · intro p hp _ hr _
    have hp1 : p.1 ≠ 0 := hp.1
    refine ⟨isHolomorphicWithSignAt_normalizedVerticalFoldingMap hp1, ?_⟩
    filter_upwards [nr .verticalDeck p hp hr] with p' ⟨q1, q2, q3, a0, a1, b0, b1⟩
    exact tubeModelPotential_verticalDeck_eq_pullback_folding hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1
  · intro p hp _ hr _
    have hp1 : p.1 ≠ 0 := hp.1
    refine ⟨isHolomorphicWithSignAt_normalizedVerticalFoldingMap hp1, ?_⟩
    filter_upwards [nr .verticalInv p hp hr] with p' ⟨q1, q2, q3, a0, a1, b0, b1⟩
    rw [r25, l25] at *
    rw [e25]; exact tubeModelPotential_verticalDeck_eq_pullback_folding hP hSI hA0 hL hs1' hs3' q1 q2 q3 a0 a1 b0 b1

instance instFactGluingTubeModelPotentialsAgree
    [Fact ProfileFunctionProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact FaceSymmetryProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus]
    [Fact OrthogonalComplexStructureFacts] : Fact GluingTubeModelPotentialsAgree := ⟨gluingTubeModelPotentialsAgree⟩

end MonopoleEquations.BubbleGluing
