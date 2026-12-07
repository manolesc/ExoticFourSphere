import MonopoleEquations.ControlledCharts.NeighborChartCorrespondenceAtTwo
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartTransitions
open MonopoleEquations.BubbleGluing

lemma neighborChartCorrespondence_all (b : Bool) (j : Fin 3) : NeighborChartCorrespondence b j := by
  cases b <;> fin_cases j
  exacts [neighborChartCorrespondence_horizontal_end_zero, neighborChartCorrespondence_horizontal_one, neighborChartCorrespondence_horizontal_two, neighborChartCorrespondence_vertical_end_zero, neighborChartCorrespondence_vertical_end_infinity, neighborChartCorrespondence_vertical_two]

lemma cornerMultiplicity_cornerIndex (b : Bool) : cornerMultiplicity b (cornerIndex b) = 2 := by cases b <;> simp [cornerMultiplicity, cornerIndex]

lemma cornerMultiplicity_pos (b : Bool) (j : Fin 3) : 0 < cornerMultiplicity b j := by cases b <;> fin_cases j <;> simp [cornerMultiplicity]

lemma tubeLogWeight_eq_neg_mul_logNorm {a : ℝ} {D : TubeFace} {j : Fin 3} {p z : ComplexTwoSpace}
    (hl : logNorm p.1 = logNorm z.1 + (if j = cornerIndex (isVertical D) then logNorm z.2 else 0))
    (hb : endDepth D j p.2 = -(cornerMultiplicity (isVertical D) j * logNorm z.2)) (ha : a + 1 ≤ endDepth D j p.2)
    (ho : j ≠ cornerIndex (isVertical D) → endDepth D (cornerIndex (isVertical D)) p.2 ≤ a) : tubeLogWeight a D p = -(faceMultiplicity D * logNorm z.1) := by
  change faceMultiplicity D * (-logNorm p.1 + -smoothRamp a (endDepth D (cornerIndex (isVertical D)) p.2) / 2) = _
  by_cases h : j = cornerIndex (isVertical D)
  · subst h
    rw [smoothRamp_eq_self_of_add_one_le ha, hb, hl, if_pos rfl, cornerMultiplicity_cornerIndex]; ring
  · rw [smoothRamp_eq_zero_of_le (ho h), hl, if_neg h]; ring

lemma neighborFace_ne_and_injective_and_exists_inverse : ∀ (D : TubeFace) (j : Fin 3), neighborFace D j ≠ D ∧ (∀ i, neighborFace D i = neighborFace D j → i = j) ∧
    ∃ j', neighborFace (neighborFace D j) j' = D ∧ cornerInTriangle (neighborFace D j) j' = cornerInTriangle D j := by decide

lemma two_le_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) : 2 ≤ depthThreshold k := by
  unfold depthThreshold
  have h1 : 1 ≤ Real.log (10 / k.cutoffRadius) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := by
        apply Real.log_le_log (Real.exp_pos 1)
        have := Real.exp_one_lt_d9
        rw [le_div_iff₀ hc0]; nlinarith
  linarith

lemma eventually_constantChoiceFilter_of_eventually_parameters {P : Parameters → Prop} (h : ∀ᶠ k in smallRadiusThenLargeLength, P k) : ∀ᶠ c in constantChoiceFilter, P c.parameters := by
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards [h] with k hk
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hk

end MonopoleEquations.CornerChartTransitions

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CornerChartTransitions

theorem cornerChartProperties_holds [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact LogAbsDetFDerivPullbackProperties] : CornerChartProperties := by
  have hT := eventually_constantChoiceFilter_of_eventually_parameters (P := fun k => ∀ D : TubeFace, (∀ p ∈ tubeDomain k D, p.2 ∉ transitionAnnuli k → IsHolomorphicWithSignAt (tubeChart k D) 1 p) ∧
      ∀ w ∈ transitionAnnuli k, ∀ j, endDepth D j w < depthThreshold k)
    ((Fact.out : TubeChartProperties).mono fun k hk D => ⟨(hk D).2.1, (hk D).2.2⟩)
  have hLj : LogAbsDetFDerivPullbackProperties := Fact.out
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), hT] with c hDB hL hT
  obtain ⟨hPO, hs01, -, -, -, -, -, -, -, hDB⟩ := hDB
  obtain ⟨hc0, hc, -, -⟩ := hPO.isSmall
  have hs0 := two_le_depthThreshold hc0 hc
  intro D j
  obtain ⟨-, hdom, -, -, hbd, -⟩ := hDB D
  obtain ⟨hL1, hL2, -⟩ := hL D
  obtain ⟨hTh, hTZ⟩ := hT D
  have fwd : ∀ z : ComplexTwoSpace, z.1 ≠ 0 → z.2 ≠ 0 → ‖z.2‖ < 1 →
      (cornerCoordinates D j z).1 ≠ 0 ∧ (cornerCoordinates D j z).2 ≠ 0 ∧ (cornerCoordinates D j z).2 ≠ 1 ∧
      endDepth D j (cornerCoordinates D j z).2 = -(neighborFaceMultiplicity D j * logNorm z.2) ∧
      logNorm (cornerCoordinates D j z).1 = logNorm z.1 + (if j = cornerIndex (isVertical D) then logNorm z.2 else 0) ∧
      IsHolomorphicWithSignAt (cornerCoordinates D j) 1 z ∧ ∀ z', cornerCoordinates D j z' = cornerCoordinates D j z → z' = z ∨ z' = -z := by
    rw [neighborFaceMultiplicity_eq_cornerMultiplicity]; exact (neighborChartCorrespondence_all (isVertical D) j).image_spec_of_norm_lt_one
  have bwd : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → 0 < endDepth D j p.2 → ∃ z : ComplexTwoSpace, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ cornerCoordinates D j z = p ∧
      endDepth D j p.2 = -(neighborFaceMultiplicity D j * logNorm z.2) ∧ logNorm p.1 = logNorm z.1 + (if j = cornerIndex (isVertical D) then logNorm z.2 else 0) := by
    rw [neighborFaceMultiplicity_eq_cornerMultiplicity]; exact (neighborChartCorrespondence_all (isVertical D) j).exists_preimage_of_depth_pos
  have hm2 : 0 < neighborFaceMultiplicity D j := by rw [neighborFaceMultiplicity_eq_cornerMultiplicity]; exact cornerMultiplicity_pos _ _
  refine ⟨?_, ?_, ?_, neighborFace_ne_and_injective_and_exists_inverse D j⟩
  · intro z h1 h2 hz1 hz2
    have hlz : logNorm z.2 < 0 := by
      by_contra h; push Not at h; have := mul_nonneg hm2.le h; linarith
    have hsm : ‖z.2‖ < 1 := (Real.log_neg_iff (norm_pos_iff.2 h2)).1 hlz
    obtain ⟨p1, p2, p3, hb, hl, hhol, hinj⟩ := fwd z h1 h2 hsm
    have hco : cornerChart c.parameters D j z = tubeChart c.parameters D (cornerCoordinates D j z) := rfl
    set p := cornerCoordinates D j z with hp
    have hbj : c.initialDepth + 1 < endDepth D j p.2 := by rw [hb]; exact hz2
    have hoth : ∀ i, i ≠ j → endDepth D i p.2 ≤ 2 := fun i hi => hbd p.2 j i (Ne.symm hi) (by linarith)
    have hgi : j ≠ cornerIndex (isVertical D) → endDepth D (cornerIndex (isVertical D)) p.2 ≤ 2 := fun h => hoth _ (Ne.symm h)
    have hraw1 : tubeLogWeight c.initialDepth D p = -(faceMultiplicity D * logNorm z.1) :=
      tubeLogWeight_eq_neg_mul_logNorm hl (by rw [hb, neighborFaceMultiplicity_eq_cornerMultiplicity]) (by linarith) (fun h => (hgi h).trans (by linarith))
    have hraw0 : tubeLogWeight (depthThreshold c.parameters) D p = -(faceMultiplicity D * logNorm z.1) :=
      tubeLogWeight_eq_neg_mul_logNorm hl (by rw [hb, neighborFaceMultiplicity_eq_cornerMultiplicity]) (by linarith) (fun h => (hgi h).trans hs0)
    have hDeep : p ∈ c.deepLocus D := ⟨p1, p2, p3, by rw [hraw0]; exact hz1⟩
    have hpd : p ∈ tubeDomain c.parameters D := (hdom p p1 p2 p3 (by rw [hraw0]; linarith)).1
    have hZ : p.2 ∉ transitionAnnuli c.parameters := fun hZ => by have := hTZ p.2 hZ j; linarith
    have hlam := hL2 p hDeep
    have hlb : ∀ i, i ≠ j → c.neighbourDepth D i p.2 = 0 := fun i hi => smoothRamp_eq_zero_of_le ((hoth i hi).trans (by linarith))
    refine ⟨hDeep, hhol, ?_, ?_, hraw1, hb, ?_, ?_, ?_, hlb, hinj⟩
    · have := hLj.isHolomorphicWithSignAt_comp (tubeChart c.parameters D) (cornerCoordinates D j) 1 1 z hhol (hTh p hpd hZ)
      rw [one_mul] at this; exact this
    · rw [hco]; exact (hPO.tubesAreOpenCharts D).2.1 hpd
    · rw [hco, hlam.1, hraw1]
    · rw [hco, hlam.2.1 j]; show smoothRamp c.initialDepth (endDepth D j p.2) = _; rw [smoothRamp_eq_self_of_add_one_le (by linarith), hb]
    · intro E hE1 hE2; rw [hco]
      by_cases hex : ∃ i, E = neighborFace D i
      · obtain ⟨i, rfl⟩ := hex
        have hij : i ≠ j := fun h => hE2 (h ▸ rfl)
        rw [hlam.2.1 i]; exact hlb i hij
      · push Not at hex; exact hlam.2.2 E hE1 hex
  · intro p hp hbj
    obtain ⟨p1, -, -, -⟩ := hp
    obtain ⟨z, z1, z2, hcz, hb, hl⟩ := bwd p p1 (by linarith)
    exact ⟨z, z1, z2, hcz, tubeLogWeight_eq_neg_mul_logNorm hl (by rw [hb, neighborFaceMultiplicity_eq_cornerMultiplicity]) (by linarith)
      (fun h => (hbd p.2 j _ h (by linarith)).trans (by linarith)), hb⟩
  · intro u hu E hE hle hne
    obtain ⟨p, hpD, rfl⟩ := (hL1 u hu).2.2.1 hle
    by_contra h; push Not at h
    exact hne ((hL2 p hpD).2.2 E hE h)

instance instFactCornerChartProperties
    [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact LogAbsDetFDerivPullbackProperties] : Fact CornerChartProperties := ⟨cornerChartProperties_holds⟩

end MonopoleEquations.BubbleGluing
