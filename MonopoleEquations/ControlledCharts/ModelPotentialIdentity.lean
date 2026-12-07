import MonopoleEquations.ControlledCharts.ModelPotentialEvaluation
open scoped Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialValues
open MonopoleEquations.BubbleGluing

def CornerLogDensityIdentities (k : Parameters) (s : ℝ) : Prop := ∀ (D : TubeFace) (j : Fin 3), ∃ (Rc : ComplexTwoSpace → ℝ) (κ : ℝ), ∀ z : ComplexTwoSpace,
  ‖z.1‖ ≤ Real.exp (-s / 2) → ‖z.2‖ ≤ Real.exp (-s / 2) → z.1 ≠ 0 → z.2 ≠ 0 →
    volumeFormPullback logVolumeDensity (cornerChart k D j) z = Rc z + κ - 2 * logNorm z.1 - 2 * logNorm z.2 ∧ pantsEndLogDensity D j (cornerCoordinates D j z).2 = Rc (0, z.2) ∧
    tubeLogDensityRatio k D (cornerCoordinates D j z) = Rc z - Rc (0, z.2) ∧ extendByZero k (neighborFace D j) (tubeLogDensityRatio k (neighborFace D j)) (cornerChart k D j z) = Rc z - Rc (z.1, 0) ∧
    ∀ j', neighborFace (neighborFace D j) j' = D → extendByZero k (neighborFace D j) (fun p => pantsEndLogDensity (neighborFace D j) j' p.2) (cornerChart k D j z) = Rc (z.1, 0)

def AdmissibleConstants (c : ConstantChoice) : Prop := depthThreshold c.parameters + 3 ≤ c.initialDepth ∧ 3 ≤ c.initialDepth ∧ CornerLogDensityIdentities c.parameters c.terminalDepth

theorem eventually_admissibleConstants [Fact CornerErrorTermExpansion] : ∀ᶠ c in constantChoiceFilter, AdmissibleConstants c := by
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards [(Fact.out : CornerErrorTermExpansion)] with k hk
  have h3 : ∀ᶠ s3 in atTop, CornerLogDensityIdentities k s3 := by
    refine Filter.eventually_all.2 fun D => Filter.eventually_all.2 fun j => ?_
    obtain ⟨Rc, κ, -, -, hz⟩ := hk D j
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hz
    filter_upwards [eventually_gt_atTop (-2 * Real.log ε)] with s hs
    refine ⟨Rc, κ, fun z h1 h2 hz1 hz2 => hb ?_ hz1 hz2⟩
    have he : Real.exp (-s / 2) < ε := by
      calc Real.exp (-s / 2) < Real.exp (Real.log ε) := Real.exp_lt_exp.2 (by linarith)
        _ = ε := Real.exp_log hε
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt (lt_of_le_of_lt h1 he) (lt_of_le_of_lt h2 he)
  filter_upwards [eventually_ge_atTop (max (depthThreshold k + 3) 3)] with s1 hs1
  refine Eventually.of_forall fun A => Eventually.of_forall fun r => Eventually.of_forall fun S2 =>
    Eventually.of_forall fun r1 => ?_
  filter_upwards [h3] with s3 hs3
  exact ⟨(le_max_left _ _).trans hs1, (le_max_right _ _).trans hs1, hs3⟩

end MonopoleEquations.ModelPotentialValues

namespace MonopoleEquations.ModelPotentialValues
open MonopoleEquations.BubbleGluing

lemma terminalDepth_lt_endDepth_of_lt_neighbourDepth (c : ConstantChoice) (D : TubeFace) (j : Fin 3) (w : ℂ) (hs : 0 ≤ c.terminalDepth) (hl : c.terminalDepth < c.neighbourDepth D j w) :
    c.terminalDepth < endDepth D j w := by
  by_contra hc; push Not at hc
  have a1 := Real.smoothTransition.nonneg (endDepth D j w - c.initialDepth)
  have a2 := Real.smoothTransition.le_one (endDepth D j w - c.initialDepth)
  have e : c.neighbourDepth D j w = endDepth D j w * smoothStep (endDepth D j w - c.initialDepth) := rfl
  nlinarith [mul_nonneg (sub_nonneg.2 hc) a1, mul_nonneg hs (sub_nonneg.2 a2)]

end MonopoleEquations.ModelPotentialValues

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ModelPotentialValues

theorem pullbackPotentialEqTubeModel [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact CornerErrorTermExpansion] [Fact CornerChartProperties] : PullbackPotentialEqTubeModel := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : CornerChartProperties), eventually_admissibleConstants]
    with c hdb hla hcc hq
  intro t D p hp hcase
  obtain ⟨-, -, -, -, -, hS2, -, -, hs3, hDB⟩ := hdb
  obtain ⟨hq1, hq2, hq3⟩ := hq
  obtain ⟨-, hdom, -, -, hone, hext⟩ := hDB D
  have hpd : p ∈ tubeDomain c.parameters D := (hdom p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
  obtain ⟨j0, hj0⟩ := exists_neighbourDepth_eq_zero_of_ne c D p.2 (by linarith) (by linarith) (hone p.2)
  obtain ⟨-, hc2, -, -, -, j', hj', htri⟩ := hcc D j0
  obtain ⟨-, hdeep, -⟩ := hla D
  obtain ⟨hlD, hlnb, hlo⟩ := hdeep p hp
  have hlam : ∀ F, F ≠ D → F ≠ neighborFace D j0 → c.depth F (tubeChart c.parameters D p) = 0 := by
    intro F h1 h2
    by_cases hF : ∃ j, F = neighborFace D j
    · obtain ⟨j, rfl⟩ := hF
      rw [hlnb j, hj0 j (fun h => h2 (by rw [h]))]
    · push Not at hF; exact hlo F h1 hF
  have hbe : ∀ F, F ≠ D → F ≠ neighborFace D j0 → c.depthCutoff F (tubeChart c.parameters D p) = 0 := by
    intro F h1 h2; unfold ConstantChoice.depthCutoff; rw [hlam F h1 h2]; exact smoothStep_eq_zero_of_nonpos (by linarith)
  have hlE : c.depth (neighborFace D j0) (tubeChart c.parameters D p) = c.neighbourDepth D j0 p.2 := hlnb j0
  have eRT : extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (tubeChart c.parameters D p) = tubeLogDensityRatio c.parameters D p := hext _ p hpd
  have eRP : extendByZero c.parameters D (fun p => pantsEndLogDensity D j0 p.2) (tubeChart c.parameters D p) = pantsEndLogDensity D j0 p.2 := hext _ p hpd
  have hc : c.depthCutoff (neighborFace D j0) (tubeChart c.parameters D p) = 0 ∨ (c.depthCutoff D (tubeChart c.parameters D p) = 1 ∧
      extendByZero c.parameters (neighborFace D j0) (tubeLogDensityRatio c.parameters (neighborFace D j0)) (tubeChart c.parameters D p) +
        extendByZero c.parameters (neighborFace D j0) (fun p => pantsEndLogDensity (neighborFace D j0) j' p.2) (tubeChart c.parameters D p) =
      extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (tubeChart c.parameters D p) + extendByZero c.parameters D (fun p => pantsEndLogDensity D j0 p.2) (tubeChart c.parameters D p)) := by
    by_cases hl : c.neighbourDepth D j0 p.2 ≤ c.terminalDepth
    · left; unfold ConstantChoice.depthCutoff; rw [hlE]; exact smoothStep_eq_zero_of_nonpos (by linarith)
    · right
      push Not at hl
      have hR : c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D p := by
        rcases hcase with h | h
        · exact h
        · exact absurd (h j0) (not_le.2 hl)
      refine ⟨by unfold ConstantChoice.depthCutoff; rw [hlD]; exact smoothStep_eq_one_of_one_le (by linarith), ?_⟩
      have hbd := terminalDepth_lt_endDepth_of_lt_neighbourDepth c D j0 p.2 (by linarith) hl
      obtain ⟨z, hz1, hz2, hcm, hraw, hbdz⟩ := hc2 p hp (by linarith)
      obtain ⟨Rc, κ, hRc⟩ := hq3 D j0
      have h1 := norm_le_exp_of_le_neg_mul_logNorm z.1 hz1 (faceMultiplicity D) (faceMultiplicity_eq_one_or_two D) c.terminalDepth (by linarith) (by rw [← hraw]; linarith)
      have h2 := norm_le_exp_of_le_neg_mul_logNorm z.2 hz2 (neighborFaceMultiplicity D j0) (by unfold neighborFaceMultiplicity; exact faceMultiplicity_eq_one_or_two _) c.terminalDepth (by linarith)
        (by rw [← hbdz]; linarith)
      obtain ⟨-, hrP, hRT, hX, hY⟩ := hRc z h1 h2 hz1 hz2
      have hco : cornerChart c.parameters D j0 z = tubeChart c.parameters D p := by
        show tubeChart c.parameters D (cornerCoordinates D j0 z) = _; rw [hcm]
      rw [hco] at hX hY
      rw [hX, hY j' hj', eRT, eRP, ← hcm, hRT, hrP]; ring
  have hHh : c.overlapCorrection (tubeChart c.parameters D p) = smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth) * tubeLogDensityRatio c.parameters D p +
      smoothStep (c.neighbourDepth D j0 p.2 - c.terminalDepth) * pantsEndLogDensity D j0 p.2 := by
    rw [overlapCorrection_eq c rfl hj' _ hbe hc, eRT, eRP]
    unfold ConstantChoice.depthCutoff; rw [hlD, hlE]
  have hsum := sum_selfInteractionTerm_add_farPotential_eq c t rfl hj' htri _ hlam
  rw [hlD, hlE] at hsum
  have hRTd : tubeLogDensityRatio c.parameters D p = logVolumeDensity (tubeChart c.parameters D p) + logAbsDetFDeriv (tubeChart c.parameters D) p + 2 * logNorm p.1 - pantsLogDensity p.2 := rfl
  have huB := basePotential_eq_of_neighbourDepth_eq_zero c t D p.2 j0 hj0 (by linarith)
  have hlt := triangularEndDepthSum_eq_of_neighbourDepth_eq_zero c D p.2 j0 hj0
  unfold volumeFormPullback ConstantChoice.potential ConstantChoice.tubeModelPotential
  rw [huB, hlt]
  split_ifs at hsum ⊢ <;> (try simp only [add_zero]) <;> linear_combination hsum - hHh - hRTd

instance instFactModelPotentialIdentity [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact CornerErrorTermExpansion] [Fact CornerChartProperties] : Fact PullbackPotentialEqTubeModel := ⟨pullbackPotentialEqTubeModel⟩

theorem cornerToricForm [Fact DepthFunctionProperties] [Fact CornerErrorTermExpansion] [Fact CornerChartProperties] : CornerToricForm := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : CornerChartProperties), eventually_admissibleConstants] with c hdb hcc hq
  intro D j
  obtain ⟨-, -, -, -, -, hS2, -, -, hs3, hDB⟩ := hdb
  obtain ⟨hq1, hq2, hq3⟩ := hq
  obtain ⟨-, hdom, -, -, -, hext⟩ := hDB D
  obtain ⟨hc1, -, -, -, -, j', hj', htri⟩ := hcc D j
  obtain ⟨Rc, κ, hRc⟩ := hq3 D j
  refine ⟨κ, fun t z hz1 hz2 hR hl => ?_⟩
  obtain ⟨hdp, -, -, -, -, -, hlD, hlE, hlo, -, -⟩ := hc1 z hz1 hz2 (by linarith) (by linarith)
  have h1 := norm_le_exp_of_le_neg_mul_logNorm z.1 hz1 (faceMultiplicity D) (faceMultiplicity_eq_one_or_two D) c.terminalDepth (by linarith) (by linarith)
  have h2 := norm_le_exp_of_le_neg_mul_logNorm z.2 hz2 (neighborFaceMultiplicity D j) (by unfold neighborFaceMultiplicity; exact faceMultiplicity_eq_one_or_two _) c.terminalDepth (by linarith) (by linarith)
  obtain ⟨hpb, hrP, hRT, hX, hY⟩ := hRc z h1 h2 hz1 hz2
  have hpd : cornerCoordinates D j z ∈ tubeDomain c.parameters D := (hdom _ hdp.1 hdp.2.1 hdp.2.2.1 (by linarith [hdp.2.2.2])).1
  have hbe : ∀ F, F ≠ D → F ≠ neighborFace D j → c.depthCutoff F (cornerChart c.parameters D j z) = 0 := by
    intro F h1 h2; unfold ConstantChoice.depthCutoff; rw [hlo F h1 h2]; exact smoothStep_eq_zero_of_nonpos (by linarith)
  have hbD : c.depthCutoff D (cornerChart c.parameters D j z) = 1 := by unfold ConstantChoice.depthCutoff; rw [hlD]; exact smoothStep_eq_one_of_one_le (by linarith)
  have hbE : c.depthCutoff (neighborFace D j) (cornerChart c.parameters D j z) = 1 := by unfold ConstantChoice.depthCutoff; rw [hlE]; exact smoothStep_eq_one_of_one_le (by linarith)
  have eRT : extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (cornerChart c.parameters D j z) = tubeLogDensityRatio c.parameters D (cornerCoordinates D j z) := hext _ _ hpd
  have eRP : extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) (cornerChart c.parameters D j z) = pantsEndLogDensity D j (cornerCoordinates D j z).2 := hext _ _ hpd
  have hHh : c.overlapCorrection (cornerChart c.parameters D j z) = Rc z := by
    rw [overlapCorrection_eq c rfl hj' _ hbe (Or.inr ⟨hbD, by rw [hX, hY j' hj', eRT, eRP, hRT, hrP]; ring⟩),
      hbD, hbE, eRT, eRP, hRT, hrP]; ring
  have hsum := sum_selfInteractionTerm_add_farPotential_eq c t rfl hj' htri _ hlo
  rw [hlD, hlE] at hsum
  unfold volumeFormPullback at hpb ⊢
  unfold ConstantChoice.potential
  split_ifs at hsum ⊢ <;> linear_combination hpb - hHh + hsum

instance instFactCornerToricForm [Fact DepthFunctionProperties] [Fact CornerErrorTermExpansion] [Fact CornerChartProperties] :
    Fact CornerToricForm := ⟨cornerToricForm⟩

end MonopoleEquations.BubbleGluing
