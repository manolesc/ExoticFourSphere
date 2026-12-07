import MonopoleEquations.ControlledCharts.FoldNormalizedTubeChart
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma logNorm_horizontalNegFoldingMap_snd (p : ComplexTwoSpace) : logNorm (horizontalNegFoldingMap p).2 = -logNorm p.2 := by
  simp only [horizontalNegFoldingMap]; rw [logNorm_inv, logNorm_conj]

lemma mem_deepLocus_of_mem_tubeStrip [Fact BubbleGluing.MiddleDomainPropertiesHold] {c : ConstantChoice} {g : GluingData} (hc : ConstantInequalities c) (hgk : g.params = c.parameters) (hg : g.IsAdmissible) {C : ℝ}
    (hC : C ≤ g.depth / 4) (hL : 0 < g.depth)
    (hDep : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, g.scaledLogNorm p.1 < 50 → g.normalizedTubeChart D p ∈ g.middleDomain → D ≠ .horizontalDeck → g.fromNormalized D p ∈ c.deepLocus D ∧
      g.depth / 100 ≤ tubeLogWeight c.initialDepth D (g.fromNormalized D p) ∧
      |2 * tubeLogWeight c.initialDepth D (g.fromNormalized D p) + c.triangularEndDepthSum D (g.fromNormalized D p).2 - 2 * g.depth + 2 * faceMultiplicity D * logNorm p.1 -
        if D = .horizontalNeg then 2 * c.neighbourDepth D 2 (g.fromNormalized D p).2 else 0| ≤ C)
    (hNear : ∀ u ∈ g.middleDomain, IsShallow c (3 / 2 * g.depth) u → u ∈ c.potentialDomain (scaleParameter c g.depth))
    (hLam : ∀ p ∈ c.deepLocus .horizontalNeg, c.depth .horizontalNeg (tubeChart c.parameters .horizontalNeg p) = tubeLogWeight c.initialDepth .horizontalNeg p ∧
      ∀ E, E ≠ .horizontalNeg → (∀ j, E ≠ neighborFace .horizontalNeg j) → c.depth E (tubeChart c.parameters .horizontalNeg p) = 0)
    {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontalNeg 1) (hlx : c.terminalDepth + 2 ≤ |logNorm x.2|) :
    x ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.fromNormalized .horizontalNeg x ∈ tubeDomain c.parameters .horizontalNeg ∧ g.fromNormalized .horizontalNeg x ∈ c.deepLocus .horizontalNeg ∧
      g.depth / 100 ≤ tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg x) ∧ tubeChart c.parameters .horizontalNeg (g.fromNormalized .horizontalNeg x) ∈ c.potentialDomain (scaleParameter c g.depth) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hx
  have hs : x ∈ g.tubeStrip .horizontalNeg 50 := ⟨a1, a2, a3, a4, by linarith, a6⟩
  have hlr : g.scaledLogNorm x.1 < 50 := by linarith
  obtain ⟨hdN, hMt⟩ := (((Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg).mem_middleDomain_iff_mem_tubeStrip .horizontalNeg x hlr).mpr hs
  have hdom : g.fromNormalized .horizontalNeg x ∈ tubeDomain c.parameters .horizontalNeg := by rw [← hgk]; exact hdN.2.2
  obtain ⟨hDeep, hraw, hest⟩ := hDep .horizontalNeg x hdN hlr hMt (by decide)
  have hl2 : logNorm (g.fromNormalized .horizontalNeg x).2 = logNorm x.2 := logNorm_fromNormalized_snd g x
  have hlt : 0 ≤ c.triangularEndDepthSum .horizontalNeg (g.fromNormalized .horizontalNeg x).2 ∧ c.neighbourDepth .horizontalNeg 2 (g.fromNormalized .horizontalNeg x).2 = 0 := by
    have := hc.initialDepth_le_terminalDepth; have := two_le_initialDepth hc
    rcases le_abs'.mp hlx with h | h
    · have h' : logNorm (g.fromNormalized .horizontalNeg x).2 < -(c.terminalDepth + 1) := by rw [hl2]; linarith
      rw [triangularEndDepthSum_horizontalNeg_of_logNorm_lt hc h', (neighbourDepth_horizontalNeg_of_logNorm_lt hc h').2.2]
      exact ⟨by linarith, rfl⟩
    · have h' : c.terminalDepth + 1 < logNorm (g.fromNormalized .horizontalNeg x).2 := by rw [hl2]; linarith
      rw [triangularEndDepthSum_horizontalNeg_of_lt_logNorm hc h', (neighbourDepth_horizontalNeg_of_lt_logNorm hc h').2.2]
      have := hc.initialDepth_le_terminalDepth; have := two_le_initialDepth hc
      exact ⟨by linarith, rfl⟩
  have hlg1 : -(g.depth / 1000) < logNorm x.1 := by
    have h0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity
    have := a4
    unfold GluingData.scaledLogNorm at this
    rw [lt_div_iff₀ h0] at this
    unfold GluingData.heightUnit at this
    linarith
  have hmD : faceMultiplicity .horizontalNeg = 1 := by simp [faceMultiplicity, isVertical]
  rw [if_pos rfl, hlt.2, hmD] at hest
  have hraw2 : tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg x) ≤ 3 / 2 * g.depth := by
    have := (abs_le.mp hest).2
    linarith [hlt.1]
  have hShal : IsShallow c (3 / 2 * g.depth) (g.normalizedTubeChart .horizontalNeg x) := by
    unfold IsShallow
    simp only [GluingData.normalizedTubeChart, hgk]
    rw [(hLam _ hDeep).1, (hLam _ hDeep).2 .horizontalDeck (by decide) (by intro j; fin_cases j <;> decide)]
    exact ⟨hraw2, by positivity⟩
  have hReg := hNear _ hMt hShal
  simp only [GluingData.normalizedTubeChart, hgk] at hReg
  exact ⟨hdN, hdom, hDeep, hraw, hReg⟩

end MonopoleEquations.FoldChartGluing
