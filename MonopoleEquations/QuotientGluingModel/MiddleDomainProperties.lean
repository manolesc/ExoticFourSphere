import MonopoleEquations.QuotientGluingModel.MiddleDomainTubeStripIff
import MonopoleEquations.QuotientGluingModel.HorizontalNegLogNormBounds
import MonopoleEquations.QuotientGluingModel.VerticalLogNormBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripMembership
open MonopoleEquations.BubbleGluing

theorem fifty_lt_scaledLogNorm_of_le_relativeNormalSize (g : GluingData) (hP : g.CutoffProfileProperties) (hR : g.FromNormalizedProperties) (hN : g.TubeNeighborProperties) (D : TubeFace) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe (-50))
    (hrel : Real.exp (-g.depth / 100) ≤ relativeNormalSize g.params D (g.fromNormalized D p)) : 50 < g.scaledLogNorm p.1 := by
  by_contra hc
  push Not at hc
  have h1 := hR.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  have h2 : p.2 ≠ 0 := hp.1
  have h3 : p.2 ≠ 1 := hp.2.1
  have hρ := logNorm_le_depth_div_of_scaledLogNorm_le g hP p.1 hc
  have hc1 := hP.tubeRadius_bounds.2.2.1
  cases D with
  | vertical =>
    rcases logNorm_localCoordAtOne_le_or_logNorm_le_of_vertical g hP p h1 hρ transitionAtZero (fun h => one_le_norm_transitionAtZero _ hc1 _ h) (neckProfileAtZero p.2) rfl
      (by rw [← relativeNormalSize_fromNormalized_vertical g .vertical (Or.inl rfl)]; exact hrel) with hX | hf
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hX
      exact false_of_neighborLogRadius_lt g hN _ 2 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hf
      exact false_of_neighborLogRadius_lt g hN _ 0 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | verticalDeck =>
    rcases logNorm_localCoordAtOne_le_or_logNorm_le_of_vertical g hP p h1 hρ transitionAtZero (fun h => one_le_norm_transitionAtZero _ hc1 _ h) (neckProfileAtZero p.2) rfl
      (by rw [← relativeNormalSize_fromNormalized_vertical g .verticalDeck (Or.inr (Or.inl rfl))]; exact hrel) with hX | hf
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hX
      exact false_of_neighborLogRadius_lt g hN _ 2 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hf
      exact false_of_neighborLogRadius_lt g hN _ 0 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | verticalInv =>
    rcases logNorm_localCoordAtOne_le_or_logNorm_le_of_vertical g hP p h1 hρ transitionAtZero (fun h => one_le_norm_transitionAtZero _ hc1 _ h) (neckProfileAtZero p.2) rfl
      (by rw [← relativeNormalSize_fromNormalized_vertical g .verticalInv (Or.inr (Or.inr rfl))]; exact hrel) with hX | hf
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hX
      exact false_of_neighborLogRadius_lt g hN _ 2 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hf
      exact false_of_neighborLogRadius_lt g hN _ 0 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | verticalInvDeck =>
    rcases logNorm_localCoordAtOne_le_or_logNorm_le_of_vertical g hP p h1 hρ transitionAtInfinity (fun h => one_le_norm_transitionAtInfinity _ hc1 _ h) (neckProfileAtInfinity p.2) rfl
      (by rw [← relativeNormalSize_fromNormalized_verticalInvDeck g]; exact hrel) with hX | hf
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hX
      exact false_of_neighborLogRadius_lt g hN _ 2 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hf
      exact false_of_neighborLogRadius_lt g hN _ 1 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | horizontal =>
    have := le_scaledLogNorm_of_le_logNorm g hP _ _ (le_logNorm_snd_of_horizontal_of_le_relativeNormalSize g hP .horizontal (Or.inl rfl) p h1 hρ hrel)
    exact false_of_neighborLogRadius_lt g hN _ 1 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | horizontalNegDeck =>
    have := le_scaledLogNorm_of_le_logNorm g hP _ _ (le_logNorm_snd_of_horizontal_of_le_relativeNormalSize g hP .horizontalNegDeck (Or.inr rfl) p h1 hρ hrel)
    exact false_of_neighborLogRadius_lt g hN _ 1 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | horizontalDeck =>
    have := scaledLogNorm_le_of_logNorm_le g hP _ _ (logNorm_localCoordAtOne_le_of_horizontalDeck g hP p h1 h2 h3 hρ hrel)
    exact false_of_neighborLogRadius_lt g hN _ 2 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
  | horizontalNeg =>
    rcases le_logNorm_or_logNorm_le_of_horizontalNeg g hP p h1 h2 hρ hrel with hw | hw
    · have := le_scaledLogNorm_of_le_logNorm g hP _ _ hw
      exact false_of_neighborLogRadius_lt g hN _ 1 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)
    · have := scaledLogNorm_le_of_logNorm_le g hP _ _ hw
      exact false_of_neighborLogRadius_lt g hN _ 0 p hp hu (by simp [GluingData.neighborOffset]; linarith) (by simp [GluingData.neighborOffset, neighborLogRadius]; linarith)

end MonopoleEquations.TubeStripMembership

namespace MonopoleEquations.BubbleGluing

theorem middleDomainPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] : MiddleDomainPropertiesHold := fun g hg =>
  ⟨fun D p hρ => MonopoleEquations.TubeStripMembership.normalizedTubeChart_mem_middleDomain_iff_mem_tubeStrip g ((Fact.out : NormalizationPropertiesHold) g hg) ((Fact.out : TubeStripPropertiesHold) g hg)
      ((Fact.out : NeighborPropertiesHold) g hg) D p hρ,
    fun D p hp hu hrel => MonopoleEquations.TubeStripMembership.fifty_lt_scaledLogNorm_of_le_relativeNormalSize g ((Fact.out : ParameterBoundsHold) g hg) ((Fact.out : NormalizationPropertiesHold) g hg)
      ((Fact.out : NeighborPropertiesHold) g hg) D p hp hu hrel⟩

instance instFactMiddleDomainPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] : Fact MiddleDomainPropertiesHold := ⟨middleDomainPropertiesHold⟩

end MonopoleEquations.BubbleGluing
