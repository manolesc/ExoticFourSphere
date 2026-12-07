import MonopoleEquations.NeckSplicingLimits.RescaledFrameConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem bubbleTreeParallelTransportLimit_holds [Fact BubbleTreeNeckConvergence] [Fact BubbleTreeCombinatorics] [Fact TendstoTransportAcrossNeck] [Fact FramingAtInfinityProperties] [Fact TendstoSmoothLocallyClosureProperties] :
    BubbleTreeParallelTransportLimit := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC hN
  have hE := (Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC
  have hT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC
  have hfin : ∀ v, (T.childAttachPoints v).Finite := fun v => (hT.2.2.1 v).1
  refine ⟨?_, ?_⟩
  · intro v u h Y Y' θ μ Y₀ Y₀' θ₀ hθ₀ hY hY' hθ hμv hμu hK hne hK' hnon
    have hch : T.chartIndex v = T.chartIndex u := (hC.parent_lt_and_basePoint_eq v u h).2.2
    have hpt : T.basePoint v = T.basePoint u := (hC.parent_lt_and_basePoint_eq v u h).2.1
    obtain ⟨hFv, -, hEs, -, -⟩ := hE v
    have hEd := hEs u h
    have hFu := (hE u).1
    have hf : coordinatePotentialSeq 𝒟 z (T.chartIndex u) = coordinatePotentialSeq 𝒟 z (T.chartIndex v) := by rw [hch]
    rw [hf] at hFu
    have hθ0 : θ₀ ≠ 0 := by rintro rfl; simp at hθ₀
    obtain ⟨hinfU, hinfT, -⟩ := ((Fact.out : FramingAtInfinityProperties) r s (T.bubble v) (hC.bubble_isSmoothAntiSelfDual v)).1 Y₀ θ₀ hθ0
    have hinj : Function.Injective ((𝒟.metric T.configuration.time).frame (T.chartIndex v) (T.chartBasePoint v)) :=
      RescaledFrameConvergence.injective_of_isInvertible_comp _ _ hEd.tendsto_linear_isInvertible.2.1
    have hL : T.limitRescalingLinear 𝒟 u = frameLeftRightMulConj ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.chartBasePoint v) (T.spinFrame u) := by
      simp only [BubbleTree.limitRescalingLinear, BubbleTree.chartBasePoint, hch, hpt]
    have hnon' : ∀ σ : ℝ, 0 ≤ σ → T.limitRescalingLinear 𝒟 v θ₀ + σ • T.limitRescalingLinear 𝒟 u (Y₀' - T.attachingPoint v) ≠ 0 := by
      intro σ hσ h0
      apply hnon σ hσ
      apply hinj
      rw [hL] at h0
      simp only [BubbleTree.limitRescalingLinear, frameLeftRightMulConj, ContinuousLinearMap.comp_apply] at h0
      rw [map_add, map_smul, map_zero]
      exact h0
    have hd := RescaledFrameConvergence.tendsto_apply_rescalingMap_leftRightMulCLM (Fact.out : TendstoSmoothLocallyClosureProperties) l (𝒜.chartTarget (T.chartIndex v)) (frameSeq 𝒟 z (T.chartIndex v)) _
      (hT.2.1 (T.chartIndex v)) (T.chartBasePoint v) (hT.2.2.1 v).2.1 (zv v) (hC.isBlowUpSequenceAt v).tendsto_center (lam v) (hC.isBlowUpSequenceAt v).tendsto_scale_zero
      (T.spinFrame v) Y θ Y₀ θ₀ hY hθ
    have key := (Fact.out : TendstoTransportAcrossNeck) r s ι l (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v)
      (T.rescalingLinearSeq 𝒟 z zv v) (T.limitRescalingLinear 𝒟 v) (zv u) (lam u) (T.rescalingLinearSeq 𝒟 z zv u) (T.limitRescalingLinear 𝒟 u) univ (T.attachingPoint v) (gv v) (gv u)
      (T.bubble v) (T.bubble u).potential (T.childAttachPoints v) (T.childAttachPoints u) hEd (hC.bubble_isSmoothAntiSelfDual v) (hfin v) (hfin u) hFv
      (by rw [← compl_eq_univ_sdiff]; exact hFu) (hC.bubble_isSmoothAntiSelfDual u).contDiff_potential.contDiffOn (T.gaugeIdentification v) (hN.gaugeIdentification_mem_unitary v)
      (hN.hasNeckAlmostFlatGauge_of_parent v u h) Y Y' _ μ Y₀ Y₀' θ₀ hθ₀ hY hY' hd hμv hμu hK hne (subset_univ _) hK' hnon'
      hinfU hinfT
    have h3 : ∀ n, affineRescale (zv u n) (lam u n) (T.rescalingLinearSeq 𝒟 z zv u n) (Y' n) =
        rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv u n) (lam u n) (T.spinFrame u) (Y' n) := by
      intro n; rw [hch]; rfl
    refine key.congr (fun n => ?_)
    dsimp only
    rw [h3 n]
    rfl
  · intro v hv Y Y' θ μ Y₀ Y₀' θ₀ hθ₀ hY hY' hθ hμv hμ hK hne hYU hS' hnon
    obtain ⟨hFv, -, -, hEn, hA⟩ := hE v
    have hEd := hEn hv
    obtain ⟨hsm, K', hK'fin, hK'iff, hF'⟩ := hA (T.chartIndex v)
    have hθ0 : θ₀ ≠ 0 := by rintro rfl; simp at hθ₀
    obtain ⟨hinfU, hinfT, -⟩ := ((Fact.out : FramingAtInfinityProperties) r s (T.bubble v) (hC.bubble_isSmoothAntiSelfDual v)).1 Y₀ θ₀ hθ0
    have hb : T.chartBasePoint v = T.attachingPoint v := ((hC.basePoint_mem_source v).2 hv).symm
    have hatt : T.attachingPoint v ∈ 𝒜.chartTarget (T.chartIndex v) := hEd.isOpen_and_isOpen_and_mem.2.2
    have hseg : segment ℝ Y₀' (T.attachingPoint v) ⊆ 𝒜.chartTarget (T.chartIndex v) := (hS.hasConvexCharts (T.chartIndex v)).segment_subset hYU hatt
    have hK'' : ∀ w ∈ segment ℝ Y₀' (T.attachingPoint v), w ∈ K' → w = T.attachingPoint v :=
      fun w hw hwK => hS' w hw ((hK'iff w).1 hwK).2
    have hnon' : ∀ σ : ℝ, 0 ≤ σ →
        T.limitRescalingLinear 𝒟 v θ₀ + σ • (ContinuousLinearMap.id ℝ RealFourSpace) (Y₀' - T.attachingPoint v) ≠ 0 := by
      intro σ hσ
      have := hnon σ hσ
      simp only [BubbleTree.limitRescalingLinear, frameLeftRightMulConj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [hb]
      exact this
    have hd := RescaledFrameConvergence.tendsto_apply_rescalingMap_leftRightMulCLM (Fact.out : TendstoSmoothLocallyClosureProperties) l (𝒜.chartTarget (T.chartIndex v)) (frameSeq 𝒟 z (T.chartIndex v)) _
      (hT.2.1 (T.chartIndex v)) (T.chartBasePoint v) (hT.2.2.1 v).2.1 (zv v) (hC.isBlowUpSequenceAt v).tendsto_center (lam v) (hC.isBlowUpSequenceAt v).tendsto_scale_zero
      (T.spinFrame v) Y θ Y₀ θ₀ hY hθ
    have key := (Fact.out : TendstoTransportAcrossNeck) r s ι l (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v)
      (T.rescalingLinearSeq 𝒟 z zv v) (T.limitRescalingLinear 𝒟 v) (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
      (ContinuousLinearMap.id ℝ RealFourSpace) (𝒜.chartTarget (T.chartIndex v)) (T.attachingPoint v) (gv v) (fun n => g n (T.chartIndex v)) (T.bubble v)
      (coordinatePotential ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.configuration.configuration.potential (T.chartIndex v))) (T.childAttachPoints v) K' hEd (hC.bubble_isSmoothAntiSelfDual v) (hfin v) hK'fin
      hFv hF' hsm (T.gaugeIdentification v) (hN.gaugeIdentification_mem_unitary v) (hN.neckData_of_parent_eq_none v hv) Y Y' _ μ Y₀ Y₀' θ₀ hθ₀ hY hY' hd hμv
      (by simpa using hμ) hK hne hseg hK'' hnon' hinfU hinfT
    refine key.congr (fun n => ?_)
    have h3 : affineRescale 0 1 (ContinuousLinearMap.id ℝ RealFourSpace) (Y' n) = Y' n := by simp [affineRescale]
    dsimp only
    rw [h3]
    rfl

instance instFactBubbleTreeLinks
    [Fact BubbleTreeNeckConvergence] [Fact BubbleTreeCombinatorics] [Fact TendstoTransportAcrossNeck] [Fact FramingAtInfinityProperties] [Fact TendstoSmoothLocallyClosureProperties] :
    Fact BubbleTreeParallelTransportLimit := ⟨bubbleTreeParallelTransportLimit_holds⟩

end MonopoleEquations
