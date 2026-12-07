import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsBubbleTreeNodeGauge_holds [Fact BubbleTreeNeckConvergence] [Fact BubbleTreeCombinatorics] [Fact ExistsUniformNeckUnitaryOfDecay] : ExistsBubbleTreeNodeGauge := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC
  have hE := (Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC
  have hT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC
  have hfin : ∀ v, (T.childAttachPoints v).Finite := fun v => (hT.2.2.1 v).1
  have key : ∀ v, ∃ i ∈ unitary (GaugeAmbientAlgebra r s),
      (∀ u, T.parent v = some u → HasNeckAlmostFlatGauge (l : Filter ι) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v)
        (gv v) (T.bubble v).clutchingMap (zv u) (lam u) (T.rescalingLinearSeq 𝒟 z zv u) (gv u) i) ∧
      (T.parent v = none → HasNeckAlmostFlatGauge (l : Filter ι) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v)
        (gv v) (T.bubble v).clutchingMap (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
        (fun n => g n (T.chartIndex v)) i) := by
    intro v
    obtain ⟨hFv, hNv, hEs, hEn, hA⟩ := hE v
    rcases h : T.parent v with _ | u
    · have hρ : parentScale T.parent lam v = fun _ => (1 : ℝ) := by
        funext n
        simp [parentScale, h]
      rw [hρ] at hNv
      obtain ⟨hsm, K', hK', -, hF'⟩ := hA (T.chartIndex v)
      obtain ⟨i, hi, hD⟩ := (Fact.out : ExistsUniformNeckUnitaryOfDecay) r s ι l (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v)
        (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (T.limitRescalingLinear 𝒟 v) (fun _ => 0) (fun _ => 1)
        (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ RealFourSpace) (𝒜.chartTarget (T.chartIndex v)) (T.attachingPoint v)
        (gv v) (fun n => g n (T.chartIndex v)) (T.bubble v) (coordinatePotential ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.configuration.configuration.potential (T.chartIndex v)))
        (T.childAttachPoints v) K' (hEn h) (hC.bubble_isSmoothAntiSelfDual v) (hfin v) hK' hFv hF' hsm hNv
      exact ⟨i, hi, fun u hu => by simp at hu, fun _ => hD⟩
    · have hρ : parentScale T.parent lam v = lam u := by
        funext n
        simp [parentScale, h]
      rw [hρ] at hNv
      have hch : T.chartIndex v = T.chartIndex u := (hC.parent_lt_and_basePoint_eq v u h).2.2
      have hFu := (hE u).1
      have hf : coordinatePotentialSeq 𝒟 z (T.chartIndex u) = coordinatePotentialSeq 𝒟 z (T.chartIndex v) := by rw [hch]
      rw [hf] at hFu
      obtain ⟨i, hi, hD⟩ := (Fact.out : ExistsUniformNeckUnitaryOfDecay) r s ι l (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v)
        (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (T.limitRescalingLinear 𝒟 v) (zv u) (lam u) (T.rescalingLinearSeq 𝒟 z zv u) (T.limitRescalingLinear 𝒟 u) univ (T.attachingPoint v)
        (gv v) (gv u) (T.bubble v) (T.bubble u).potential (T.childAttachPoints v) (T.childAttachPoints u) (hEs u h) (hC.bubble_isSmoothAntiSelfDual v) (hfin v) (hfin u)
        hFv (by rw [← compl_eq_univ_sdiff]; exact hFu) (hC.bubble_isSmoothAntiSelfDual u).contDiff_potential.contDiffOn hNv
      refine ⟨i, hi, fun u' hu' => ?_, fun hn => by simp at hn⟩
      obtain rfl : u = u' := by simpa using hu'
      exact hD
  choose ι' h1 h2 h3 using key
  exact ⟨ι', { gaugeIdentification_mem_unitary := h1, hasNeckAlmostFlatGauge_of_parent := h2, neckData_of_parent_eq_none := h3 }⟩

instance instFactBubbleTreeFibreIdentification [Fact BubbleTreeNeckConvergence] [Fact BubbleTreeCombinatorics]
    [Fact ExistsUniformNeckUnitaryOfDecay] : Fact ExistsBubbleTreeNodeGauge := ⟨existsBubbleTreeNodeGauge_holds⟩

end MonopoleEquations
