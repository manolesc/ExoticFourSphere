import MonopoleEquations.NeckSplicingLimits.SplicedApproximateKernelElement
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open BubbleSplicingSum in
theorem approxKernelGluing_exists [Fact BaseKernelTransplantExists] [Fact BubbleKernelTransplantExists] [Fact BubbleTreeCombinatorics] [Fact VertexBodiesDisjoint]
    [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] : ApproxKernelGluingExists := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hH J _ ϖ' ψ hϖ' hψ
    η hη
  have hn1 : (0 : ℝ) < T.numVertices + 1 := by positivity
  set ε := η / (T.numVertices + 1) with hεdef
  have hε : 0 < ε := div_pos hη hn1
  obtain ⟨O, hO, hSO, hroot⟩ := (Fact.out (p := BaseKernelTransplantExists)) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m
    zv lam gv κ hH J ϖ' hϖ' ε hε
  have hbub := fun v => (Fact.out (p := BubbleKernelTransplantExists)) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv
    κ hH v J (fun j => ψ j v) (fun j => hψ j v) ε hε
  choose Q hQsub hQc hQev using hbub
  have hgeo := eventually_splicedBubbleSupport_closed_disjoint hB 𝒟 hSet p l z T S g m zv lam gv hH.bubbleTreeConvergence O hO hSO Q
    (fun v => ⟨hQsub v, hQc v⟩)
  filter_upwards [hroot, eventually_all.2 hQev, hgeo, hH.bubbleTreeConvergence.eventually_time_mem_and_isSmoothConfiguration] with n hr hb hg hcfg
  obtain ⟨ϖr, hϖr1, hϖr2⟩ := hr
  choose σ hσ1 hσ2 using hb
  have hs := exists_splicePieces_eventuallyEq_zero_of_ne O hO (splicedBubbleSupport 𝒟 z T zv lam Q n) hg ϖr σ (fun j => (hϖr1 j).2) (fun v j => (hσ1 v j).2)
  have memb : ∀ j k, (splicePieces (ϖr j) (fun v => σ v j) k).1 ∈ B.negativeFieldCocycle.smoothSections := by
    intro j k
    cases k with
    | none => exact (hϖr1 j).1.1
    | some v => exact (hσ1 v j).1.1
  refine ⟨fun j => ∑ k, splicePieces (ϖr j) (fun v => σ v j) k, fun j => ?_, fun i j => ?_⟩
  · have := isApproximateKernelElement_sum_splicePieces hSet.isAdmissible p (𝒟.metric (z n).time) (z n).configuration hcfg.2 ε (ϖr j) (fun v => σ v j) (hϖr1 j).1
      (fun v => (hσ1 v j).1) (fun a x hx => let ⟨k₀, hk⟩ := hs a x hx; ⟨k₀, fun k hkk => hk k hkk j⟩)
    rwa [Fintype.card_fin, hεdef, mul_div_cancel₀ _ hn1.ne'] at this
  · obtain ⟨h1, h2⟩ := blockInner_sum_splicePieces hSet.isAdmissible (𝒟.metric (z n).time) (ϖr i) (ϖr j) (fun v => σ v i) (fun v => σ v j)
      (memb i) (memb j) (fun a x hx => let ⟨k₀, hk⟩ := hs a x hx;
        ⟨k₀, fun k hkk => ⟨(hk k hkk i).eq_of_nhds, (hk k hkk j).eq_of_nhds⟩⟩)
    rw [h1, h2]
    have key : ∀ (A A' : ℝ) (Bv Cv : Fin T.numVertices → ℝ), |A - A'| ≤ ε → (∀ v, |Bv v - Cv v| ≤ ε) →
        |A + ∑ v, Bv v - (A' + ∑ v, Cv v)| ≤ η := by
      intro A A' Bv Cv hA hBC
      have e : A + ∑ v, Bv v - (A' + ∑ v, Cv v) = (A - A') + ∑ v, (Bv v - Cv v) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [e]
      calc _ ≤ |A - A'| + ∑ v, |Bv v - Cv v| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ε + ∑ _v : Fin T.numVertices, ε := add_le_add hA (Finset.sum_le_sum fun v _ => hBC v)
        _ = η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hεdef]
          field_simp; ring
    exact ⟨key _ _ _ _ (hϖr2 i j).1 (fun v => (hσ2 v i j).1),
      key _ _ _ _ (hϖr2 i j).2 (fun v => (hσ2 v i j).2)⟩

instance instFactAllKernelTransplantsExist
    [Fact BaseKernelTransplantExists] [Fact BubbleKernelTransplantExists] [Fact BubbleTreeCombinatorics] [Fact VertexBodiesDisjoint] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] : Fact ApproxKernelGluingExists := ⟨approxKernelGluing_exists⟩

end MonopoleEquations
