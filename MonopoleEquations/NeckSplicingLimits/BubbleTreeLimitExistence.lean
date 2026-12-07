import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsBubbleTreeLimit_holds [Fact StabilizedSolutionsControlled] [Fact BaseLimitInRegion] [Fact BubbleTreeExtractionExists] [Fact ExistsBubbleTreeNodeGauge] [Fact CokernelFamilyConvergesOnBase]
    [Fact CokernelFamilyConvergesOnBubbles] [Fact CokernelInnerConvergesToSum] [Fact SectionInnerCokernelConverges] [Fact LimitCokernelSpannedByFrame] [Fact LimitDimSumLe] [Fact BubbleTreeConvergenceInAllCharts] : ExistsBubbleTreeLimit := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p b ε hCh
  refine ⟨8 * Real.pi ^ 2, by positivity, ?_⟩
  intro ι l k z χ c d hc hev
  obtain ⟨κ, B', z', S, g, m, hfam, hbd, hlim, hreg, ht, hlev⟩ :=
    (Fact.out : BaseLimitInRegion) r s V X P 𝒜 B hB 𝒟 hSet p b ε c hCh hc ι l z
      (hev.mono fun n h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hctl0 := (Fact.out : StabilizedSolutionsControlled) r s V X P 𝒜 B hB 𝒟 hSet p κ hCh.isAdmissible_and_pos.1 hCh.extension_isAdmissible
  obtain ⟨T₀, zv, lam, gv, rfl, rfl, hcore, hvctl, hnorm, hstab⟩ :=
    (Fact.out : BubbleTreeExtractionExists) r s V X P 𝒜 B hB 𝒟 hSet p κ ι l z B' z' S g m k hctl0 hbd hlim
  have hH₀ : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T₀ S g m zv lam gv κ :=
    ⟨hCh.isAdmissible_and_pos.1, hfam, hlim, hcore, hvctl, (hCh.bounds_of_memThickenedRegion _ _ hreg ht).2.2.1⟩
  obtain ⟨ι', hnode₁⟩ := (Fact.out : ExistsBubbleTreeNodeGauge) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T₀ S g m zv lam gv hcore
  have hXi : ∀ i, IsBoundedChiralAdjointFamily (l : Filter ι) 𝒟 p z (fun n => χ n i) := fun i =>
    hev.mono fun n h => ⟨h.2.2.2.1.1 i, by rw [h.2.2.2.1.2.1 i i]; simp⟩
  have hroot := fun i => (Fact.out : CokernelFamilyConvergesOnBase) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T₀ S g m zv lam gv κ hH₀
    (fun n => χ n i) (hXi i)
  have hbub := fun i => (Fact.out : CokernelFamilyConvergesOnBubbles) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T₀ S g m zv lam gv κ hH₀
    (fun n => χ n i) (hXi i)
  choose ξ' hξ'mem hξ'conv using hroot
  choose ψ hψmem hψconv using hbub
  let T : BubbleTree B p.numWords k := { T₀ with gaugeIdentification := ι', baseComponent := ξ', bubbleComponent := ψ }
  have hcoreT : BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv :=
    ⟨hcore.tendstoModGaugeOffFinite, hcore.energyConcentration, hcore.mem_iff_exists_basePoint, hcore.eventually_time_mem_and_isSmoothConfiguration, hcore.parent_lt_and_basePoint_eq, hcore.basePoint_mem_source, hcore.siblings_distinct, hcore.bubble_isSmoothAntiSelfDual, hcore.isBlowUpSequenceAt,
      hcore.scale_ratio_tendsto_zero, hcore.tendstoRescaledPotentialAwayFrom, hcore.neckPointwiseDecay_fieldStrength⟩
  have hHT : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ :=
    ⟨hH₀.thickening_isAdmissible, hH₀.isJetBoundedFamily, hH₀.isSolutionFamilyLimit, hcoreT, hvctl, hH₀.isBlockwiseSurjective⟩
  have hnodeT : BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv := ⟨hnode₁.gaugeIdentification_mem_unitary, hnode₁.hasNeckAlmostFlatGauge_of_parent, hnode₁.neckData_of_parent_eq_none⟩
  have hprof : ∀ i, IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv (fun n => χ n i) (ξ' i) (ψ i) := fun i =>
    ⟨hXi i, ⟨hξ'mem i, hψmem i⟩, hξ'conv i, hψconv i⟩
  have hon : ∀ i j, T.componentInner 𝒟.metric i j = if i = j then 1 else 0 := by
    intro i j
    have h1 := (Fact.out : CokernelInnerConvergesToSum) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT
      (fun n => χ n i) (ξ' i) (ψ i) (fun n => χ n j) (ξ' j) (ψ j) (hprof i) (hprof j)
    have h2 : Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (χ n i) (χ n j)) (l : Filter ι)
        (𝓝 (if i = j then (1 : ℝ) else 0)) :=
      tendsto_const_nhds.congr' (hev.mono fun n h => (h.2.2.2.1.2.1 i j).symm)
    exact tendsto_nhds_unique h1 h2
  have hmemT : ∀ i, T.baseComponent i ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration ∧ ∀ v, T.bubbleComponent i v ∈ (T.bubble v).chiralAdjointL2Kernel P :=
    fun i => ⟨hξ'mem i, hψmem i⟩
  have hspan := (Fact.out : LimitCokernelSpannedByFrame) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT χ
    (hev.mono fun n h => h.2.2.2.1) hmemT hon
  have hok : T.IsAdmissible 𝒟 (8 * Real.pi ^ 2) := by
    refine ⟨hreg.isSolution, ?_, hcore.basePoint_mem_source, ?_, hcore.siblings_distinct, hcore.bubble_isSmoothAntiSelfDual, hstab, hmemT, hon, hspan⟩
    · intro v u h
      obtain ⟨h1, h2, h3⟩ := hcore.parent_lt_and_basePoint_eq v u h
      exact ⟨h1, h2, h3, (hnorm.spinFrame_snd_eq_one v).trans (hnorm.spinFrame_snd_eq_one u).symm⟩
    · intro v
      exact ⟨(hcore.isBlowUpSequenceAt v).norm_rotation_eq_one.1, (hcore.isBlowUpSequenceAt v).norm_rotation_eq_one.2, hnode₁.gaugeIdentification_mem_unitary v⟩
  refine ⟨T, S, g, m, lam, hok, ⟨hnorm.spinFrame_snd_eq_one, hnorm.centered_and_scaled_of_energy_pos, hnorm.exists_two_children_of_mass_eq_zero⟩, hreg, hlim, hcore.mem_iff_exists_basePoint, ?_, ?_, ?_, ?_⟩
  · intro hn
    exact hlev ⟨T₀.basePoint ⟨0, Nat.pos_of_ne_zero hn⟩, (hcore.mem_iff_exists_basePoint _).2 ⟨_, rfl⟩⟩
  · exact (Fact.out : LimitDimSumLe) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT d
      (hev.mono fun n h => h.2.2.2.2)
  · intro i
    have h := (Fact.out : SectionInnerCokernelConverges) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT
      (fun n => χ n i) (ξ' i) (ψ i) (hprof i)
    simpa [BubbleTree.stabilizedSectionCoords] using h
  · intro ch' hch
    exact (Fact.out : BubbleTreeConvergenceInAllCharts) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hcoreT hnodeT χ
      (fun i => ⟨hev.mono fun n h => (h.2.2.2.1.1 i).1.1.2, (hξ'conv i).1, (hξ'conv i).2, hψconv i⟩) ch' hch

instance instFactBubbleTreeExists
    [Fact StabilizedSolutionsControlled] [Fact BaseLimitInRegion] [Fact BubbleTreeExtractionExists] [Fact ExistsBubbleTreeNodeGauge] [Fact CokernelFamilyConvergesOnBase] [Fact CokernelFamilyConvergesOnBubbles]
    [Fact CokernelInnerConvergesToSum] [Fact SectionInnerCokernelConverges] [Fact LimitCokernelSpannedByFrame] [Fact LimitDimSumLe] [Fact BubbleTreeConvergenceInAllCharts] : Fact ExistsBubbleTreeLimit :=
  ⟨existsBubbleTreeLimit_holds⟩

end MonopoleEquations
