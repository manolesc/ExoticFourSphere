import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TimeDependentFamilyConvergence

theorem tendstoSmoothLocally_of_tendsto_time [Fact TendstoSmoothLocallyClosureProperties] {ι : Type} (l : Ultrafilter ι) {U : Set RealFourSpace} (hU : IsOpen U)
    (F : ℝ × RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (t : ι → ℝ) (t' : ℝ)
    (ht : Tendsto t l (𝓝 t')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => F (t n, x)) (fun x => F (t', x)) := by
  have a1 := (Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace ℝ RealFourSpace ℝ l U
  have a2 := (Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace RealFourSpace ℝ ℝ l U
  have a3 := (Fact.out : TendstoSmoothLocallyClosureProperties) ι (ℝ × RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) ℝ ℝ l (univ ×ˢ U)
  have a4 := (Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (ℝ × RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) ℝ l U
  have c1 : TendstoSmoothLocally (l : Filter ι) U (fun n _ => t n) fun _ => t' := a1.2.2.1 t t' hU ht
  have c2 : TendstoSmoothLocally (l : Filter ι) U (fun _ x => x) (fun x => x) := a2.2.1 (fun x => x) hU contDiffOn_id
  have c3 : TendstoSmoothLocally (l : Filter ι) U (fun n x => (t n, x)) (fun x => (t', x)) :=
    (a1.2.2.2.1 _ _ _ _ c1 c2).1
  have c4 : TendstoSmoothLocally (l : Filter ι) (univ ×ˢ U) (fun _ => F) F :=
    a3.2.1 F (isOpen_univ.prod hU) hF
  exact a4.2.2.2.2.2.1 _ _ _ _ _ c3 c4 fun x hx => ⟨mem_univ _, hx⟩

end TimeDependentFamilyConvergence

open TimeDependentFamilyConvergence in
theorem bubbleTreeCombinatorics_holds [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyClosureProperties] : BubbleTreeCombinatorics := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv H
  have hfr : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (frameSeq 𝒟 z a) ((𝒟.metric T.configuration.time).frame a) := fun a =>
    tendstoSmoothLocally_of_tendsto_time l (𝒜.chart a).open_target (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (𝒟.isSmoothFamily_metric a)
      (fun n => (z n).time) T.configuration.time H.tendstoModGaugeOffFinite.tendsto_time
  have hbase : ∀ v, T.chartBasePoint v ∈ 𝒜.chartTarget (T.chartIndex v) := fun v => (𝒜.chart (T.chartIndex v)).map_source (H.basePoint_mem_source v).1
  have hv : ∀ v, ShrinkingAffineChart (l : Filter ι) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (T.chartBasePoint v) (T.limitRescalingLinear 𝒟 v) ∧
      |(T.limitRescalingLinear 𝒟 v).det| * ((𝒟.metric T.configuration.time).frame (T.chartIndex v)).volumeDensity (T.chartBasePoint v) = 1 := fun v => by
    have hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ ((z n).configuration.potential (T.chartIndex v)) (𝒜.chartTarget (T.chartIndex v)) :=
      H.eventually_time_mem_and_isSmoothConfiguration.mono fun n h => h.2.isConnection.smooth _
    have := (Fact.out : CoordinatePotentialComparison).2 r s V P 0 hS.isAdmissible ι l (𝒜.chartTarget (T.chartIndex v)) (frameSeq 𝒟 z (T.chartIndex v))
      ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v)
      ((𝒟.metric T.configuration.time).frame_isSmoothOn _) (hbase v) (hfr _) hA (H.isBlowUpSequenceAt v)
    exact ⟨this.1, this.2.1⟩
  have hbelow : ∀ v w, T.DescendsFrom v w → T.basePoint v = T.basePoint w ∧ T.chartIndex v = T.chartIndex w := by
    intro v w h
    induction h with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ h ih =>
      have := H.parent_lt_and_basePoint_eq _ _ h
      exact ⟨ih.1.trans this.2.1, ih.2.trans this.2.2⟩
  have hroot : ∀ v : Fin T.numVertices, ∃ v₀, T.parent v₀ = none ∧ T.DescendsFrom v v₀ := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      cases hp : T.parent v with
      | none => exact ⟨v, hp, Relation.ReflTransGen.refl⟩
      | some u =>
        obtain ⟨v₀, h0, hb⟩ := ih u (H.parent_lt_and_basePoint_eq v u hp).1
        exact ⟨v₀, h0, Relation.ReflTransGen.head hp hb⟩
  refine ⟨⟨⟨fun v => v.val, fun v u h => (H.parent_lt_and_basePoint_eq v u h).1⟩, fun v => (hv v).1, ?_, ?_⟩, hfr,
    fun v => ⟨(Set.finite_univ.subset (subset_univ _)).image _ |>.subset subset_rfl, hbase v, (hv v).2⟩,
    hbelow, ?_⟩
  · intro v u h
    obtain ⟨-, hp, hc⟩ := H.parent_lt_and_basePoint_eq v u h
    have hb : T.chartBasePoint v = T.chartBasePoint u := by simp only [BubbleTree.chartBasePoint, hp, hc]
    refine ⟨hb, ?_, (H.scale_ratio_tendsto_zero v u h).1, ?_⟩
    · have h1 := (hv v).2
      have h2 := (hv u).2
      rw [hb, hc] at h1
      have hne : ((𝒟.metric T.configuration.time).frame (T.chartIndex u)).volumeDensity (T.chartBasePoint u) ≠ 0 := fun h0 => by
        rw [h0] at h2; simp at h2
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    · obtain ⟨y, hy, he⟩ := (H.scale_ratio_tendsto_zero v u h).2
      refine ⟨y, hy, he.mono fun n hn => ?_⟩
      rw [hn, hc]
      rfl
  · intro v w u hne hv' hw
    exact (H.siblings_distinct v w hne (hv'.trans hw.symm)).2 (by simp [hv'])
  · intro x hx
    obtain ⟨v, hvx⟩ := (H.mem_iff_exists_basePoint x).1 hx
    obtain ⟨v₀, h0, hb⟩ := hroot v
    have hx0 : T.basePoint v₀ = x := (hbelow _ _ hb).1.symm.trans hvx
    refine ⟨v₀, h0, hx0, fun w hw => ?_⟩
    obtain ⟨w₀, hw0, hbw⟩ := hroot w
    have hx1 : T.basePoint w₀ = x := (hbelow _ _ hbw).1.symm.trans hw
    by_cases he : w₀ = v₀
    · exact he ▸ hbw
    · exact absurd (hx1.trans hx0.symm) ((H.siblings_distinct w₀ v₀ he (hw0.trans h0.symm)).1 hw0)

instance instFactBubbleTreeCombinatorics [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyClosureProperties] : Fact BubbleTreeCombinatorics :=
  ⟨bubbleTreeCombinatorics_holds⟩

end MonopoleEquations
