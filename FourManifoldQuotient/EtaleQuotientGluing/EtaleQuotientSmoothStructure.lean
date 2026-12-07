import FourManifoldQuotient.EtaleQuotientGluing.EtaleQuotientCharts

open scoped Manifold ContDiff Topology
open Set Filter

namespace FourManifoldQuotient
namespace EtaleQuotient

variable {ι : Type} {U : ι → Set ComplexTwoSpace} {R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop} {Y : Type} [TopologicalSpace Y]
  {e : ι → ComplexTwoSpace → Y}

lemma contMDiffAt_of_contDiffAt_chart_symm_comp (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) {f : ComplexTwoSpace → Y} {x : ComplexTwoSpace}
    (hc : ContinuousAt f x)
    (hd : ContDiffAt ℝ ∞ (linearEquivRealFourSpace ∘ ((chartDataAt hE hP (f x)).toOpenPartialHomeomorph hP).symm ∘ f) x) :
    letI := chartedSpace hE hP; ContMDiffAt modelComplexTwoSpace (𝓡 4) ∞ f x := by
  letI := chartedSpace hE hP
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  exact hd

lemma contMDiffAt_of_contDiffAt_comp_chart (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) {g : Y → ComplexTwoSpace} {y : Y}
    (hd : ContDiffAt ℝ ∞ (g ∘ ((chartDataAt hE hP y).toOpenPartialHomeomorph hP) ∘ linearEquivRealFourSpace.symm)
      (linearEquivRealFourSpace (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y))) :
    letI := chartedSpace hE hP; ContMDiffAt (𝓡 4) modelComplexTwoSpace ∞ g y := by
  letI := chartedSpace hE hP
  rw [contMDiffAt_iff_source]
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  exact hd.contDiffWithinAt

lemma mem_source_and_mem_target_of_mem_trans_source (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) {y1 y2 : Y} {w : RealFourSpace}
    (hw : w ∈ ((quotientChart hE hP y1).symm ≫ₕ quotientChart hE hP y2).source) :
    linearEquivRealFourSpace.symm w ∈ (chartDataAt hE hP y1).source ∧
      e (chartDataAt hE hP y1).index (linearEquivRealFourSpace.symm w) ∈ ((chartDataAt hE hP y2).toOpenPartialHomeomorph hP).target := by
  obtain ⟨h1, h2⟩ := hw
  exact ⟨h1.2, h2.1⟩

lemma contDiffAt_quotientChart_symm_trans (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (y1 y2 : Y) {w : RealFourSpace}
    (hw : w ∈ ((quotientChart hE hP y1).symm ≫ₕ quotientChart hE hP y2).source) :
    ContDiffAt ℝ ∞ (⇑((quotientChart hE hP y1).symm ≫ₕ quotientChart hE hP y2)) w := by
  obtain ⟨hS, ht⟩ := mem_source_and_mem_target_of_mem_trans_source hE hP hw
  obtain ⟨φ, hφ, hev⟩ := exists_contDiffAt_eventuallyEq_chart_symm_comp hE hP (chartDataAt hE hP y2) ((chartDataAt hE hP y1).source_subset hS) ht
  have hev' : (⇑((quotientChart hE hP y1).symm ≫ₕ quotientChart hE hP y2)) =ᶠ[𝓝 w] linearEquivRealFourSpace ∘ φ ∘ linearEquivRealFourSpace.symm :=
    (hev.comp_tendsto (linearEquivRealFourSpace.symm.continuous.tendsto w)).fun_comp linearEquivRealFourSpace
  have hd : ContDiffAt ℝ ∞ (linearEquivRealFourSpace ∘ φ ∘ linearEquivRealFourSpace.symm) w :=
    linearEquivRealFourSpace.contDiff.contDiffAt.comp w (hφ.comp w linearEquivRealFourSpace.symm.contDiff.contDiffAt)
  exact hd.congr_of_eventuallyEq hev'

lemma isManifold_chartedSpace (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) :
    letI := chartedSpace hE hP; IsManifold (𝓡 4) ∞ Y := by
  letI := chartedSpace hE hP
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨y1, rfl⟩ ⟨y2, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  intro w hw
  exact (contDiffAt_quotientChart_symm_trans hE hP y1 y2 hw).contDiffWithinAt

lemma contMDiffAt_quotientMap (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) {x : ComplexTwoSpace} (hx : x ∈ U i) :
    letI := chartedSpace hE hP; ContMDiffAt modelComplexTwoSpace (𝓡 4) ∞ (e i) x := by
  obtain ⟨φ, hφ, hev⟩ :=
    exists_contDiffAt_eventuallyEq_chart_symm_comp hE hP (chartDataAt hE hP (e i x)) hx (mem_chartDataAt_target hE hP _)
  apply contMDiffAt_of_contDiffAt_chart_symm_comp hE hP ((hP.continuousOn i).continuousAt ((hE.isOpen i).mem_nhds hx))
  exact (linearEquivRealFourSpace.contDiff.contDiffAt.comp x hφ).congr_of_eventuallyEq (hev.fun_comp linearEquivRealFourSpace)

lemma contMDiffAt_toOpenPartialHomeomorph_symm (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) {y : Y}
    (hy : y ∈ (d.toOpenPartialHomeomorph hP).target) :
    letI := chartedSpace hE hP; ContMDiffAt (𝓡 4) modelComplexTwoSpace ∞ (d.toOpenPartialHomeomorph hP).symm y := by
  have hx0 : ((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y ∈ (chartDataAt hE hP y).source :=
    ((chartDataAt hE hP y).toOpenPartialHomeomorph hP).map_target (mem_chartDataAt_target hE hP y)
  have hy0 : e (chartDataAt hE hP y).index (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y) = y :=
    ((chartDataAt hE hP y).toOpenPartialHomeomorph hP).right_inv (mem_chartDataAt_target hE hP y)
  obtain ⟨φ, hφ, hev⟩ :=
    exists_contDiffAt_eventuallyEq_chart_symm_comp hE hP d ((chartDataAt hE hP y).source_subset hx0) (by rw [hy0]; exact hy)
  apply contMDiffAt_of_contDiffAt_comp_chart hE hP
  have ht : Tendsto linearEquivRealFourSpace.symm (𝓝 (linearEquivRealFourSpace (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y)))
      (𝓝 (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y)) := by
    simpa using linearEquivRealFourSpace.symm.continuous.tendsto (linearEquivRealFourSpace (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y))
  have hφ' : ContDiffAt ℝ ∞ φ (linearEquivRealFourSpace.symm (linearEquivRealFourSpace (((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm y))) := by
    simpa using hφ
  exact (hφ'.comp _ linearEquivRealFourSpace.symm.contDiff.contDiffAt).congr_of_eventuallyEq (hev.comp_tendsto ht)

noncomputable def partialDiffeomorphOfMem (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) (u : ComplexTwoSpace) (hu : u ∈ U i) :
    letI := chartedSpace hE hP; PartialDiffeomorph modelComplexTwoSpace (𝓡 4) ComplexTwoSpace Y ∞ :=
  letI := chartedSpace hE hP
  { toPartialEquiv := ((chartDataOfMem hE hP i u hu).toOpenPartialHomeomorph hP).toPartialEquiv
    open_source := ((chartDataOfMem hE hP i u hu).toOpenPartialHomeomorph hP).open_source
    open_target := ((chartDataOfMem hE hP i u hu).toOpenPartialHomeomorph hP).open_target
    contMDiffOn_toFun := fun x hx =>
      (contMDiffAt_quotientMap hE hP i ((chartDataOfMem hE hP i u hu).source_subset hx)).contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => (contMDiffAt_toOpenPartialHomeomorph_symm hE hP _ hy).contMDiffWithinAt }

lemma isLocalDiffeomorphAt_quotientMap (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) (u : ComplexTwoSpace) (hu : u ∈ U i) :
    letI := chartedSpace hE hP; IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ (e i) u :=
  ⟨partialDiffeomorphOfMem hE hP i u hu, mem_chartDataOfMem_source hE hP i u hu, fun _ _ => rfl⟩

lemma t2Space (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) : T2Space Y := by
  refine ⟨fun y1 y2 hne => ?_⟩
  obtain ⟨i, u, hu, rfl⟩ := hP.exists_mem_eq y1
  obtain ⟨j, v, hv, rfl⟩ := hP.exists_mem_eq y2
  have hR : ¬ R (i, u) (j, v) := fun h => hne ((hP.eq_iff_rel _ _ _ hu _ hv).mpr h)
  obtain ⟨W, hW, W', hW', hno⟩ := hE.eventually_not_rel_of_not_rel i j u hu v hv hR
  refine ⟨e i '' (interior W ∩ U i), e j '' (interior W' ∩ U j),
    hP.isOpen_image i _ (isOpen_interior.inter (hE.isOpen i)) inter_subset_right,
    hP.isOpen_image j _ (isOpen_interior.inter (hE.isOpen j)) inter_subset_right,
    ⟨u, ⟨mem_interior_iff_mem_nhds.mpr hW, hu⟩, rfl⟩,
    ⟨v, ⟨mem_interior_iff_mem_nhds.mpr hW', hv⟩, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hno a (interior_subset ha.1) b (interior_subset hb.1)
    ((hP.eq_iff_rel _ _ _ ha.2 _ hb.2).mp hab.symm)

lemma compactSpace_of_isCompact_cover [Finite ι] (hP : IsEtaleGluing U R e) (C : ι → Set ComplexTwoSpace)
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ U i)
    (hsat : ∀ i, ∀ u ∈ U i, ∃ j, ∃ v ∈ C j, R (i, u) (j, v)) : CompactSpace Y := by
  refine ⟨?_⟩
  have h : (univ : Set Y) = ⋃ i, e i '' C i := by
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨i, u, hu, rfl⟩ := hP.exists_mem_eq y
    obtain ⟨j, v, hv, hR⟩ := hsat i u hu
    exact mem_iUnion.mpr ⟨j, v, hv, ((hP.eq_iff_rel _ _ _ hu _ ((hC j).2 hv)).mpr hR).symm⟩
  rw [h]
  exact isCompact_iUnion fun i => (hC i).1.image_of_continuousOn ((hP.continuousOn i).mono (hC i).2)

theorem exists_chartedSpace_isQuotientPresentation [Finite ι] (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (C : ι → Set ComplexTwoSpace)
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ U i)
    (hsat : ∀ i, ∀ u ∈ U i, ∃ j, ∃ v ∈ C j, R (i, u) (j, v)) :
    ∃ (_ : ChartedSpace RealFourSpace Y) (_ : ClosedFourManifold Y) (_ : SecondCountableTopology Y), IsQuotientPresentation U R e := by
  letI := chartedSpace hE hP
  haveI := isManifold_chartedSpace hE hP
  haveI := t2Space hE hP
  haveI := compactSpace_of_isCompact_cover hP C hC hsat
  haveI : ClosedFourManifold Y := {}
  exact ⟨chartedSpace hE hP, inferInstance, ChartedSpace.secondCountable_of_sigmaCompact RealFourSpace Y,
    ⟨isLocalDiffeomorphAt_quotientMap hE hP, hP.eq_iff_rel, hP.exists_mem_eq⟩⟩

end EtaleQuotient
end FourManifoldQuotient
