import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient

open scoped Manifold ContDiff Topology
open Set Filter

namespace FourManifoldQuotient
namespace EtaleQuotient

variable {ι : Type} {U : ι → Set ComplexTwoSpace} {R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop} {Y : Type} [TopologicalSpace Y]

structure IsEtaleGluing (U : ι → Set ComplexTwoSpace) (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) (e : ι → ComplexTwoSpace → Y) : Prop where
  eq_iff_rel : ∀ i j, ∀ u ∈ U i, ∀ v ∈ U j, e i u = e j v ↔ R (i, u) (j, v)
  exists_mem_eq : ∀ y, ∃ i, ∃ u ∈ U i, e i u = y
  continuousOn : ∀ i, ContinuousOn (e i) (U i)
  isOpen_image : ∀ i S, IsOpen S → S ⊆ U i → IsOpen (e i '' S)

lemma contDiffAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContDiffAt ℝ ∞ φ u :=
  contMDiffAt_iff_contDiffAt.mp h.contMDiffAt

lemma exists_contDiffAt_eventually_rel (hE : IsEtaleEquivalence U R) {i j : ι} {u v : ComplexTwoSpace} (h : R (i, u) (j, v)) {S : Set ComplexTwoSpace} (hS : IsOpen S)
    (hvS : v ∈ S) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, ContDiffAt ℝ ∞ φ u ∧ φ u = v ∧ ∀ᶠ x in 𝓝 u, φ x ∈ S ∧ R (i, x) (j, φ x) := by
  obtain ⟨φ, hφ, hφu, hev⟩ := hE.isLocallyDiffeomorphGraph _ _ h
  have hc := contDiffAt_of_isSmoothLocalDiffeomorphAt hφ
  refine ⟨φ, hc, hφu, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 u, φ x ∈ S :=
    hc.continuousAt.preimage_mem_nhds (by rw [hφu]; exact hS.mem_nhds hvS)
  exact h1.and hev

structure InjectiveChart (U : ι → Set ComplexTwoSpace) (e : ι → ComplexTwoSpace → Y) where
  index : ι
  source : Set ComplexTwoSpace
  isOpen_source : IsOpen source
  source_subset : source ⊆ U index
  injOn_source : InjOn (e index) source

variable {e : ι → ComplexTwoSpace → Y}

noncomputable def InjectiveChart.toOpenPartialHomeomorph (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) : OpenPartialHomeomorph ComplexTwoSpace Y :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (d.injOn_source.toPartialEquiv (e d.index) d.source)
    ((hP.continuousOn d.index).mono d.source_subset) (by
      intro O hO
      have h1 : IsOpen (Subtype.val '' O) := d.isOpen_source.isOpenMap_subtype_val O hO
      have h2 : Subtype.val '' O ⊆ U d.index := by rintro _ ⟨x, -, rfl⟩; exact d.source_subset x.2
      have h3 := hP.isOpen_image d.index _ h1 h2
      rw [Set.domRestrict_eq, Set.image_comp]
      exact h3) d.isOpen_source

lemma InjectiveChart.coe_toOpenPartialHomeomorph (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) : ⇑(d.toOpenPartialHomeomorph hP) = e d.index := rfl
lemma InjectiveChart.toOpenPartialHomeomorph_source (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) : (d.toOpenPartialHomeomorph hP).source = d.source := rfl
lemma InjectiveChart.toOpenPartialHomeomorph_target (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) : (d.toOpenPartialHomeomorph hP).target = e d.index '' d.source := rfl

lemma InjectiveChart.toOpenPartialHomeomorph_symm_apply (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) {x : ComplexTwoSpace} (hx : x ∈ d.source) :
    (d.toOpenPartialHomeomorph hP).symm (e d.index x) = x :=
  (d.toOpenPartialHomeomorph hP).left_inv hx

lemma exists_contDiffAt_eventuallyEq_chart_symm_comp (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (d : InjectiveChart U e) {i : ι} {u : ComplexTwoSpace}
    (hu : u ∈ U i) (hy : e i u ∈ (d.toOpenPartialHomeomorph hP).target) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, ContDiffAt ℝ ∞ φ u ∧ (d.toOpenPartialHomeomorph hP).symm ∘ e i =ᶠ[𝓝 u] φ := by
  obtain ⟨v, hvS, hv⟩ := hy
  have hR : R (i, u) (d.index, v) := (hP.eq_iff_rel _ _ _ hu _ (d.source_subset hvS)).mp hv.symm
  obtain ⟨φ, hφ, -, hev⟩ := exists_contDiffAt_eventually_rel hE hR d.isOpen_source hvS
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hev, (hE.isOpen i).mem_nhds hu] with x hx hxU
  have : e i x = e d.index (φ x) := (hP.eq_iff_rel _ _ _ hxU _ (d.source_subset hx.1)).mpr hx.2
  simp only [Function.comp_apply, this]
  exact d.toOpenPartialHomeomorph_symm_apply hP hx.1

lemma exists_isOpen_subset_injOn_mem (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) (u : ComplexTwoSpace) (hu : u ∈ U i) :
    ∃ S : Set ComplexTwoSpace, IsOpen S ∧ S ⊆ U i ∧ InjOn (e i) S ∧ u ∈ S := by
  obtain ⟨W, hW, hinj⟩ := hE.locally_free i u hu
  refine ⟨interior W ∩ U i, isOpen_interior.inter (hE.isOpen i), inter_subset_right, ?_,
    ⟨mem_interior_iff_mem_nhds.mpr hW, hu⟩⟩
  intro x hx x' hx' hxx
  exact hinj x (interior_subset hx.1) x' (interior_subset hx'.1)
    ((hP.eq_iff_rel _ _ _ hx.2 _ hx'.2).mp hxx)

noncomputable def chartDataOfMem (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) (u : ComplexTwoSpace) (hu : u ∈ U i) :
    InjectiveChart U e where
  index := i
  source := (exists_isOpen_subset_injOn_mem hE hP i u hu).choose
  isOpen_source := (exists_isOpen_subset_injOn_mem hE hP i u hu).choose_spec.1
  source_subset := (exists_isOpen_subset_injOn_mem hE hP i u hu).choose_spec.2.1
  injOn_source := (exists_isOpen_subset_injOn_mem hE hP i u hu).choose_spec.2.2.1

lemma mem_chartDataOfMem_source (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (i : ι) (u : ComplexTwoSpace) (hu : u ∈ U i) :
    u ∈ (chartDataOfMem hE hP i u hu).source := (exists_isOpen_subset_injOn_mem hE hP i u hu).choose_spec.2.2.2

noncomputable def chartDataAt (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (y : Y) : InjectiveChart U e :=
  chartDataOfMem hE hP (hP.exists_mem_eq y).choose (hP.exists_mem_eq y).choose_spec.choose
    (hP.exists_mem_eq y).choose_spec.choose_spec.1

lemma mem_chartDataAt_target (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (y : Y) :
    y ∈ ((chartDataAt hE hP y).toOpenPartialHomeomorph hP).target :=
  ⟨_, mem_chartDataOfMem_source hE hP _ _ _, (hP.exists_mem_eq y).choose_spec.choose_spec.2⟩

lemma finrank_complexTwoSpace_eq_finrank_realFourSpace : Module.finrank ℝ ComplexTwoSpace = Module.finrank ℝ RealFourSpace := by
  simp [Module.finrank_prod, Complex.finrank_real_complex]

noncomputable def linearEquivRealFourSpace : ComplexTwoSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.ofFinrankEq finrank_complexTwoSpace_eq_finrank_realFourSpace

noncomputable def openPartialHomeomorphRealFourSpace : OpenPartialHomeomorph ComplexTwoSpace RealFourSpace := linearEquivRealFourSpace.toHomeomorph.toOpenPartialHomeomorph

noncomputable def quotientChart (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) (y : Y) : OpenPartialHomeomorph Y RealFourSpace :=
  ((chartDataAt hE hP y).toOpenPartialHomeomorph hP).symm ≫ₕ openPartialHomeomorphRealFourSpace

noncomputable def chartedSpace (hE : IsEtaleEquivalence U R) (hP : IsEtaleGluing U R e) : ChartedSpace RealFourSpace Y where
  atlas := range (quotientChart hE hP)
  chartAt := quotientChart hE hP
  mem_chart_source y := by
    simp only [quotientChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨mem_chartDataAt_target hE hP y, by simp [openPartialHomeomorphRealFourSpace]⟩
  chart_mem_atlas y := mem_range_self y

end EtaleQuotient
end FourManifoldQuotient
