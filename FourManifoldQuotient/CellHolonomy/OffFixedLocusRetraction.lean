import FourManifoldQuotient.CellHolonomy.QuotientMapLocalHomeomorph

open Set Topology Metric unitInterval Set.Notation
open scoped Manifold ContDiff

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c)

def retractionAtOne : C(↥genericLocus, ↥(offFixedLocus c S.piece S.map)) :=
  ⟨fun x => ⟨S.retraction (x, 1), S.retraction_mem_offFixed_of_ne_zero x 1 one_ne_zero⟩,
    (S.retraction.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem retraction_mem_offFixedLocus (x : ↥genericLocus) (hx : x.1 ∈ offFixedLocus c S.piece S.map) (t : I) :
    S.retraction (x, t) ∈ offFixedLocus c S.piece S.map := by
  by_cases ht : t = 0
  · subst ht; rw [S.retraction_zero x hx.1]; exact hx
  · exact S.retraction_mem_offFixed_of_ne_zero x t ht

def retractionPath (x : ↥genericLocus) (hx : x.1 ∈ offFixedLocus c S.piece S.map) :
    Path (⟨x.1, hx⟩ : ↥(offFixedLocus c S.piece S.map)) (retractionAtOne S x) where
  toFun t := ⟨S.retraction (x, t), retraction_mem_offFixedLocus S x hx t⟩
  continuous_toFun := (S.retraction.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  source' := Subtype.ext (S.retraction_zero x hx.1)
  target' := rfl

theorem locallyPathConnectedSpace_piece : LocallyPathConnectedSpace ↥S.piece := by
  have : LocallyPathConnectedSpace ↥genericLocus := isOpen_genericLocus.locallyPathConnectedSpace
  let r0 : ↥genericLocus → ↥S.piece := fun x => ⟨S.retraction (x, 0), S.retraction_mem _⟩
  have hr0 : Continuous r0 :=
    (S.retraction.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have : Topology.IsQuotientMap r0 :=
    Topology.IsQuotientMap.of_inverse (f := Set.inclusion S.subset_genericLocus) (continuous_inclusion _) hr0
      (fun p => Subtype.ext (S.retraction_zero _ p.2))
  exact this.locallyPathConnectedSpace

theorem locallyPathConnectedSpace_offFixedLocus : LocallyPathConnectedSpace ↥(offFixedLocus c S.piece S.map) := by
  have := locallyPathConnectedSpace_piece S
  have hsub : offFixedLocus c S.piece S.map ⊆ S.piece := fun p hp => hp.1
  have hopen : IsOpen (S.piece ↓∩ offFixedLocus c S.piece S.map) := by
    have : S.piece ↓∩ offFixedLocus c S.piece S.map = (S.piece.domRestrict S.map) ⁻¹' (nonFixedPoints c) := by
      ext p; simp [offFixedLocus, nonFixedPoints, Set.domRestrict]
    rw [this]; exact (isOpen_nonFixedPoints c).preimage S.continuousOn_map.domRestrict
  exact (Topology.IsOpenEmbedding.inclusion hsub hopen).locallyPathConnectedSpace

theorem pathConnectedSpace_offFixedLocus [PathConnectedSpace ↥genericLocus] : PathConnectedSpace ↥(offFixedLocus c S.piece S.map) := by
  have h1 : ∀ y : ↥(offFixedLocus c S.piece S.map), Joined y (retractionAtOne S ⟨y.1, S.subset_genericLocus y.2.1⟩) :=
    fun y => ⟨retractionPath S ⟨y.1, S.subset_genericLocus y.2.1⟩ y.2⟩
  obtain ⟨x0⟩ := (inferInstance : Nonempty ↥genericLocus)
  have : Nonempty ↥(offFixedLocus c S.piece S.map) := ⟨retractionAtOne S x0⟩
  refine ⟨inferInstance, fun y z => (h1 y).trans (Joined.trans ?_ (h1 z).symm)⟩
  exact ⟨(PathConnectedSpace.somePath _ _).map (retractionAtOne S).continuous⟩

variable {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg)

def mapToZeroSectionTorusCompl : C(↥(offFixedLocus c S.piece S.map), ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
  ⟨fun p => ⟨Fl.quotientMap (S.map p.1), by rintro ⟨t, ht⟩; exact Fl.quotientMap_ne_solidTorusMap_zero _ t p.2.2 ht.symm⟩, by
    apply Continuous.subtype_mk
    have : ContinuousOn (Fl.quotientMap ∘ S.map) (offFixedLocus c S.piece S.map) := fun p hp =>
      (continuousAt_quotientMap_of_involution_ne Fl hp.2).comp_continuousWithinAt ((S.continuousOn_map p hp.1).mono fun x hx => hx.1)
    exact continuousOn_iff_continuous_domRestrict.mp this⟩

theorem coe_mapToZeroSectionTorusCompl (p : ↥(offFixedLocus c S.piece S.map)) : (mapToZeroSectionTorusCompl S Fl p).1 = Fl.quotientMap (S.map p.1) := rfl

theorem exists_cornerFreePart_or_exists_cellChart (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :
    (∃ p : ↥(offFixedLocus c S.piece S.map), p.1 ∈ S.cornerFreePart ∧ mapToZeroSectionTorusCompl S Fl p = e) ∨
      ∃ i t r, ‖r‖ ≤ 36 ∧ Fl.quotientMap (S.cellChart i (t, r)) = e.1 := by
  rcases Fl.exists_eq_quotientMap_or_solidTorusMap_zero e.1 with ⟨x, hx, hxe⟩ | ⟨t, ht⟩
  · rcases S.exists_map_eq_or_mem_cell x with ⟨p, hp, hpx⟩ | ⟨i, t, r, hr, hx'⟩
    · have hpP := S.cornerFreePart_subset hp
      rcases hpx with h | h
      · refine Or.inl ⟨⟨p, hpP, by rw [h]; exact hx⟩, hp, Subtype.ext ?_⟩
        rw [coe_mapToZeroSectionTorusCompl, h, hxe]
      · have hx' : c.involution (S.map p) ≠ S.map p := by rw [h, c.involution_involution]; exact fun h' => hx h'.symm
        refine Or.inl ⟨⟨p, hpP, hx'⟩, hp, Subtype.ext ?_⟩
        rw [coe_mapToZeroSectionTorusCompl, h, quotientMap_involution Fl hx, hxe]
    · refine Or.inr ⟨i, t, r, hr, ?_⟩
      rcases hx' with h | h
      · rw [h, hxe]
      · rw [h, quotientMap_involution Fl hx, hxe]
  · exact absurd ⟨t, ht⟩ e.2

theorem isClosedMap_mapToZeroSectionTorusCompl : IsClosedMap (mapToZeroSectionTorusCompl S Fl) := by
  intro C hC
  obtain ⟨C', hC'c, hC'⟩ := isClosed_induced_iff.mp hC
  have hK : IsCompact (S.map '' (C' ∩ S.piece)) :=
    (S.isCompact_piece.inter_left hC'c).image_of_continuousOn (S.continuousOn_map.mono inter_subset_right)
  set K2 := S.map '' (C' ∩ S.piece) ∪ c.involution '' (S.map '' (C' ∩ S.piece)) with hK2def
  have hK2 : IsClosed K2 := hK.isClosed.union (hK.image (continuous_involution c)).isClosed
  have hopen : IsOpen (Fl.quotientMap '' (nonFixedPoints c \ K2)) :=
    isOpen_image_quotientMap Fl ((isOpen_nonFixedPoints c).sdiff hK2) sdiff_subset
  have heq : mapToZeroSectionTorusCompl S Fl '' C = (Subtype.val ⁻¹' (Fl.quotientMap '' (nonFixedPoints c \ K2)))ᶜ := by
    ext e
    constructor
    · rintro ⟨p, hp, rfl⟩ ⟨x, ⟨hxN, hxK⟩, hx⟩
      apply hxK
      have hp' : p.1 ∈ C' := by rw [← hC'] at hp; exact hp
      rw [coe_mapToZeroSectionTorusCompl] at hx
      rcases eq_or_eq_involution_of_quotientMap_eq Fl p.2.2 hxN hx.symm with h | h
      · left; exact ⟨p.1, ⟨hp', p.2.1⟩, h.symm⟩
      · right; exact ⟨S.map p.1, ⟨p.1, ⟨hp', p.2.1⟩, rfl⟩, h.symm⟩
    · intro he
      rcases Fl.exists_eq_quotientMap_or_solidTorusMap_zero e.1 with ⟨x, hx, hxe⟩ | ⟨t, ht⟩
      · have hxK : x ∈ K2 := by
          by_contra h; exact he ⟨x, ⟨hx, h⟩, hxe⟩
        rcases hxK with ⟨p, ⟨hpC, hpP⟩, hpx⟩ | ⟨y, ⟨p, ⟨hpC, hpP⟩, hpy⟩, hyx⟩
        · refine ⟨⟨p, hpP, by rw [hpx]; exact hx⟩, by rw [← hC']; exact hpC, Subtype.ext ?_⟩
          rw [coe_mapToZeroSectionTorusCompl, hpx, hxe]
        · subst hpy hyx
          have hp' : c.involution (S.map p) ≠ S.map p := by
            rw [c.involution_involution] at hx; exact fun h => hx h.symm
          refine ⟨⟨p, hpP, hp'⟩, by rw [← hC']; exact hpC, Subtype.ext ?_⟩
          rw [coe_mapToZeroSectionTorusCompl, ← hxe, quotientMap_involution Fl hp']
      · exact absurd ⟨t, ht⟩ e.2
  rw [heq]
  exact isClosed_compl_iff.mpr (hopen.preimage continuous_subtype_val)

end CellGaugeExtension

end

end FourManifoldQuotient
