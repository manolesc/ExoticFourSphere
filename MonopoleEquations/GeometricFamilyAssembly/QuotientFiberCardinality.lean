import MonopoleEquations.GeometricFamilyAssembly.ExtendedCoverDeckRelation
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BranchedCoverQuotientCharts
open BubbleGluing

lemma pieceDomain_swapLabel (g : GluingData) (i : LabeledPiece) : g.pieceDomain (swapLabel i) = g.pieceDomain i := by
  rcases i with ⟨p, b⟩; cases p <;> rfl

lemma eq_middle_of_pairGluingSymm_or_foldGluing {g : GluingData} {b c : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm b c ∨ g.FoldGluing b c) : b.1.1 = .middle := by
  rcases h with (((h | h) | (h | h)) | (h | h | h | h))
  · exact h.1
  · exact h.1
  · exact h.2.1
  · exact h.2.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

lemma sectors_endPiece_ne_middle (g : GluingData) (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

lemma mem_modelFrameRegion_of_relAfterSectors {c : ConstantChoice} {g : GluingData} (hMult : GluingClassesFiniteAndGenerated) (hg : g.IsAdmissible) (hum : ModelFrameRegionProperties c g) (a : LabeledPiece × ComplexTwoSpace)
    (ha : a.1.1 = .middle → a.2 ∈ modelFrameRegion c g 2 (2 / 5)) (b : LabeledPiece × ComplexTwoSpace) (hab : g.RelAfterSectors a b) :
    b.1.1 = .middle → b.2 ∈ modelFrameRegion c g 2 (2 / 5) := by
  have hch := (hMult g hg a).2.2 b hab
  clear hab
  induction hch with
  | refl => exact ha
  | tail _ hst ih =>
    rename_i b' c'
    rcases hst with h | h | h
    · intro _; exact hum.mem_of_pairGluing_or_foldGluing _ _ (Or.inl h) (ih (eq_middle_of_pairGluingSymm_or_foldGluing (Or.inl h)))
    · intro _; exact hum.mem_of_pairGluing_or_foldGluing _ _ (Or.inr h) (ih (eq_middle_of_pairGluingSymm_or_foldGluing (Or.inr h)))
    · rcases h with h | h
      · intro hc
        obtain ⟨i, -, hK, -⟩ := h
        exact absurd (hK.symm.trans hc) (sectors_endPiece_ne_middle g i)
      · intro _; exact hum.mem_of_cellGluing _ _ h

lemma eq_middle_and_mem_pieceDomain_of_hasExtendedCoverCoords {g : GluingData} {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) : a.1.1 = .middle ∧ a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨hm, (⟨h1, -⟩ | ⟨h1, -⟩)⟩ := h <;> rw [h1] <;> exact ⟨rfl, hm⟩

section
variable {c : ConstantChoice} {g : GluingData} {X' : ExtendedCollar g} {C₀ C R η : ℝ} (G : CollarGeometry c g X' C₀ C R η)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] [ClosedFourManifold Y] (M : QuotientModel g X'.collar Y)

include G in
lemma involution_pieceMap_ne_self (hPi : ExtendedCoverMapProperties) (hMult : GluingClassesFiniteAndGenerated) (hg : g.IsAdmissible) (hum : ModelFrameRegionProperties c g) (a : LabeledPiece × ComplexTwoSpace) (ha : a.2 ∈ g.pieceDomain a.1)
    (haM : a.1.1 = .middle → a.2 ∈ modelFrameRegion c g 2 (2 / 5)) : M.tubularInvolution.involution (M.pieceMap a.1 a.2) ≠ M.pieceMap a.1 a.2 := by
  intro h
  obtain ⟨y₀, hy₀, -, hp⟩ := exists_eq_extendedCoverMap_of_involution_eq_self X' M hPi hg _ h
  obtain ⟨a', ha', hnot⟩ := G.exists_hasExtendedCoverCoords_not_mem_modelFrameRegion y₀ hy₀
  have e1 := (hPi g hg X'.collar Y M).2.1 _ _ ha'
  obtain ⟨hM', hU'⟩ := eq_middle_and_mem_pieceDomain_of_hasExtendedCoverCoords ha'
  have hR : g.RelAfterSectors a a' := (M.isQuotientPresentation.eq_iff_rel _ _ _ ha _ hU').1 (hp.trans e1)
  exact hnot (mem_modelFrameRegion_of_relAfterSectors hMult hg hum a haM a' hR hM')
end

section
variable {g : GluingData} {C : FixedCurveCollar g} {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y]
  (M : QuotientModel g C Y) {A : Matrix (Fin 2) (Fin 2) ℤ} {S : Type} [TopologicalSpace S] [ChartedSpace RealFourSpace S]
  (Fl : QuotientFilling M.tubularInvolution A S)

lemma involution_pieceMap_true (i : GluingPiece) (u : ComplexTwoSpace) (hu : u ∈ g.pieceDomain (i, true)) : M.tubularInvolution.involution (M.pieceMap (i, true) u) = M.pieceMap (i, false) u :=
  M.involution_pieceMap _ u hu

lemma quotientMap_involution_of_ne (x : Y) (hx : M.tubularInvolution.involution x ≠ x) : Fl.quotientMap (M.tubularInvolution.involution x) = Fl.quotientMap x := by
  have h2 : M.tubularInvolution.involution (M.tubularInvolution.involution x) ≠ M.tubularInvolution.involution x := by rw [M.tubularInvolution.involution_involution]; exact fun h => hx h.symm
  exact ((Fl.quotientMap_eq_iff x (M.tubularInvolution.involution x) hx h2).2 (Or.inr rfl)).symm

lemma eq_or_eq_involution_of_quotientMap_eq (x y : Y) (hx : M.tubularInvolution.involution x ≠ x) (hy : M.tubularInvolution.involution y ≠ y) (h : Fl.quotientMap y = Fl.quotientMap x) :
    y = x ∨ y = M.tubularInvolution.involution x := (Fl.quotientMap_eq_iff x y hx hy).1 h.symm

lemma quotientMap_pieceMap_eq_quotientMap_pieceMap_true (a : LabeledPiece × ComplexTwoSpace) (ha : a.2 ∈ g.pieceDomain a.1) (hnf : M.tubularInvolution.involution (M.pieceMap (a.1.1, true) a.2) ≠ M.pieceMap (a.1.1, true) a.2) :
    Fl.quotientMap (M.pieceMap a.1 a.2) = Fl.quotientMap (M.pieceMap (a.1.1, true) a.2) := by
  rcases a with ⟨⟨i, b⟩, u⟩
  cases b
  · have hu : u ∈ g.pieceDomain (i, true) := by cases i <;> exact ha
    simp only
    rw [← involution_pieceMap_true M i u hu, quotientMap_involution_of_ne M Fl _ hnf]
  · rfl

lemma encard_quotientMap_fiber_pieceMap_le_sixteen (hMult : GluingClassesFiniteAndGenerated) (hg : g.IsAdmissible) (i : GluingPiece) (u : ComplexTwoSpace) (hu : u ∈ g.pieceDomain (i, true))
    (hnf : M.tubularInvolution.involution (M.pieceMap (i, true) u) ≠ M.pieceMap (i, true) u) :
    {b : GluingPiece × ComplexTwoSpace | b.2 ∈ g.pieceDomain (b.1, true) ∧ Fl.quotientMap (M.pieceMap (b.1, true) b.2) = Fl.quotientMap (M.pieceMap (i, true) u) ∧
      M.tubularInvolution.involution (M.pieceMap (b.1, true) b.2) ≠ M.pieceMap (b.1, true) b.2}.encard ≤ 16 := by
  set f : GluingPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace := fun b => ((b.1, true), b.2)
  have finj : Function.Injective f := by
    rintro ⟨p, v⟩ ⟨p', v'⟩ h
    simp only [f, Prod.mk.injEq] at h
    rw [h.1.1, h.2]
  have hu' : u ∈ g.pieceDomain (i, false) := by cases i <;> exact hu
  have hsub : f '' {b : GluingPiece × ComplexTwoSpace | b.2 ∈ g.pieceDomain (b.1, true) ∧ Fl.quotientMap (M.pieceMap (b.1, true) b.2) = Fl.quotientMap (M.pieceMap (i, true) u) ∧
      M.tubularInvolution.involution (M.pieceMap (b.1, true) b.2) ≠ M.pieceMap (b.1, true) b.2} ⊆
      {b' | g.RelAfterSectors ((i, true), u) b'} ∪ {b' | g.RelAfterSectors ((i, false), u) b'} := by
    rintro _ ⟨⟨p, v⟩, ⟨hv, hq, hn⟩, rfl⟩
    rcases eq_or_eq_involution_of_quotientMap_eq M Fl _ _ hnf hn hq with h | h
    · left
      exact M.isEtaleEquivalence.symm _ _ ((M.isQuotientPresentation.eq_iff_rel (p, true) (i, true) v hv u hu).1 h)
    · right
      rw [involution_pieceMap_true M i u hu] at h
      exact M.isEtaleEquivalence.symm _ _ ((M.isQuotientPresentation.eq_iff_rel (p, true) (i, false) v hv u hu').1 h)
  have h8 : ∀ a : LabeledPiece × ComplexTwoSpace, {b' | g.RelAfterSectors a b'}.encard ≤ 8 := by
    intro a
    obtain ⟨hfin, hn, -⟩ := hMult g hg a
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast hn
  calc _ = (f '' _).encard := (finj.injOn.encard_image).symm
    _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ 8 + 8 := add_le_add (h8 _) (h8 _)
    _ = 16 := by norm_num
end

end BranchedCoverQuotientCharts
end MonopoleEquations
