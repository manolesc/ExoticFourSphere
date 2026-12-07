import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology ContDiff Manifold
open Set Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.TubeAtlasSymmetry
open MonopoleEquations.BubbleGluing

def symmetryImage : TubeFace → TubeFace
  | .vertical => .verticalInvDeck | .verticalInvDeck => .verticalDeck | .verticalDeck => .verticalInv | .verticalInv => .vertical
  | .horizontal => .horizontalNegDeck | .horizontalNegDeck => .horizontalDeck | .horizontalDeck => .horizontalNeg | .horizontalNeg => .horizontal

noncomputable def iterateSymmetryImage : ℕ → TubeFace → TubeFace
  | 0, D => D
  | n + 1, D => symmetryImage (iterateSymmetryImage n D)

lemma tubeDomain_symmetryImage (k : Parameters) (D : TubeFace) : tubeDomain k (symmetryImage D) = tubeDomain k D := by cases D <;> rfl

lemma relativeNormalSize_symmetryImage (k : Parameters) (D : TubeFace) : relativeNormalSize k (symmetryImage D) = relativeNormalSize k D := by
  funext p; cases D <;> rfl

lemma isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f u) (hg : IsSmoothLocalDiffeomorphAt g (f u)) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) u :=
  (hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).comp (hg := hg)

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f u) : ContinuousAt f u := by
  obtain ⟨Φ, hx, heq⟩ := h
  have h1 : ContinuousOn Φ Φ.source := Φ.contMDiffOn_toFun.continuousOn
  exact (h1.congr heq).continuousAt (Φ.open_source.mem_nhds hx)

lemma negInversionSymmetry_iterate_four (S : IsOrderFourSymmetry) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry (negInversionSymmetry (negInversionSymmetry (negInversionSymmetry u))) = u := by
  rw [(S.sq_eq_deckInvolution _ (S.mapsTo (S.mapsTo hu))).1, (S.sq_eq_deckInvolution u hu).1, (S.sq_eq_deckInvolution u hu).2.2]

lemma negInversionSymmetry_eq_iff (S : IsOrderFourSymmetry) {a b : ComplexTwoSpace} (ha : a ∈ genericLocus) (hb : b ∈ genericLocus) : negInversionSymmetry a = negInversionSymmetry b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← negInversionSymmetry_iterate_four S ha, ← negInversionSymmetry_iterate_four S hb, h]

lemma injOn_deckInvolution_genericLocus (A : GenericLocusSymmetries) : InjOn deckInvolution genericLocus := by
  intro a ha b hb h
  rw [← (A.involutive a ha).1, ← (A.involutive b hb).1, h]

section
variable {k : Parameters} (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries)
  (hV : MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus) (hH : MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus)
include S A hV hH

lemma mapsTo_tubeChart_genericLocus : ∀ D : TubeFace, MapsTo (tubeChart k D) (tubeDomain k D) genericLocus := by
  intro D p hp
  cases D
  · exact hV hp
  · exact A.mapsTo_genericLocus.1 (hV hp)
  · exact S.mapsTo (A.mapsTo_genericLocus.1 (hV hp))
  · exact S.mapsTo (hV hp)
  · exact hH hp
  · exact A.mapsTo_genericLocus.1 (hH hp)
  · exact S.mapsTo (A.mapsTo_genericLocus.1 (hH hp))
  · exact S.mapsTo (hH hp)

lemma tubeChart_symmetryImage : ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k (symmetryImage D) p = negInversionSymmetry (tubeChart k D p) := by
  intro D p hp
  cases D
  · rfl
  · rfl
  · show verticalTubeChart k p = negInversionSymmetry (negInversionSymmetry (deckInvolution (verticalTubeChart k p)))
    rw [(S.sq_eq_deckInvolution _ (A.mapsTo_genericLocus.1 (hV hp))).1, (S.sq_eq_deckInvolution _ (hV hp)).2.2]
  · show deckInvolution (verticalTubeChart k p) = negInversionSymmetry (negInversionSymmetry (verticalTubeChart k p))
    rw [(S.sq_eq_deckInvolution _ (hV hp)).1]
  · rfl
  · rfl
  · show horizontalTubeChart k p = negInversionSymmetry (negInversionSymmetry (deckInvolution (horizontalTubeChart k p)))
    rw [(S.sq_eq_deckInvolution _ (A.mapsTo_genericLocus.1 (hH hp))).1, (S.sq_eq_deckInvolution _ (hH hp)).2.2]
  · show deckInvolution (horizontalTubeChart k p) = negInversionSymmetry (negInversionSymmetry (horizontalTubeChart k p))
    rw [(S.sq_eq_deckInvolution _ (hH hp)).1]

end

lemma isCornerIndexTwo_comm (k : Parameters) (p p' : ComplexTwoSpace) : IsCornerIndexTwo k p p' ↔ IsCornerIndexTwo k p' p := by
  unfold IsCornerIndexTwo
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, by rw [mul_comm, h4, h3]⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, by rw [mul_comm, h4, h3]⟩

lemma isNodeCorner_comm (k : Parameters) (p p' : ComplexTwoSpace) : IsNodeCorner k p p' ↔ IsNodeCorner k p' p := by
  unfold IsNodeCorner
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩

lemma isCornerGluing_symmetryImage_iff (k : Parameters) (D D' : TubeFace) (p p' : ComplexTwoSpace) :
    (IsCornerGluing k (symmetryImage D) (symmetryImage D') p p' ∨ IsCornerGluing k (symmetryImage D') (symmetryImage D) p' p) ↔
      (IsCornerGluing k D D' p p' ∨ IsCornerGluing k D' D p' p) := by
  cases D <;> cases D' <;> simp only [symmetryImage, IsCornerGluing, or_false, false_or] <;>
    first | exact Iff.rfl | exact isCornerIndexTwo_comm k _ _ | exact isNodeCorner_comm k _ _

lemma tubePairOverlapsAtCorners_symm {k : Parameters} {D D' : TubeFace} (h : TubePairOverlapsAtCorners k D D') : TubePairOverlapsAtCorners k D' D := by
  intro p hp p' hp'
  rw [eq_comm, h p' hp' p hp, or_comm]

section
variable {k : Parameters} (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries)
  (hV : MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus) (hH : MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus)
include S A hV hH

lemma tubePairOverlapsAtCorners_symmetryImage {D D' : TubeFace} (h : TubePairOverlapsAtCorners k D D') : TubePairOverlapsAtCorners k (symmetryImage D) (symmetryImage D') := by
  intro p hp p' hp'
  rw [tubeDomain_symmetryImage] at hp hp'
  rw [tubeChart_symmetryImage S A hV hH D p hp, tubeChart_symmetryImage S A hV hH D' p' hp',
    negInversionSymmetry_eq_iff S (mapsTo_tubeChart_genericLocus S A hV hH D hp) (mapsTo_tubeChart_genericLocus S A hV hH D' hp'), h p hp p' hp', isCornerGluing_symmetryImage_iff]

lemma isClosedInGenericLocus_image_symmetryImage {D : TubeFace}
    (h : ∀ m : ℝ, m < tubeRadius k → IsClosedInGenericLocus (tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m})) :
    ∀ m : ℝ, m < tubeRadius k → IsClosedInGenericLocus (tubeChart k (symmetryImage D) '' {p | p ∈ tubeDomain k (symmetryImage D) ∧ relativeNormalSize k (symmetryImage D) p ≤ m}) := by
  intro m hm
  have e : tubeChart k (symmetryImage D) '' {p | p ∈ tubeDomain k (symmetryImage D) ∧ relativeNormalSize k (symmetryImage D) p ≤ m} =
      negInversionSymmetry '' (tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m}) := by
    rw [tubeDomain_symmetryImage, relativeNormalSize_symmetryImage, Set.image_image]
    exact Set.image_congr (fun p hp => tubeChart_symmetryImage S A hV hH D p hp.1)
  rw [e]
  have hsub : tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m} ⊆ genericLocus := by
    rintro _ ⟨p, hp, rfl⟩; exact mapsTo_tubeChart_genericLocus S A hV hH D hp.1
  set T := tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m}
  have hT := h m hm
  intro u hu hnot
  have h1 := S.mapsTo hu
  have h2 := S.mapsTo h1
  have hn3 : negInversionSymmetry (negInversionSymmetry (negInversionSymmetry u)) ∉ T := fun hs => hnot ⟨_, hs, negInversionSymmetry_iterate_four S hu⟩
  have hc : ContinuousAt (negInversionSymmetry ∘ negInversionSymmetry ∘ negInversionSymmetry) u :=
    ContinuousAt.comp (f := negInversionSymmetry ∘ negInversionSymmetry) (continuousAt_of_isSmoothLocalDiffeomorphAt (S.isSmoothLocalDiffeomorphAt _ h2))
      (ContinuousAt.comp (f := negInversionSymmetry) (continuousAt_of_isSmoothLocalDiffeomorphAt (S.isSmoothLocalDiffeomorphAt _ h1)) (continuousAt_of_isSmoothLocalDiffeomorphAt (S.isSmoothLocalDiffeomorphAt u hu)))
  have hev : ∀ᶠ v in 𝓝 u, negInversionSymmetry (negInversionSymmetry (negInversionSymmetry v)) ∉ T := hc.eventually (hT _ (S.mapsTo h2) hn3)
  filter_upwards [hev] with v hv
  rintro ⟨s, hs, rfl⟩
  rw [negInversionSymmetry_iterate_four S (hsub hs)] at hv
  exact hv hs

end

def basicCornerPairs : List (TubeFace × TubeFace) :=
  [(.vertical, .verticalDeck), (.vertical, .verticalInvDeck), (.vertical, .verticalInv), (.horizontal, .horizontalDeck), (.horizontal, .horizontalNegDeck), (.horizontal, .horizontalNeg),
    (.horizontal, .verticalDeck), (.horizontal, .vertical), (.horizontal, .verticalInv), (.horizontal, .verticalInvDeck)]

lemma exists_iterateSymmetryImage_basicCornerPairs : ∀ D D' : TubeFace, D ≠ D' → ∃ n ∈ [0, 1, 2, 3], ∃ b ∈ basicCornerPairs,
    (iterateSymmetryImage n b.1 = D ∧ iterateSymmetryImage n b.2 = D') ∨ (iterateSymmetryImage n b.1 = D' ∧ iterateSymmetryImage n b.2 = D) := by
  intro D D' h
  cases D <;> cases D' <;> first | exact absurd rfl h | decide

lemma isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp {g f : ComplexTwoSpace → ComplexTwoSpace} {s : Set ComplexTwoSpace} (hgM : MapsTo g genericLocus genericLocus) (hgI : InjOn g genericLocus)
    (hgL : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt g u)
    (h : IsOpen s ∧ MapsTo f s genericLocus ∧ InjOn f s ∧ ∀ p ∈ s, IsSmoothLocalDiffeomorphAt f p) :
    IsOpen s ∧ MapsTo (g ∘ f) s genericLocus ∧ InjOn (g ∘ f) s ∧ ∀ p ∈ s, IsSmoothLocalDiffeomorphAt (g ∘ f) p :=
  ⟨h.1, hgM.comp h.2.1, hgI.comp h.2.2.1 h.2.1, fun p hp => isSmoothLocalDiffeomorphAt_comp (h.2.2.2 p hp) (hgL _ (h.2.1 hp))⟩

theorem tubeAtlas_of_overlaps_of_closed (k : Parameters) (hs : k.IsSmall (1 / 1000)) (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries)
    (hTV : IsOpen (verticalTubeDomain k) ∧ MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus ∧
      InjOn (verticalTubeChart k) (verticalTubeDomain k) ∧ ∀ p ∈ verticalTubeDomain k, IsSmoothLocalDiffeomorphAt (verticalTubeChart k) p)
    (hTH : IsOpen (horizontalTubeDomain k) ∧ MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus ∧
      InjOn (horizontalTubeChart k) (horizontalTubeDomain k) ∧ ∀ p ∈ horizontalTubeDomain k, IsSmoothLocalDiffeomorphAt (horizontalTubeChart k) p)
    (cVV : TubePairOverlapsAtCorners k .vertical .verticalDeck ∧ TubePairOverlapsAtCorners k .vertical .verticalInvDeck ∧ TubePairOverlapsAtCorners k .vertical .verticalInv)
    (cHH : TubePairOverlapsAtCorners k .horizontal .horizontalDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNegDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNeg)
    (cH0 : TubePairOverlapsAtCorners k .horizontal .verticalDeck ∧ TubePairOverlapsAtCorners k .horizontal .vertical)
    (cHi : TubePairOverlapsAtCorners k .horizontal .verticalInv ∧ TubePairOverlapsAtCorners k .horizontal .verticalInvDeck)
    (clV : ∀ m : ℝ, m < tubeRadius k → IsClosedInGenericLocus (verticalTubeChart k '' {p | p ∈ verticalTubeDomain k ∧ relativeNormalSize k .vertical p ≤ m}))
    (clH : ∀ m : ℝ, m < tubeRadius k → IsClosedInGenericLocus (horizontalTubeChart k '' {p | p ∈ horizontalTubeDomain k ∧ relativeNormalSize k .horizontal p ≤ m}))
    (cp : ComplementOfTubesIsCompact k) : TubeAtlas k := by
  have hV := hTV.2.1
  have hH := hTH.2.1
  have sI : InjOn negInversionSymmetry genericLocus := fun a ha b hb h => (negInversionSymmetry_eq_iff S ha hb).1 h
  have sL : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt negInversionSymmetry u := S.isSmoothLocalDiffeomorphAt
  have dL : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt deckInvolution u := fun u hu => (A.isSmoothLocalDiffeomorphAt u hu).1
  refine ⟨hs, ?_, ?_, ?_, cp⟩
  · intro D
    cases D
    · exact hTV
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := deckInvolution) (f := verticalTubeChart k) A.mapsTo_genericLocus.1 (injOn_deckInvolution_genericLocus A) dL hTV
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := negInversionSymmetry) (f := deckInvolution ∘ verticalTubeChart k) S.mapsTo sI sL
        (isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := deckInvolution) (f := verticalTubeChart k) A.mapsTo_genericLocus.1 (injOn_deckInvolution_genericLocus A) dL hTV)
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := negInversionSymmetry) (f := verticalTubeChart k) S.mapsTo sI sL hTV
    · exact hTH
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := deckInvolution) (f := horizontalTubeChart k) A.mapsTo_genericLocus.1 (injOn_deckInvolution_genericLocus A) dL hTH
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := negInversionSymmetry) (f := deckInvolution ∘ horizontalTubeChart k) S.mapsTo sI sL
        (isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := deckInvolution) (f := horizontalTubeChart k) A.mapsTo_genericLocus.1 (injOn_deckInvolution_genericLocus A) dL hTH)
    · exact isOpen_mapsTo_injOn_smoothLocalDiffeomorph_comp (g := negInversionSymmetry) (f := horizontalTubeChart k) S.mapsTo sI sL hTH
  · have hall : ∀ n, ∀ b ∈ basicCornerPairs, TubePairOverlapsAtCorners k (iterateSymmetryImage n b.1) (iterateSymmetryImage n b.2) := by
      intro n
      induction n with
      | zero =>
        intro b hb
        simp only [basicCornerPairs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact cVV.1
        · exact cVV.2.1
        · exact cVV.2.2
        · exact cHH.1
        · exact cHH.2.1
        · exact cHH.2.2
        · exact cH0.1
        · exact cH0.2
        · exact cHi.1
        · exact cHi.2
      | succ n ih => intro b hb; exact tubePairOverlapsAtCorners_symmetryImage S A hV hH (ih b hb)
    intro D D' hne
    obtain ⟨n, -, b, hb, h⟩ := exists_iterateSymmetryImage_basicCornerPairs D D' hne
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hall n b hb
    · exact tubePairOverlapsAtCorners_symm (hall n b hb)
  · intro D
    cases D
    · exact clV
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .verticalInvDeck) (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .vertical) clV)
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .verticalDeck)
        (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .verticalInvDeck) (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .vertical) clV))
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .vertical) clV
    · exact clH
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontalNegDeck) (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontal) clH)
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontalDeck)
        (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontalNegDeck) (isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontal) clH))
    · exact isClosedInGenericLocus_image_symmetryImage S A hV hH (D := .horizontal) clH

end MonopoleEquations.TubeAtlasSymmetry

namespace MonopoleEquations.BubbleGluing

theorem eventuallyTubeAtlas_of_facts [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact IsOrderFourSymmetry] [Fact VerticalTubeIsChart] [Fact HorizontalTubeIsChart]
    [Fact VerticalCornerOverlaps] [Fact HorizontalCornerOverlaps] [Fact MixedCornerOverlapsAtZero] [Fact MixedCornerOverlapsAtInfinity] [Fact SmallVerticalTubesClosed] [Fact SmallHorizontalTubesClosed]
    [Fact EventuallyComplementCompact] : EventuallyTubeAtlas := by
  filter_upwards [(Fact.out : BasicCutoffProperties).eventually_isSmall (1 / 1000) (by norm_num), (Fact.out : VerticalTubeIsChart),
    (Fact.out : HorizontalTubeIsChart), (Fact.out : VerticalCornerOverlaps), (Fact.out : HorizontalCornerOverlaps), (Fact.out : MixedCornerOverlapsAtZero),
    (Fact.out : MixedCornerOverlapsAtInfinity), (Fact.out : SmallVerticalTubesClosed), (Fact.out : SmallHorizontalTubesClosed), (Fact.out : EventuallyComplementCompact)]
    with k hs tv th c1 c2 c3 c4 cv ch cp
  exact MonopoleEquations.TubeAtlasSymmetry.tubeAtlas_of_overlaps_of_closed k hs Fact.out Fact.out tv th c1 c2 c3 c4 cv ch cp

instance instFactEventuallyTubeAtlas
    [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact IsOrderFourSymmetry] [Fact VerticalTubeIsChart] [Fact HorizontalTubeIsChart]
    [Fact VerticalCornerOverlaps] [Fact HorizontalCornerOverlaps] [Fact MixedCornerOverlapsAtZero] [Fact MixedCornerOverlapsAtInfinity] [Fact SmallVerticalTubesClosed] [Fact SmallHorizontalTubesClosed]
    [Fact EventuallyComplementCompact] : Fact EventuallyTubeAtlas := ⟨eventuallyTubeAtlas_of_facts⟩

end MonopoleEquations.BubbleGluing
