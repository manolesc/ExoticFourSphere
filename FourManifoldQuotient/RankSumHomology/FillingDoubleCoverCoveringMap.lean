import FourManifoldQuotient.RankSumHomology.FillingDoubleCoverPieces
import Mathlib.Topology.Covering.Basic

open scoped Manifold ContDiff Topology
open Set Metric

namespace FourManifoldQuotient.FillingDoubleCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  [ClosedFourManifold Sg]

def movedPoints (c : TubularInvolution X) : Set X := {x | c.involution x ≠ x}

def centralTorusCompl (Fl : QuotientFilling c A Sg) : Set Sg := (range fun t => Fl.solidTorusMap (t, 0))ᶜ

theorem movedPoints_eq (c : TubularInvolution X) : movedPoints c = (range fun t => c.tube (t, 0))ᶜ := by
  ext x; simp [movedPoints, c.involution_eq_self_iff]

theorem continuous_involution (c : TubularInvolution X) : Continuous c.involution := c.contMDiff_involution.continuous

theorem isOpen_movedPoints (c : TubularInvolution X) : IsOpen (movedPoints c) := isOpen_ne_fun (continuous_involution c) continuous_id

theorem isOpen_centralTorusCompl (Fl : QuotientFilling c A Sg) : IsOpen (centralTorusCompl Fl) := by
  refine (IsCompact.isClosed (isCompact_range ?_)).isOpen_compl
  rw [continuous_iff_continuousAt]; intro t
  exact ContinuousAt.comp (g := Fl.solidTorusMap) (Fl.solidTorusMap_isLocalDiffeomorphAt t 0 (by simp)).contMDiffAt.continuousAt
    (continuous_id.prodMk continuous_const).continuousAt

def restrictedQuotientMap (Fl : QuotientFilling c A Sg) : ↥(movedPoints c) → ↥(centralTorusCompl Fl) :=
  fun x => ⟨Fl.quotientMap x.1, fun ⟨t, ht⟩ => Fl.quotientMap_ne_solidTorusMap_zero x.1 t x.2 ht.symm⟩

def restrictedInvolution (c : TubularInvolution X) : ↥(movedPoints c) → ↥(movedPoints c) := fun x => ⟨c.involution x.1, by
  show c.involution (c.involution x.1) ≠ c.involution x.1
  rw [c.involution_involution]; exact fun h => x.2 h.symm⟩

theorem continuous_restrictedInvolution (c : TubularInvolution X) : Continuous (restrictedInvolution c) :=
  ((continuous_involution c).comp continuous_subtype_val).subtype_mk _

theorem restrictedInvolution_restrictedInvolution (c : TubularInvolution X) (x : ↥(movedPoints c)) : restrictedInvolution c (restrictedInvolution c x) = x := Subtype.ext (c.involution_involution x.1)

def restrictedInvolutionHomeomorph (c : TubularInvolution X) : ↥(movedPoints c) ≃ₜ ↥(movedPoints c) where
  toFun := restrictedInvolution c
  invFun := restrictedInvolution c
  left_inv := restrictedInvolution_restrictedInvolution c
  right_inv := restrictedInvolution_restrictedInvolution c
  continuous_toFun := continuous_restrictedInvolution c
  continuous_invFun := continuous_restrictedInvolution c

theorem isLocalHomeomorphOn_quotientMap_movedPoints (Fl : QuotientFilling c A Sg) : IsLocalHomeomorphOn Fl.quotientMap (movedPoints c) :=
  IsLocalHomeomorphOn.mk _ _ fun x hx => by
    obtain ⟨Φ, h1, h2⟩ := Fl.quotientMap_isLocalDiffeomorphAt x hx
    exact ⟨Φ.toOpenPartialHomeomorph, h1, h2⟩

theorem continuous_restrictedQuotientMap (Fl : QuotientFilling c A Sg) : Continuous (restrictedQuotientMap Fl) := by
  refine Continuous.subtype_mk ?_ _
  exact (isLocalHomeomorphOn_quotientMap_movedPoints Fl).continuousOn.comp_continuous continuous_subtype_val (fun x => x.2)

theorem isLocalHomeomorph_restrictedQuotientMap (Fl : QuotientFilling c A Sg) : IsLocalHomeomorph (restrictedQuotientMap Fl) := by
  have h1 : IsLocalHomeomorph (Fl.quotientMap ∘ (Subtype.val : ↥(movedPoints c) → X)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ((isLocalHomeomorphOn_quotientMap_movedPoints Fl).comp
      (isOpen_movedPoints c).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.2))
  exact IsLocalHomeomorph.of_comp (g := (Subtype.val : ↥(centralTorusCompl Fl) → Sg)) (f := restrictedQuotientMap Fl) h1
    (isOpen_centralTorusCompl Fl).isOpenEmbedding_subtypeVal.isLocalHomeomorph (continuous_restrictedQuotientMap Fl)

theorem restrictedQuotientMap_eq_iff (Fl : QuotientFilling c A Sg) (x y : ↥(movedPoints c)) :
    restrictedQuotientMap Fl y = restrictedQuotientMap Fl x ↔ y = x ∨ y = restrictedInvolution c x := by
  constructor
  · intro h
    rcases (Fl.quotientMap_eq_iff x.1 y.1 x.2 y.2).1 (congrArg Subtype.val h).symm with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h1)
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext ((Fl.quotientMap_eq_iff x.1 (c.involution x.1) x.2 (restrictedInvolution c x).2).2 (Or.inr rfl)).symm

theorem restrictedQuotientMap_surjective (Fl : QuotientFilling c A Sg) : Function.Surjective (restrictedQuotientMap Fl) := by
  intro y
  rcases Fl.exists_eq_quotientMap_or_solidTorusMap_zero y.1 with ⟨x, hx, hq⟩ | ⟨t, ht⟩
  · exact ⟨⟨x, hx⟩, Subtype.ext hq⟩
  · exact absurd ⟨t, ht⟩ y.2

theorem isClosedMap_restrictedQuotientMap (Fl : QuotientFilling c A Sg) : IsClosedMap (restrictedQuotientMap Fl) := by
  intro C hC
  have hQ : Topology.IsQuotientMap (restrictedQuotientMap Fl) :=
    (isLocalHomeomorph_restrictedQuotientMap Fl).isOpenMap.isQuotientMap (continuous_restrictedQuotientMap Fl) (restrictedQuotientMap_surjective Fl)
  rw [← hQ.isClosed_preimage]
  have : restrictedQuotientMap Fl ⁻¹' (restrictedQuotientMap Fl '' C) = C ∪ restrictedInvolutionHomeomorph c '' C := by
    ext y; constructor
    · rintro ⟨x, hx, hxy⟩
      rcases (restrictedQuotientMap_eq_iff Fl x y).1 hxy.symm with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (hy | ⟨x, hx, rfl⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨x, hx, ((restrictedQuotientMap_eq_iff Fl x (restrictedInvolution c x)).2 (Or.inr rfl)).symm⟩
  rw [this]; exact hC.union ((restrictedInvolutionHomeomorph c).isClosedMap C hC)

theorem isCoveringMap_restrictedQuotientMap (Fl : QuotientFilling c A Sg) : IsCoveringMap (restrictedQuotientMap Fl) := by
  have h := IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (s := univ) (isClosedMap_restrictedQuotientMap Fl)
    (fun y _ => by
      obtain ⟨x, rfl⟩ := restrictedQuotientMap_surjective Fl y
      refine (Set.toFinite {x, restrictedInvolution c x}).subset fun z hz => ?_
      rcases (restrictedQuotientMap_eq_iff Fl x z).1 hz with h | h <;> simp [h])
    ((isLocalHomeomorph_restrictedQuotientMap Fl).isLocalHomeomorphOn.mono (subset_univ _))
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr h

theorem ncard_preimage_restrictedQuotientMap_eq_two (Fl : QuotientFilling c A Sg) (y : ↥(centralTorusCompl Fl)) : (restrictedQuotientMap Fl ⁻¹' {y}).ncard = 2 := by
  obtain ⟨x, rfl⟩ := restrictedQuotientMap_surjective Fl y
  have : restrictedQuotientMap Fl ⁻¹' {restrictedQuotientMap Fl x} = {x, restrictedInvolution c x} := by
    ext z; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]; exact restrictedQuotientMap_eq_iff Fl x z
  rw [this, ncard_pair]
  intro h; exact x.2 (congrArg Subtype.val h).symm

theorem hasAlternatingRankSum_of_quotientFilling (hB : AlternatingRankSumBasicProperties) (hMV : AlternatingRankSumOpenUnionFormula) (hC : AlternatingRankSumProdCircleZero) (hD : DoubleCoverAlternatingRankSum)
    (Fl : QuotientFilling c A Sg) (n : ℤ) (hX : HasAlternatingRankSum X (2 * n)) : HasAlternatingRankSum Sg n := by
  have hXs := hasAlternatingRankSum_compl_range_zeroSection hB hMV hC c.tube c.tube_injOn (fun p hp => by
    obtain ⟨Φ, h1, h2⟩ := c.tube_isLocalDiffeomorphAt p.1 p.2 (mem_ball_zero_iff.1 hp.2)
    exact ⟨Φ.toOpenPartialHomeomorph, h1, h2⟩) (hasFiniteHomology_and_truncatedAlternatingRankSum_eq hB X).1
  have hSs := hasAlternatingRankSum_compl_range_zeroSection hB hMV hC Fl.solidTorusMap Fl.solidTorusMap_injOn (fun p hp => by
    obtain ⟨Φ, h1, h2⟩ := Fl.solidTorusMap_isLocalDiffeomorphAt p.1 p.2 (mem_ball_zero_iff.1 hp.2)
    exact ⟨Φ.toOpenPartialHomeomorph, h1, h2⟩) (hasFiniteHomology_and_truncatedAlternatingRankSum_eq hB Sg).1
  obtain ⟨m, hm⟩ := hB.1 Sg (hasFiniteHomology_and_truncatedAlternatingRankSum_eq hB Sg).1
  have hXs' : HasAlternatingRankSum ↥(movedPoints c) (2 * n) := by rw [movedPoints_eq]; exact hXs.2 _ hX
  have hFin : HasFiniteHomology ↥(movedPoints c) := by rw [movedPoints_eq]; exact hXs.1
  have hcomplRank : HasAlternatingRankSum ↥(centralTorusCompl Fl) m := hSs.2 m hm
  have h2 := hD _ _ (restrictedQuotientMap Fl) (isCoveringMap_restrictedQuotientMap Fl) (ncard_preimage_restrictedQuotientMap_eq_two Fl) hFin m hcomplRank
  have hnm : n = m := by have := hB.2.1 _ _ _ hXs' h2; omega
  rw [hnm]; exact hm

end FourManifoldQuotient.FillingDoubleCover
