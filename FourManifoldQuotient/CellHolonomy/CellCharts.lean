import FourManifoldQuotient.CellHolonomy.OffFixedLocusRetraction
import Mathlib.Analysis.Normed.Module.Connected

open Set Topology Metric unitInterval

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

abbrev cellDomain : Set (CircleProdCircle × (ℝ × ℝ)) := (univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40

theorem isPathConnected_annulus : IsPathConnected {x : ℝ × ℝ | 36 < ‖x‖ ∧ ‖x‖ < 40} := by
  have hr : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]; simp
  have h1 := (isPathConnected_sphere hr (0 : ℝ × ℝ) zero_le_one).prod
    ((convex_Ioo (36 : ℝ) 40).isPathConnected (nonempty_Ioo.mpr (by norm_num)))
  have h2 := h1.image (f := fun xs : (ℝ × ℝ) × ℝ => xs.2 • xs.1) (by fun_prop)
  convert h2 using 1
  ext y
  simp only [mem_ofPred_eq, mem_image, mem_prod, mem_sphere_iff_norm, sub_zero, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : ‖y‖ ≠ 0 := by linarith
    refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, h1, h2⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy]
    · rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  · rintro ⟨⟨x, s⟩, ⟨hx, hs1, hs2⟩, rfl⟩
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith)]
    exact ⟨hs1, hs2⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
  [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg)

theorem involution_cellChart_ne (i : Fin 2) (p : ↥cellDomain) : c.involution (S.cellChart i p.1) ≠ S.cellChart i p.1 := fun h =>
  (S.cellChart_ne_involution_cellChart i i p.1.1 p.1.1 p.1.2 p.1.2 (mem_ball_zero_iff.mp p.2.2)
    (mem_ball_zero_iff.mp p.2.2)).1 h.symm

def cellMap (i : Fin 2) : C(↥cellDomain, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
  ⟨fun p => ⟨Fl.quotientMap (S.cellChart i p.1), by rintro ⟨t, ht⟩; exact Fl.quotientMap_ne_solidTorusMap_zero _ t (involution_cellChart_ne S i p) ht.symm⟩, by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (continuousAt_quotientMap_of_involution_ne Fl (involution_cellChart_ne S i p)).comp (f := fun p : ↥cellDomain => S.cellChart i p.1)
      (S.isOpenEmbedding_cellChart i).continuous.continuousAt⟩

theorem coe_cellMap (i : Fin 2) (p : ↥cellDomain) : (cellMap S Fl i p).1 = Fl.quotientMap (S.cellChart i p.1) := rfl

theorem eq_and_eq_of_cellMap_eq (i j : Fin 2) (p p' : ↥cellDomain) (h : cellMap S Fl i p = cellMap S Fl j p') : i = j ∧ p = p' := by
  have h' : Fl.quotientMap (S.cellChart i p.1) = Fl.quotientMap (S.cellChart j p'.1) := congrArg Subtype.val h
  have hp := mem_ball_zero_iff.mp p.2.2
  have hp' := mem_ball_zero_iff.mp p'.2.2
  rcases eq_or_eq_involution_of_quotientMap_eq Fl (involution_cellChart_ne S i p) (involution_cellChart_ne S j p') h' with h1 | h1
  · have hij := ((S.cellChart_ne_involution_cellChart j i p'.1.1 p.1.1 p'.1.2 p.1.2 hp' hp).2 h1).symm
    subst hij
    exact ⟨rfl, ((S.isOpenEmbedding_cellChart i).injective h1).symm⟩
  · exact absurd h1 (S.cellChart_ne_involution_cellChart j i p'.1.1 p.1.1 p'.1.2 p.1.2 hp' hp).1

theorem isOpenEmbedding_cellMap (i : Fin 2) : IsOpenEmbedding (cellMap S Fl i) := by
  refine .of_continuous_injective_isOpenMap (cellMap S Fl i).continuous
    (fun p p' h => (eq_and_eq_of_cellMap_eq S Fl i i p p' h).2) ?_
  intro W hW
  have h1 : IsOpen ((fun p : ↥cellDomain => S.cellChart i p.1) '' W) := (S.isOpenEmbedding_cellChart i).isOpenMap W hW
  have h2 : IsOpen (Fl.quotientMap '' ((fun p : ↥cellDomain => S.cellChart i p.1) '' W)) :=
    isOpen_image_quotientMap Fl h1 (by rintro _ ⟨p, -, rfl⟩; exact involution_cellChart_ne S i p)
  convert h2.preimage continuous_subtype_val using 1
  ext e
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩; exact ⟨p, hp, Subtype.ext he⟩

def cellImage (i : Fin 2) : Set ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ := range (cellMap S Fl i)
def cellInnerImage (i : Fin 2) : Set ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ := cellMap S Fl i '' {p | ‖p.1.2‖ ≤ 36}
def complUnionCellInnerImage : Set ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ := (⋃ i, cellInnerImage S Fl i)ᶜ

theorem isOpen_cellImage (i : Fin 2) : IsOpen (cellImage S Fl i) := (isOpenEmbedding_cellMap S Fl i).isOpen_range

theorem isCompact_cellInnerImage (i : Fin 2) : IsCompact (cellInnerImage S Fl i) := by
  refine IsCompact.image ?_ (cellMap S Fl i).continuous
  rw [Subtype.isCompact_iff]
  convert (isCompact_univ (X := CircleProdCircle)).prod (isCompact_closedBall (0 : ℝ × ℝ) 36) using 1
  ext ⟨t, r⟩
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨mem_ball_zero_iff.mpr (by linarith), h⟩

theorem isOpen_complUnionCellInnerImage : IsOpen (complUnionCellInnerImage S Fl) :=
  (isClosed_iUnion_of_finite fun i => (isCompact_cellInnerImage S Fl i).isClosed).isOpen_compl

theorem cellInnerImage_subset_cellImage (i : Fin 2) : cellInnerImage S Fl i ⊆ cellImage S Fl i := by
  rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩

theorem mem_complUnionCellInnerImage_or_exists_mem_cellImage (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) : e ∈ complUnionCellInnerImage S Fl ∨ ∃ i, e ∈ cellImage S Fl i := by
  by_cases h : e ∈ complUnionCellInnerImage S Fl
  · exact Or.inl h
  · right
    simp only [complUnionCellInnerImage, mem_compl_iff, not_not, mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, cellInnerImage_subset_cellImage S Fl i hi⟩

theorem cellMap_mem_complUnionCellInnerImage (i : Fin 2) (p : ↥cellDomain) (hp : 36 < ‖p.1.2‖) : cellMap S Fl i p ∈ complUnionCellInnerImage S Fl := by
  simp only [complUnionCellInnerImage, mem_compl_iff, mem_iUnion, not_exists]
  rintro j ⟨p', hp', h⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_cellMap_eq S Fl j i p' p h
  exact absurd hp' (not_le.mpr hp)

theorem eq_of_mem_cellImage_of_mem_cellImage (i j : Fin 2) (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) (hi : e ∈ cellImage S Fl i) (hj : e ∈ cellImage S Fl j) :
    i = j := by
  obtain ⟨p, rfl⟩ := hi
  obtain ⟨p', hp'⟩ := hj
  exact (eq_and_eq_of_cellMap_eq S Fl j i p' p hp').1.symm

theorem exists_mapToZeroSectionTorusCompl_eq_of_mem (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) (he : e ∈ complUnionCellInnerImage S Fl) :
    ∃ p : ↥(offFixedLocus c S.piece S.map), p.1 ∈ S.cornerFreePart ∧ mapToZeroSectionTorusCompl S Fl p = e := by
  rcases exists_cornerFreePart_or_exists_cellChart S Fl e with h | ⟨i, t, r, hr, h⟩
  · exact h
  · exfalso
    have hD : (t, r) ∈ cellDomain := ⟨mem_univ _, mem_ball_zero_iff.mpr (by linarith)⟩
    apply he
    simp only [mem_iUnion]
    exact ⟨i, ⟨⟨(t, r), hD⟩, hr, Subtype.ext h⟩⟩

end CellGaugeExtension

end

end FourManifoldQuotient
