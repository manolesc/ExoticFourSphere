import FourManifoldQuotient.RankSumHomology.RotationInvariantRankSumBasics

open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric Function

namespace FourManifoldQuotient
namespace RotationInvariantAlternatingRankSum

noncomputable def firstCoordPosRealProdCircleHomeomorph (S : Set ComplexTwoSpace) (hS : IsRotationInvariant S) : ↥(firstCoordPosReal S) × Circle ≃ₜ ↥S where
  toFun x := ⟨((x.2 : ℂ) * x.1.1.1, x.1.1.2), (hS x.1.1 x.1.2.1).2 x.2⟩
  invFun q := (⟨(((‖q.1.1‖ : ℝ) : ℂ), q.1.2), mk_norm_fst_mem_firstCoordPosReal hS q⟩, phase q.1.1 (hS q.1 q.2).1)
  left_inv x := by
    obtain ⟨⟨p, hp, hp1⟩, u⟩ := x
    have h0 : p.1 ≠ 0 := (hS p hp).1
    have hn : ‖(u : ℂ) * p.1‖ = ‖p.1‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    have hr : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) (Circle.ext ?_)
    · simp only
      rw [hn, ← hp1]
    · simp only [coe_phase]
      rw [hn]
      conv_lhs => rw [hp1]
      field_simp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self hr
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    have h0 : q.1 ≠ 0 := (hS q hq).1
    have hr : ((‖q.1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp only [coe_phase]
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · show Continuous fun q : ↥S => q.1.1 / ((‖q.1.1‖ : ℝ) : ℂ)
      refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
      exact_mod_cast norm_ne_zero_iff.mpr (hS q.1 q.2).1

theorem hasAlternatingRankSum_zero_of_isRotationInvariant [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumProdCircleZero] {S : Set ComplexTwoSpace} (hS : IsRotationInvariant S) (hF : HasFiniteHomology ↥S) :
    HasAlternatingRankSum ↥S 0 := by
  have e := firstCoordPosRealProdCircleHomeomorph S hS
  have h1 : HasFiniteHomology (↥(firstCoordPosReal S) × Circle) := hasFiniteHomology_of_homeomorph e.symm hF
  exact hasAlternatingRankSum_of_homeomorph e ((Fact.out : AlternatingRankSumProdCircleZero) ↥(firstCoordPosReal S) (Or.inr h1)).1

theorem nonempty_homeomorph_image_of_isEmbedding {X : Type} [TopologicalSpace X] (g : ComplexTwoSpace → X) {S T : Set ComplexTwoSpace} (hT : T ⊆ S)
    (he : Topology.IsEmbedding (fun p : ↥S => g p.1)) : Nonempty (↥T ≃ₜ ↥(g '' T)) := by
  have h2 : Topology.IsEmbedding (fun p : ↥T => g p.1) :=
    he.comp (Topology.IsEmbedding.inclusion hT)
  exact ⟨h2.toHomeomorph.trans (Homeomorph.setCongr (Set.image_eq_range g T).symm)⟩

theorem hasAlternatingRankSum_image_zero_of_isRotationInvariant [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumProdCircleZero] {X : Type} [TopologicalSpace X] (g : ComplexTwoSpace → X)
    {S T : Set ComplexTwoSpace} (hT : T ⊆ S) (he : Topology.IsEmbedding (fun p : ↥S => g p.1))
    (hR : IsRotationInvariant T) (hF : HasFiniteHomology ↥(g '' T)) : HasAlternatingRankSum ↥(g '' T) 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_image_of_isEmbedding g hT he
  exact hasAlternatingRankSum_of_homeomorph e (hasAlternatingRankSum_zero_of_isRotationInvariant hR (hasFiniteHomology_of_homeomorph e.symm hF))

theorem rotationInvariantExcision_of_facts [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : RotationInvariantExcision := by
  refine ⟨fun S hS hF => hasAlternatingRankSum_zero_of_isRotationInvariant hS hF, ?_⟩
  intro X _ Y Y' ι _ g S Z hY hY' hYY' hi hdis
  have hinj : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, g i p = g i q → p = q := fun i p hp q hq h =>
    congrArg Subtype.val ((hi i).2.2.2.2.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have hopen : ∀ i, IsOpen (g i '' S i) := fun i => by
    rw [Set.image_eq_range]; exact (hi i).2.2.2.2.isOpen_range
  have hWi : ∀ i, Y' ∩ g i '' S i = g i '' (S i \ Z i) := by
    intro i; ext x; constructor
    · rintro ⟨hx', p, hp, rfl⟩
      refine ⟨p, ⟨hp, fun hz => ?_⟩, rfl⟩
      rw [hYY'] at hx'
      exact hx'.2 (mem_iUnion.2 ⟨i, p, hz, rfl⟩)
    · rintro ⟨p, ⟨hp, hpz⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      rw [hYY']
      refine ⟨(hi i).2.2.2.1 ⟨p, hp, rfl⟩, fun hx => ?_⟩
      obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 hx
      by_cases hij : j = i
      · subst hij
        exact hpz (hinj j q ((hi j).1 hq) p hp hqe ▸ hq)
      · exact Set.disjoint_left.1 (hdis j i hij) ⟨q, (hi j).1 hq, hqe⟩ ⟨p, hp, rfl⟩
  have hUo : IsOpen (⋃ i, g i '' S i) := isOpen_iUnion hopen
  have hWU : Y' ∩ ⋃ i, g i '' S i = ⋃ i, g i '' (S i \ Z i) := by
    rw [Set.inter_iUnion]; exact iUnion_congr hWi
  have hYU : Y' ∪ ⋃ i, g i '' S i = Y := by
    ext x; constructor
    · rintro (h | h)
      · rw [hYY'] at h; exact h.1
      · obtain ⟨i, hx⟩ := mem_iUnion.1 h; exact (hi i).2.2.2.1 hx
    · intro hx
      by_cases hz : x ∈ ⋃ i, g i '' Z i
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
        exact Or.inr (mem_iUnion.2 ⟨i, p, (hi i).1 hp, rfl⟩)
      · left; rw [hYY']; exact ⟨hx, hz⟩
  have hdU : Pairwise (Disjoint on fun i => g i '' S i) := fun i j hij => hdis i j hij
  have hdW : Pairwise (Disjoint on fun i => g i '' (S i \ Z i)) := fun i j hij =>
    (hdis i j hij).mono (image_mono sdiff_subset) (image_mono sdiff_subset)
  have hWo : ∀ i, IsOpen (g i '' (S i \ Z i)) := fun i => by
    rw [← hWi]; exact hY'.inter (hopen i)
  have hU0 := hasAlternatingRankSum_iUnion_zero (fun i => g i '' S i) hopen hdU
    (fun i hf => hasAlternatingRankSum_image_zero_of_isRotationInvariant (g i) subset_rfl (hi i).2.2.2.2.isEmbedding (hi i).2.1 hf)
  have hW0 := hasAlternatingRankSum_iUnion_zero (fun i => g i '' (S i \ Z i)) hWo hdW
    (fun i hf => hasAlternatingRankSum_image_zero_of_isRotationInvariant (g i) sdiff_subset (hi i).2.2.2.2.isEmbedding (hi i).2.2.1 hf)
  have mv := (Fact.out : AlternatingRankSumOpenUnionFormula) X Y' (⋃ i, g i '' S i) hY' hUo
  refine ⟨fun hfSZ hfY => ?_, fun hfS hfY hfY' c hc => ?_⟩
  · have hW : HasAlternatingRankSum ↥(Y' ∩ ⋃ i, g i '' S i) 0 := hasAlternatingRankSum_congr_set hWU.symm (hW0 (Or.inr fun i => by
      obtain ⟨e⟩ := nonempty_homeomorph_image_of_isEmbedding (g i) (sdiff_subset : S i \ Z i ⊆ S i) (hi i).2.2.2.2.isEmbedding
      exact hasFiniteHomology_of_homeomorph e (hfSZ i)))
    obtain ⟨h1, h2⟩ := mv.2.1 (hasFiniteHomology_congr_set hYU.symm hfY) (hasFiniteHomology_of_hasAlternatingRankSum hW)
    refine ⟨h1, fun c hc => hasAlternatingRankSum_congr_set hYU ?_⟩
    simpa using mv.1 c 0 0 hc (hU0 (Or.inl h2)) hW
  · have hU : HasAlternatingRankSum ↥(⋃ i, g i '' S i) 0 := hU0 (Or.inr fun i => by
      obtain ⟨e⟩ := nonempty_homeomorph_image_of_isEmbedding (g i) (subset_rfl : S i ⊆ S i) (hi i).2.2.2.2.isEmbedding
      exact hasFiniteHomology_of_homeomorph e (hfS i))
    have hfW := mv.2.2 (hasFiniteHomology_congr_set hYU.symm hfY) hfY' (hasFiniteHomology_of_hasAlternatingRankSum hU)
    have hW : HasAlternatingRankSum ↥(Y' ∩ ⋃ i, g i '' S i) 0 :=
      hasAlternatingRankSum_congr_set hWU.symm (hW0 (Or.inl (hasFiniteHomology_congr_set hWU hfW)))
    obtain ⟨c', hc'⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 _ hfY'
    have hY : HasAlternatingRankSum ↥Y c' := hasAlternatingRankSum_congr_set hYU (by simpa using mv.1 c' 0 0 hc' hU hW)
    have := (Fact.out : AlternatingRankSumBasicProperties).2.1 _ c' c hY hc
    subst this
    exact hc'

end RotationInvariantAlternatingRankSum

theorem rotationInvariantExcision [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : RotationInvariantExcision := RotationInvariantAlternatingRankSum.rotationInvariantExcision_of_facts

instance instFactRotationInvariantExcision [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] :
    Fact RotationInvariantExcision := ⟨rotationInvariantExcision⟩

end FourManifoldQuotient
