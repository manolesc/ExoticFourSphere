import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem isLocalHomeomorphOn_of_isLocalDiffeomorphAt {f : ComplexTwoSpace → X} {S : Set ComplexTwoSpace} (h : ∀ u ∈ S, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ f u) :
    IsLocalHomeomorphOn f S :=
  IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := modelComplexTwoSpace) (J := 𝓡 4) (n := ∞) (fun x => h x.1 x.2)

theorem isOpen_image_of_isLocalDiffeomorphAt {f : ComplexTwoSpace → X} {S W : Set ComplexTwoSpace} (h : ∀ u ∈ S, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ f u)
    (hW : IsOpen W) (hWS : W ⊆ S) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (isLocalHomeomorphOn_of_isLocalDiffeomorphAt h).map_nhds_eq (hWS hx)]
  exact Filter.image_mem_map (hW.mem_nhds hx)

theorem isOpenEmbedding_restrict_of_injOn {f : ComplexTwoSpace → X} {S : Set ComplexTwoSpace} (hS : IsOpen S)
    (h : ∀ u ∈ S, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ f u) (hi : InjOn f S) :
    Topology.IsOpenEmbedding (fun p : ↥S => f p.1) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (isLocalHomeomorphOn_of_isLocalDiffeomorphAt h).continuousOn.domRestrict
  · intro a b hab; exact Subtype.ext (hi a.2 b.2 hab)
  · intro W hW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    have : (fun p : ↥S => f p.1) '' (Subtype.val ⁻¹' W') = f '' (W' ∩ S) := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨hp, p.2⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩; exact ⟨⟨x, hxS⟩, hx, rfl⟩
    rw [this]; exact isOpen_image_of_isLocalDiffeomorphAt h (hW'.inter hS) inter_subset_right

def homeomorphImage {f : ComplexTwoSpace → X} {S : Set ComplexTwoSpace} (hf : Topology.IsOpenEmbedding (fun p : ↥S => f p.1)) :
    ↥S ≃ₜ ↥(f '' S) :=
  hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))

theorem hasFiniteHomology_of_hasAlternatingRankSum {Y : Type} [TopologicalSpace Y] {c : ℤ} (h : HasAlternatingRankSum Y c) : HasFiniteHomology Y := by
  obtain ⟨d, hd, -⟩ := h; exact ⟨d, hd⟩

theorem hasAlternatingRankSum_of_homeomorph (hB : AlternatingRankSumBasicProperties) {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {c : ℤ} (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum Z c :=
  hB.2.2.2.1 Y Z c e.toHomotopyEquiv h

theorem hasFiniteHomology_of_homeomorph (hB : AlternatingRankSumBasicProperties) {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (h : HasFiniteHomology Y) : HasFiniteHomology Z := by
  obtain ⟨c, hc⟩ := hB.1 Y h
  exact hasFiniteHomology_of_hasAlternatingRankSum (hasAlternatingRankSum_of_homeomorph hB e hc)

end ModelCellDecomposition
end MonopoleEquations
