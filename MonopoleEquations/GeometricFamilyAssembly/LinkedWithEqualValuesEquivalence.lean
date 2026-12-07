import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluingRelationLinking
open BubbleGluing

section
variable [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties]
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η) (hU : ModelFrameRegionProperties c 𝔞.gluingData)
include hU

theorem exists_localFrameSystem_link_iff : ∃ F : LocalFrameSystem 𝔞.filledSpace ChartKind, (∀ i, ∀ u ∈ 𝔞.chartDomain i, F.PointsFrameRelated 𝔞.complementImageClosedBall (i, u) (i, u)) ∧
    (∀ a b, F.PointsFrameRelated 𝔞.complementImageClosedBall a b → F.PointsFrameRelated 𝔞.complementImageClosedBall b a) ∧ (∀ a b d, F.PointsFrameRelated 𝔞.complementImageClosedBall a b → F.PointsFrameRelated 𝔞.complementImageClosedBall b d → F.PointsFrameRelated 𝔞.complementImageClosedBall a d) ∧
    ∀ i u j v, u ∈ 𝔞.chartDomain i → v ∈ 𝔞.chartDomain j →
      (F.PointsFrameRelated 𝔞.complementImageClosedBall (i, u) (j, v) ↔ FrameRelatedGerms 𝔞.complementImageClosedBall (𝔞.chartMap i) (𝔞.chartMap j) (𝔞.chartFrame i) (𝔞.chartFrame j) u v) := by
  obtain ⟨⟨F, hFU, hFπ, hFe⟩, -⟩ := (Fact.out : ChartFrameSystemExists) c C₁ C₀ C R η 𝔞 hU
  obtain ⟨h1, h2, h3, -⟩ := (@Fact.out LinkEquivalenceAdaptedLocalIsometryProperties _) F 𝔞.complementImageClosedBall
  refine ⟨F, fun i u hu => h1 i u (hFU ▸ hu), h2, h3, fun i u j v hu hv => ?_⟩
  simp only [LocalFrameSystem.PointsFrameRelated, hFU, hFπ, hFe]
  exact ⟨fun h => h.2.2, fun h => ⟨hu, hv, h⟩⟩

theorem linkedWithEqualValues_refl {i : ChartKind} {u : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) : 𝔞.LinkedWithEqualValues i u i u := by
  obtain ⟨F, hr, -, -, hi⟩ := exists_localFrameSystem_link_iff 𝔞 hU
  exact ⟨(hi i u i u hu hu).1 (hr i u hu), rfl, fun s => ⟨rfl, rfl, rfl⟩⟩

theorem linkedWithEqualValues_symm {i j : ChartKind} {u v : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) (hv : v ∈ 𝔞.chartDomain j) (h : 𝔞.LinkedWithEqualValues i u j v) :
    𝔞.LinkedWithEqualValues j v i u := by
  obtain ⟨F, -, hs, -, hi⟩ := exists_localFrameSystem_link_iff 𝔞 hU
  refine ⟨(hi j v i u hv hu).1 (hs _ _ ((hi i u j v hu hv).2 h.1)), h.2.1.symm, fun s => ?_⟩
  obtain ⟨a, b, d⟩ := h.2.2 s
  exact ⟨a.symm, b.symm, d.symm⟩

theorem linkedWithEqualValues_trans {i j k : ChartKind} {u v w : RealFourSpace} (hu : u ∈ 𝔞.chartDomain i) (hv : v ∈ 𝔞.chartDomain j) (hw : w ∈ 𝔞.chartDomain k)
    (h : 𝔞.LinkedWithEqualValues i u j v) (h' : 𝔞.LinkedWithEqualValues j v k w) : 𝔞.LinkedWithEqualValues i u k w := by
  obtain ⟨F, -, -, ht, hi⟩ := exists_localFrameSystem_link_iff 𝔞 hU
  refine ⟨(hi i u k w hu hw).1 (ht _ _ _ ((hi i u j v hu hv).2 h.1) ((hi j v k w hv hw).2 h'.1)),
    h.2.1.trans h'.2.1, fun s => ?_⟩
  obtain ⟨a, b, d⟩ := h.2.2 s
  obtain ⟨a', b', d'⟩ := h'.2.2 s
  exact ⟨a.trans a', b.trans b', d.trans d'⟩
end

end GluingRelationLinking

namespace BubbleGluing
theorem linkedWithEqualValues_isEquivalence [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : LinkedWithEqualValuesIsEquivalence := by
  intro c C₁ C₀ C R η 𝔞 hU i u hu
  refine ⟨GluingRelationLinking.linkedWithEqualValues_refl 𝔞 hU hu, fun j v hv h => ⟨GluingRelationLinking.linkedWithEqualValues_symm 𝔞 hU hu hv h, fun k w hw h' => ?_⟩⟩
  exact GluingRelationLinking.linkedWithEqualValues_trans 𝔞 hU hu hv hw h h'

instance instFactLinkedWithEqualValuesIsEquivalence [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : Fact LinkedWithEqualValuesIsEquivalence :=
  ⟨linkedWithEqualValues_isEquivalence⟩
end BubbleGluing
end MonopoleEquations
