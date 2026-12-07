import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.APrioriEstimates.BoostedPinnedDegree
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import ClassicalDifferentialTopology.ClassicalTopology.Sphere.SimplyConnected
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {C R θ : ℝ} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {ζ : X → ℝ} {W ε v : ℝ}

theorem radius_eq_threeHalvesRadius_or_eq_of_not_mem_image (T : TubeCoveringChart S.metric Ω L ρ) (p : X) :
    (∃ x ∈ tube ρ, T.coveringMap x = p ∧ T.radius p = threeHalvesRadius x) ∨ (p ∉ T.coveringMap '' tube ρ ∧ T.radius p = ρ) := by
  unfold TubeCoveringChart.radius
  split_ifs with h
  · exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact Or.inr ⟨fun ⟨x, hx, e⟩ => h ⟨x, hx, e⟩, rfl⟩

theorem threeHalvesRadius_nonneg (x : RealFourSpace) : 0 ≤ threeHalvesRadius x := norm_nonneg _

theorem radius_nonneg (T : TubeCoveringChart S.metric Ω L ρ) (hρ : 0 ≤ ρ) (p : X) : 0 ≤ T.radius p := by
  rcases radius_eq_threeHalvesRadius_or_eq_of_not_mem_image T p with ⟨x, -, -, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact threeHalvesRadius_nonneg x
  · exact hρ

theorem depth_coveringMap_le_two_of_mem_tube (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {x : RealFourSpace} (hx : x ∈ tube ρ) : S.depth (T.coveringMap x) ≤ 2 :=
  (h.depth_bounds_on_tube x hx).1

theorem inv_lt_radius_of_neg_four_lt_depth (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (p : X) (hτ : -4 < S.depth p) : 1 / θ < T.radius p := by
  rcases radius_eq_threeHalvesRadius_or_eq_of_not_mem_image T p with ⟨x, hx, rfl, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · by_contra hc
    push_neg at hc
    have := (h.depth_bounds_on_tube x hx).2.1 hc
    linarith
  · have := h.one_div_add_four_le_length; linarith

theorem depth_nonneg_of_sub_two_le_radius (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (p : X) (hs : ρ - 2 ≤ T.radius p) : 0 ≤ S.depth p := by
  rcases radius_eq_threeHalvesRadius_or_eq_of_not_mem_image T p with ⟨x, hx, rfl, hs'⟩ | ⟨hp, -⟩
  · rw [hs'] at hs; exact (h.depth_bounds_on_tube x hx).2.2 hs
  · exact (h.depth_nonneg_of_notMem_image p hp).1

theorem tubeCutoff_eq_one_of_four_le_radius (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (p : X) (hs : 4 ≤ T.radius p) : ζ p = 1 := by
  rcases radius_eq_threeHalvesRadius_or_eq_of_not_mem_image T p with ⟨x, hx, rfl, hs'⟩ | ⟨hp, -⟩
  · rw [hs'] at hs; exact (h.cutoff_values_on_tube x hx).1 hs
  · exact h.quantitativeControl.cutoff_eq_one_of_depth_ge p (by linarith [(h.depth_nonneg_of_notMem_image p hp).1])

theorem mem_of_one_lt_radius (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (p : X) (hs : 1 < T.radius p) : p ∈ Ω := by
  rcases radius_eq_threeHalvesRadius_or_eq_of_not_mem_image T p with ⟨x, hx, rfl, hs'⟩ | ⟨hp, -⟩
  · rw [hs'] at hs; exact T.mem_of_one_lt_threeHalvesRadius x hx hs
  · exact (h.depth_nonneg_of_notMem_image p hp).2.1

theorem cutoff_eq_one_of_four_le_radius (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (p : X) (hs : 4 ≤ T.radius p) : S.cutoff p = 1 := by
  have hz := tubeCutoff_eq_one_of_four_le_radius h p hs
  have hp : p ∈ tsupport ζ := subset_tsupport _ (by simp [Function.mem_support, hz])
  exact (h.quantitativeControl.seedCutoff_eventuallyEq_one p hp).self_of_nhds

theorem farZone_one_subset (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) : T.farZone 1 ⊆ Ω := fun p hp => mem_of_one_lt_radius h p hp

end
end CutoffEnergyEstimate
end MonopoleEquations
