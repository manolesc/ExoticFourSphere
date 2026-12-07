import MonopoleEquations.ConnectionsAndCurvature.CentralFactorwiseConjugation
open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace BundleRestriction
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem exists_mem_nhds_chart_symm_not_mem_finset {F : Set RealFourSpace} {x : RealFourSpace} (hF : F ∈ 𝓝 x) (a : Fin 𝒜.numCharts) (S : Finset X) :
    ∃ y ∈ F, y ∈ 𝒜.chartTarget a → (𝒜.chart a).symm y ∉ (S : Set X) := by
  have hinf : F.Infinite := infinite_of_mem_nhds x hF
  obtain ⟨y, hyF, hyT⟩ := (hinf.sdiff ((S.finite_toSet).image (𝒜.chart a))).nonempty
  refine ⟨y, hyF, fun hy hS => hyT ⟨_, hS, (𝒜.chart a).right_inv hy⟩⟩

theorem transition_comp_and_chart_symm_of_mem_overlap {a b c : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) :
    𝒜.transition a b y ∈ 𝒜.overlap b c ∧ 𝒜.transition b c (𝒜.transition a b y) = 𝒜.transition a c y ∧
    (𝒜.chart b).symm (𝒜.transition a b y) = (𝒜.chart a).symm y ∧ (𝒜.chart c).symm (𝒜.transition a c y) = (𝒜.chart a).symm y ∧
    𝒜.transition a c y ∈ 𝒜.chartTarget c := by
  obtain ⟨⟨_, hb⟩, ⟨_, hc⟩⟩ := hy
  simp only [Set.mem_preimage] at hb hc
  have e1 : (𝒜.chart b).symm (𝒜.transition a b y) = (𝒜.chart a).symm y := (𝒜.chart b).left_inv hb
  have e2 : (𝒜.chart c).symm (𝒜.transition a c y) = (𝒜.chart a).symm y := (𝒜.chart c).left_inv hc
  refine ⟨⟨(𝒜.chart b).map_source hb, ?_⟩, ?_, e1, e2, (𝒜.chart c).map_source hc⟩
  · simp only [Set.mem_preimage, e1]; exact hc
  · simp only [FiniteAtlas.transition, Function.comp_apply] at e1 ⊢; rw [e1]

end BundleRestriction
end MonopoleEquations
