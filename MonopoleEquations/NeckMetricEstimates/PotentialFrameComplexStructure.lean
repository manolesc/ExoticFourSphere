import MonopoleEquations.NeckMetricEstimates.PlurisubharmonicPotential
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PlurisubharmonicPotential

theorem potentialFrameParallelComplexStructure [Fact PotentialFrameConnectionForm] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] : PotentialFrameParallelComplexStructure := by
  intro u x c hu hp
  obtain ⟨U, hU, hxU, huU, hpU⟩ := exists_isOpen_contDiffOn_and_posDef hu hp
  obtain ⟨he, hk⟩ := (Fact.out : PotentialFrameConnectionForm) u U hU huU hpU
  have hev : (fun y => (potentialFrame u).connectionFormICoeff y +
      (potentialFrame u).scaledComplexGradient (1 / 4) (fun y => Real.log ((potentialFrame u).volumeDensity y) - u y + c) y) =ᶠ[𝓝 x]
      frameComponents (potentialFrame u) (conjugateDifferentialForm u) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) fun y hy => connectionFormICoeff_add_scaledComplexGradient_eq c he hU huU hpU hy (hk y hy).2
  have hM : antisymmetrize ℝ (covariantDeriv (potentialFrame u) (Connection.cotangentTensor 0 (potentialFrame u)) (fun y => (potentialFrame u).connectionFormICoeff y +
      (potentialFrame u).scaledComplexGradient (1 / 4) (fun y => Real.log ((potentialFrame u).volumeDensity y) - u y + c) y) x) =
      antisymmetrize ℝ (covariantDeriv (potentialFrame u) (Connection.cotangentTensor 0 (potentialFrame u)) (frameComponents (potentialFrame u) (conjugateDifferentialForm u)) x) := by
    rw [(covariantDeriv_congr hev).eq_of_nhds]
  obtain ⟨h1, h2⟩ := selfDualPart_eq_and_antiSelfDualPart_eq_zero_of_eq_inner _ (antisymmetrize_covariantDeriv_conjugateDifferentialForm he hU huU hpU hxU)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hk x hxU).1, norm_zero]
  · show ‖selfDualComponents ℝ (antisymmetrize ℝ _) - unitSelfDualI‖ ≤ 0
    rw [hM, h1, sub_self, norm_zero]
  · show ‖antiSelfDualComponents ℝ (antisymmetrize ℝ _)‖ ≤ 0
    rw [hM, h2, norm_zero]

instance instFactPotentialFrameParallelComplexStructure [Fact PotentialFrameConnectionForm] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] :
    Fact PotentialFrameParallelComplexStructure := ⟨potentialFrameParallelComplexStructure⟩

end MonopoleEquations
