import MonopoleEquations.ThickenedFiniteIndexSystems.InvariantFunctionDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem TrivialBundleCharts

theorem orbitZeroSetIsFibredBundleSection_holds [Fact BasisSignWellDefined] [Fact HasLiftedCharts] [Fact LiftedChartTransitionsSmooth] [Fact OrbitMapOpenSeparated] : OrbitZeroSetIsFibredBundleSection := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV r R s hr hR hsurj hs hinv
  choose V ψ hch h0 hψ0 hg using fun i : 𝒢.zeroSet => exists_isLiftedChart_orientationSign_eq_one 𝒢 hV hr hR hsurj i.2
  let y₀ : 𝒢.zeroSet → 𝒢.orbitZeroSet := fun i => ⟨𝒢.toOrbitSpace i.1, i.1, i.2, rfl⟩
  have hcov : ∀ y : 𝒢.orbitZeroSet, ∃ i, ∃ v ∈ V i, orbitZeroSetChartMap 𝒢 (ψ i) (y₀ i) v = y := by
    rintro ⟨q, z, hz, rfl⟩
    refine ⟨⟨z, hz⟩, (z.1, 0), h0 _, Subtype.ext ?_⟩
    rw [coe_orbitZeroSetChartMap 𝒢 (hch _) _ (h0 _), hψ0]
  refine ⟨t2Space_orbitZeroSet 𝒢 hV, trivialBundleSection 𝒢 hV hR hsurj s hs hinv V ψ hch hg y₀ hcov, fun _ _ _ => rfl,
    fun z hz => ⟨timeOnQuotient_toOrbitSpace 𝒢 hV z hz, fun _ => descendedFunction_toOrbitSpace 𝒢 hV s hinv z hz, ?_⟩⟩
  exact exists_kernelBasis_sliceDetFDeriv_eq_det 𝒢 hV hR hsurj s hs hinv V ψ hch hg y₀ hcov z hz _
    ((trivialBundleSection 𝒢 hV hR hsurj s hs hinv V ψ hch hg y₀ hcov).exists_mem_chart_source _).choose_spec

instance instFactTrivialFibredBundleSection [Fact BasisSignWellDefined] [Fact HasLiftedCharts]
    [Fact LiftedChartTransitionsSmooth] [Fact OrbitMapOpenSeparated] : Fact OrbitZeroSetIsFibredBundleSection := ⟨orbitZeroSetIsFibredBundleSection_holds⟩

end MonopoleEquations
