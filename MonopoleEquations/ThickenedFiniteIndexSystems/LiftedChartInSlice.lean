import MonopoleEquations.ThickenedFiniteIndexSystems.DeformationOperatorIndex
import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeFixedLiftedChart
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsLiftedChartInSlice [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] : ExistsLiftedChartInSlice := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv n z₀ hz₀ hsurj
  have hQ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv
  have hOT : ∀ t x, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t x = 0 → 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 :=
    fun t x h => (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hv).2.2.2.2 t x h).1
  have hAd := hOT z₀.1 z₀.2 hz₀.1 hz₀.2
  refine ⟨⟨?_, DeformationOperatorIndex.exists_isKernelBasisModOrbit_gaugeFixing_comp_eq_zero 𝒢 hv hz₀.1 hAd hsurj n⟩, ?_⟩
  · rw [DeformationOperatorIndex.index_deformationOperator_eq_finrank_ker 𝒢 hv hz₀.1 hAd hsurj]; exact Int.natCast_nonneg _
  · intro v₀ hb hδv N₀ hN₀
    exact DeformationOperatorIndex.exists_isLiftedChart_gaugeFixing_sub_eq_zero 𝒢 hv ((Fact.out : HasLocalSlices) X Y L L' G 𝒢 hv) hOT hQ.1 hQ.2.2.1
      n z₀ hz₀ hsurj v₀ hb hδv N₀ hN₀

instance instFactExistsLocalChartPair [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] :
    Fact ExistsLiftedChartInSlice := ⟨existsLiftedChartInSlice⟩

end MonopoleEquations
