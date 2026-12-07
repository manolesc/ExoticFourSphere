import MonopoleEquations.ThickenedFiniteIndexSystems.OrbitZeroSetChart
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

section
variable [Fact OrbitMapOpenSeparated]

def timeOnQuotient (hV : 𝒢.IsAdmissible) (y : 𝒢.orbitZeroSet) : ℝ := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.2.2.2.choose y.1

theorem timeOnQuotient_toOrbitSpace (hV : 𝒢.IsAdmissible) (z : ℝ × X) (hz : z ∈ 𝒢.zeroSet) : timeOnQuotient 𝒢 hV ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ = z.1 :=
  ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.2.2.2.choose_spec.2 z

def descendedFunction {r : ℕ} (s : ℝ × X → StandardInnerSpace r) (y : 𝒢.orbitZeroSet) : StandardInnerSpace r := s y.2.choose

theorem descendedFunction_toOrbitSpace (hV : 𝒢.IsAdmissible) {r : ℕ} (s : ℝ × X → StandardInnerSpace r) (hinv : ∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x))
    (z : ℝ × X) (hz : z ∈ 𝒢.zeroSet) : descendedFunction 𝒢 s ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ = s z := by
  have h := (⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ : 𝒢.orbitZeroSet).2.choose_spec
  set z' := (⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ : 𝒢.orbitZeroSet).2.choose
  have hq := (((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.1 z' z).1 h.2
  obtain ⟨ht, g, hg⟩ := hq
  show s z' = s z
  obtain ⟨t, x⟩ := z
  obtain ⟨t', x'⟩ := z'
  simp only at ht hg
  subst ht hg
  exact (hinv _ _ g h.1.1).symm

theorem t2Space_orbitZeroSet (hV : 𝒢.IsAdmissible) : T2Space 𝒢.orbitZeroSet := by
  have h := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.2.1
  have hsub : 𝒢.orbitZeroSet ⊆ 𝒢.toOrbitSpace '' 𝒢.domain := image_mono fun z hz => hz.1
  exact T2Space.of_injective_continuous (Set.inclusion_injective hsub) (continuous_inclusion hsub)

variable (hV : 𝒢.IsAdmissible) {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (hch : 𝒢.IsLiftedChart V ψ) (y₀ : 𝒢.orbitZeroSet)
include hV hch

theorem timeOnQuotient_orbitZeroSetChartMap {v : ℝ × RealCoordinateSpace r} (hv : v ∈ V) : timeOnQuotient 𝒢 hV (orbitZeroSetChartMap 𝒢 ψ y₀ v) = v.1 := by
  rw [orbitZeroSetChartMap_of_mem_zeroSet 𝒢 y₀ (hch.mem_zeroSet v hv), timeOnQuotient_toOrbitSpace 𝒢 hV _ (hch.mem_zeroSet v hv)]

theorem descendedFunction_orbitZeroSetChartMap (s : ℝ × X → StandardInnerSpace r) (hinv : ∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x))
    {v : ℝ × RealCoordinateSpace r} (hv : v ∈ V) : descendedFunction 𝒢 s (orbitZeroSetChartMap 𝒢 ψ y₀ v) = s (v.1, ψ v) := by
  rw [orbitZeroSetChartMap_of_mem_zeroSet 𝒢 y₀ (hch.mem_zeroSet v hv), descendedFunction_toOrbitSpace 𝒢 hV s hinv _ (hch.mem_zeroSet v hv)]

theorem chartPartialHomeomorph_mem_and_left_inv {y : 𝒢.orbitZeroSet} (hy : y ∈ (chartPartialHomeomorph 𝒢 hV hch y₀).source) :
    chartPartialHomeomorph 𝒢 hV hch y₀ y ∈ V ∧ orbitZeroSetChartMap 𝒢 ψ y₀ (chartPartialHomeomorph 𝒢 hV hch y₀ y) = y :=
  ⟨(chartPartialHomeomorph 𝒢 hV hch y₀).map_source hy, (chartPartialHomeomorph 𝒢 hV hch y₀).left_inv hy⟩

theorem chartPartialHomeomorph_orbitZeroSetChartMap {v : ℝ × RealCoordinateSpace r} (hv : v ∈ V) : chartPartialHomeomorph 𝒢 hV hch y₀ (orbitZeroSetChartMap 𝒢 ψ y₀ v) = v :=
  (chartPartialHomeomorph 𝒢 hV hch y₀).right_inv hv

theorem orbitZeroSetChartMap_mem_source_iff {V' : Set (ℝ × RealCoordinateSpace r)} {ψ' : ℝ × RealCoordinateSpace r → X} (hch' : 𝒢.IsLiftedChart V' ψ')
    (y₀' : 𝒢.orbitZeroSet) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ V) :
    orbitZeroSetChartMap 𝒢 ψ y₀ v ∈ (chartPartialHomeomorph 𝒢 hV hch' y₀').source ↔ ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v) := by
  rw [chartPartialHomeomorph_source]
  constructor
  · rintro ⟨v', hv', he⟩
    have := congrArg Subtype.val he
    rw [coe_orbitZeroSetChartMap 𝒢 hch' y₀' hv', coe_orbitZeroSetChartMap 𝒢 hch y₀ hv] at this
    exact ⟨v', hv', this⟩
  · rintro ⟨v', hv', he⟩
    refine ⟨v', hv', Subtype.ext ?_⟩
    rw [coe_orbitZeroSetChartMap 𝒢 hch' y₀' hv', coe_orbitZeroSetChartMap 𝒢 hch y₀ hv, he]

end

end TrivialBundleCharts
end MonopoleEquations
