import MonopoleEquations.LinearizationLimits.SectionLimitLocalGauges
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionLimitModGauge

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem transition_mem_chartTargetOver {Ω : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b a) (hΩ : (𝒜.chart b).symm x ∈ Ω) :
    𝒜.transition b a x ∈ 𝒜.chartTargetOver Ω a ∧ (𝒜.chart a).symm (𝒜.transition b a x) = (𝒜.chart b).symm x := by
  have hp : (𝒜.chart b).symm x ∈ (𝒜.chart a).source := hx.2
  have e : (𝒜.chart a).symm (𝒜.transition b a x) = (𝒜.chart b).symm x := (𝒜.chart a).left_inv hp
  refine ⟨⟨(𝒜.chart a).map_source hp, ?_⟩, e⟩
  show (𝒜.chart a).symm (𝒜.transition b a x) ∈ Ω
  rw [e]; exact hΩ

theorem extendByZero_eq_zero (κ : TransitionCocycle 𝒜 W) (a b : Fin 𝒜.numCharts) (F : RealFourSpace → W) (x : RealFourSpace)
    (h : x ∈ 𝒜.overlap b a → F (𝒜.transition b a x) = 0) : κ.extendByZero a F b x = 0 := by
  unfold TransitionCocycle.extendByZero
  split_ifs with hx
  · rw [h hx, map_zero]
  · rfl

theorem extendByZero_of_mem_overlap (κ : TransitionCocycle 𝒜 W) (a b : Fin 𝒜.numCharts) (F : RealFourSpace → W) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b a) :
    κ.extendByZero a F b x = κ b a x (F (𝒜.transition b a x)) := by
  unfold TransitionCocycle.extendByZero; rw [if_pos hx]

theorem tsupport_subset_of_eq_zero {F : RealFourSpace → W} {K : Set RealFourSpace} (hK : IsClosed K) (h : ∀ y, y ∉ K → F y = 0) :
    tsupport F ⊆ K :=
  closure_minimal (fun y hy => by_contra fun hyK => hy (h y hyK)) hK

def cutoffSqSmul (χ : 𝒜.LocalFamily ℝ) (σ : 𝒜.LocalFamily W) (a : Fin 𝒜.numCharts) : RealFourSpace → W := fun y => (χ a y) ^ 2 • σ a y

theorem contDiff_cutoffSqSmul {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ) {σ : 𝒜.LocalFamily W} (a : Fin 𝒜.numCharts) (hU : IsOpen (𝒜.chartTarget a))
    (hσ : ContDiffOn ℝ ∞ (σ a) (𝒜.chartTarget a)) : ContDiff ℝ ∞ (cutoffSqSmul χ σ a) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ 𝒜.chartTarget a
  · exact (((hχ.contDiff a).contDiffAt).pow 2).smul (hσ.contDiffAt (hU.mem_nhds hy))
  · have hy' : y ∉ tsupport (χ a) := fun h => hy (hχ.tsupport_subset a h)
    have e : χ a =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    refine contDiffAt_const (c := (0 : W)).congr_of_eventuallyEq ?_
    filter_upwards [e] with z hz
    simp [cutoffSqSmul, hz]

def inverseGaugeTransport {r s : ℕ} (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) (g : RealFourSpace → GaugeAmbientAlgebra r s) (f : RealFourSpace → W) : RealFourSpace → W :=
  fun y => ρ (1, 1, star (g y)) (f y)

theorem inverseGaugeTransport_eq_zero {r s : ℕ} (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) (g : RealFourSpace → GaugeAmbientAlgebra r s) (f : RealFourSpace → W) {y : RealFourSpace}
    (hy : f y = 0) : inverseGaugeTransport ρ g f y = 0 := by
  simp [inverseGaugeTransport, hy]

theorem contDiff_inverseGaugeTransport {r s : ℕ} {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hρ : ContDiff ℝ ∞ ρ) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    {O : Set RealFourSpace} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    (hfO : tsupport f ⊆ O) : ContDiff ℝ ∞ (inverseGaugeTransport ρ g f) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ O
  · have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (hO.mem_nhds hy)
    have h1 : ContDiffAt ℝ ∞ (fun y => ((1, 1, star (g y)) : SpinGaugeMonoid r s)) y :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiff_star.contDiffAt.comp y hgy))
    exact (hρ.contDiffAt.comp y h1).clm_apply hf.contDiffAt
  · have hy' : y ∉ tsupport f := fun h => hy (hfO h)
    have e : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    refine contDiffAt_const (c := (0 : W)).congr_of_eventuallyEq ?_
    filter_upwards [e] with z hz
    exact inverseGaugeTransport_eq_zero ρ g f hz

end SectionLimitModGauge
end MonopoleEquations
