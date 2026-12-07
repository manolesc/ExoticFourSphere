import MonopoleEquations.BubblingCompactness.IntegralConcentrationCriterion
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {S : Finset X}
  {a : X → Fin 𝒜.numCharts} {r : X → ℝ} {β : X → X → ℝ}

def remainderAwayFrom (S : Finset X) (β : X → X → ℝ) (φ : X → ℝ) : X → ℝ := fun x => φ x - ∑ p ∈ S, β p x * φ x

def localizedPieceInChart (𝒜 : FiniteAtlas X) (a : X → Fin 𝒜.numCharts) (β : X → X → ℝ) (φ : X → ℝ) (p : X) (y : RealFourSpace) : ℝ :=
  β p ((𝒜.chart (a p)).symm y) * φ ((𝒜.chart (a p)).symm y)

def remainderPieceInChart (𝒜 : FiniteAtlas X) (S : Finset X) (β : X → X → ℝ) (χ : Fin 𝒜.numCharts → X → ℝ) (φ : X → ℝ)
    (b : Fin 𝒜.numCharts) (y : RealFourSpace) : ℝ :=
  χ b ((𝒜.chart b).symm y) * remainderAwayFrom S β φ ((𝒜.chart b).symm y)

theorem exists_nhds_remainderAwayFrom_eq_zero (hB : IsolatingBumpFamily 𝒜 S a r β) (φ : X → ℝ) {q : X} (hq : q ∈ S) :
    ∃ N ∈ 𝓝 q, ∀ x ∈ N, remainderAwayFrom S β φ x = 0 := by
  obtain ⟨N, hN, h⟩ := hB.exists_nhds_eq_one_and_eq_zero q hq
  refine ⟨N, hN, fun x hx => ?_⟩
  simp only [remainderAwayFrom]
  rw [Finset.sum_eq_single q (fun p hp hpq => by rw [(h x hx).2 p hp hpq, zero_mul])
    (fun h' => absurd hq h'), (h x hx).1, one_mul, sub_self]

theorem not_mem_tsupport_remainderAwayFrom (hB : IsolatingBumpFamily 𝒜 S a r β) (φ : X → ℝ) {q : X} (hq : q ∈ S) :
    q ∉ tsupport (remainderAwayFrom S β φ) := by
  obtain ⟨N, hN, h⟩ := exists_nhds_remainderAwayFrom_eq_zero hB φ hq
  rw [notMem_tsupport_iff_eventuallyEq]
  exact Filter.mem_of_superset hN fun x hx => h x hx

theorem continuous_remainderAwayFrom (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ} (hφ : Continuous φ) :
    Continuous (remainderAwayFrom S β φ) :=
  hφ.sub (continuous_finsetSum _ fun p hp => (hB.continuous p hp).mul hφ)

theorem localizedPieceInChart_eq_zero_of_not_mem_closedBall (hB : IsolatingBumpFamily 𝒜 S a r β) (φ : X → ℝ) {p : X} (hp : p ∈ S) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget (a p)) (hxb : x ∉ closedBall (𝒜.chart (a p) p) (r p)) : localizedPieceInChart 𝒜 a β φ p x = 0 := by
  simp only [localizedPieceInChart]
  rw [image_eq_zero_of_notMem_tsupport (f := β p) (x := (𝒜.chart (a p)).symm x), zero_mul]
  intro ht
  apply hxb
  have := (hB.mem_closedBall_of_mem_tsupport p hp _ ht).2
  rwa [(𝒜.chart (a p)).right_inv hx] at this

theorem continuousOn_localizedPieceInChart (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ} (hφ : Continuous φ) {p : X} (hp : p ∈ S) :
    ContinuousOn (localizedPieceInChart 𝒜 a β φ p) (𝒜.chartTarget (a p)) :=
  ((hB.continuous p hp).mul hφ).comp_continuousOn (𝒜.chart (a p)).continuousOn_symm

theorem localizedPieceInChart_center (hB : IsolatingBumpFamily 𝒜 S a r β) (φ : X → ℝ) {p : X} (hp : p ∈ S) :
    localizedPieceInChart 𝒜 a β φ p (𝒜.chart (a p) p) = φ p := by
  simp only [localizedPieceInChart, (𝒜.chart (a p)).left_inv (hB.mem_chart_source p hp), hB.apply_self p hp, one_mul]

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_isCompact_support_remainderPieceInChart (hadm : 𝒜.IsAdmissible) (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ} (hφ : Continuous φ)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) (b : Fin 𝒜.numCharts) :
    ∃ K, IsCompact K ∧ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ b ∧ ContinuousOn (remainderPieceInChart 𝒜 S β χ φ b) K ∧
      ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ b, x ∉ K → remainderPieceInChart 𝒜 S β χ φ b x = 0 := by
  have hcl : IsClosed (tsupport (χ b) ∩ tsupport (remainderAwayFrom S β φ)) :=
    isClosed_tsupport _ |>.inter (isClosed_tsupport _)
  obtain ⟨hK, hKU⟩ := hadm.isCompact_image_chart b _ hcl (inter_subset_left.trans (hχ.tsupport_subset b))
  refine ⟨_, hK, ?_, ?_, ?_⟩
  · rintro y ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hqs : q ∈ (𝒜.chart b).source := hχ.tsupport_subset b hq1
    refine ⟨(𝒜.chart b).map_source hqs, ?_⟩
    rw [mem_preimage, (𝒜.chart b).left_inv hqs]
    exact fun hqS => not_mem_tsupport_remainderAwayFrom hB φ (Finset.mem_coe.mp hqS) hq2
  · refine ContinuousOn.mono ?_ hKU
    exact (((hχ.contMDiff b).continuous).mul (continuous_remainderAwayFrom hB hφ)).comp_continuousOn
      (𝒜.chart b).continuousOn_symm
  · intro x hx hxK
    by_contra hne
    apply hxK
    simp only [remainderPieceInChart] at hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    refine ⟨(𝒜.chart b).symm x, ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, ?_⟩
    exact (𝒜.chart b).right_inv hx.1

end PointMassDecomposition
end MonopoleEquations
