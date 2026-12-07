import MonopoleEquations.BubbleTreeModels.ShellPartitionOfUnity
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SmoothSectionPartitionOfUnity

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)

abbrev chartedSpace : ChartedSpace (ℝ × StandardInnerSpace r) Y where
  atlas := range K.chart
  chartAt y := K.chart (K.chartIndexAt y)
  mem_chart_source y := (K.exists_mem_chart_source y).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem locallyCompactSpace (K : FibredBundleSection r Y) : LocallyCompactSpace Y := by
  let _ := chartedSpace K
  exact ChartedSpace.locallyCompactSpace (ℝ × StandardInnerSpace r) Y

theorem nonempty_shellPartitionOfUnity [T2Space Y] [SecondCountableTopology Y] (hPU : ExistsSmoothPartitionOfUnity) {E : Type}
    [NormedAddCommGroup E] (f : K.chartIndexType → Y → E) (hc : ∀ i, ContinuousOn (f i) (K.chart i).source) :
    Nonempty (ShellPartitionOfUnity K f) := by
  have := locallyCompactSpace K
  let X := CompactExhaustion.choice Y
  have hidx : ∀ y, y ∈ (K.chart (K.chartIndexAt y)).source := fun y => (K.exists_mem_chart_source y).choose_spec
  let O : ℕ → Set Y := fun n => interior (X (n + 1)) \ X.shiftr (n - 1)
  have hOo : ∀ n, IsOpen (O n) := fun n => isOpen_interior.sdiff (X.shiftr.isCompact _).isClosed
  have hO : ∀ n z, z ∈ O n → X.find z ≤ n + 1 ∧ n ≤ X.find z + 1 := by
    intro n z hz
    refine ⟨X.mem_iff_find_le.1 (interior_subset hz.1), ?_⟩
    have h2 := hz.2
    rw [X.shiftr.mem_iff_find_le, X.find_shiftr] at h2
    omega
  let C : ℕ → Set Y := fun n => X n \ interior (X.shiftr n)
  have hCc : ∀ n, IsCompact (C n) := fun n => (X.isCompact n).diff isOpen_interior
  have hCO : ∀ n, C n ⊆ O n := by
    intro n z hz
    refine ⟨X.subset_interior_succ n hz.1, fun h => hz.2 ?_⟩
    rcases n with _ | n
    · rw [X.shiftr.mem_iff_find_le, X.find_shiftr] at h
      omega
    · rw [Nat.add_sub_cancel] at h
      exact X.shiftr.subset_interior_succ n h
  have hmemC : ∀ z, z ∈ C (X.find z) :=
    fun z => ⟨X.mem_find z, fun h => (X.mem_sdiff_shiftr_find z).2 (interior_subset h)⟩
  let Wn : ℕ → Y → Set Y := fun n y => O n ∩ (K.chart (K.chartIndexAt y)).source ∩
    (f (K.chartIndexAt y)) ⁻¹' closedBall (f (K.chartIndexAt y) y) (1 / ((n : ℝ) + 2))
  have hW : ∀ n, ∀ y ∈ C n, Wn n y ∈ 𝓝 y := by
    intro n y hy
    have hsrc : (K.chart (K.chartIndexAt y)).source ∈ 𝓝 y := (K.chart _).open_source.mem_nhds (hidx y)
    refine inter_mem (inter_mem ((hOo n).mem_nhds (hCO n hy)) hsrc) ?_
    exact ((hc _).continuousAt hsrc).preimage_mem_nhds (closedBall_mem_nhds _ (by positivity))
  choose m p χ hP using fun n => hPU r Y K (C n) (Wn n) (hCc n) (hW n)
  have hsuppW : ∀ n a y, χ n a y ≠ 0 → y ∈ Wn n (p n a) :=
    fun n a y h => ((hP n).1 a).2.2.1 (subset_tsupport _ (Function.mem_support.2 h))
  refine ⟨{ numBumps := m, center := p, bump := χ, shellIndex := X.find
            isSmoothFamily_bump := fun n a => ((hP n).1 a).2.2.2.2
            bump_nonneg := fun n a => ((hP n).1 a).2.2.2.1
            tsupport_bump_subset_source := fun n a _ hz => (((hP n).1 a).2.2.1 hz).1.2
            le_shellIndex_succ_of_bump_ne_zero := fun n a y h => (hO n y (hsuppW n a y h).1.1).2
            norm_sub_le_of_bump_ne_zero := ?_
            sum_bump_shellIndex_eq_one := fun y => ((hP (X.find y)).2.2).self_of_nhdsSet y (hmemC y)
            eventually_shellIndex_le_succ := ?_
            exists_isCompact_of_shellIndex_le := fun M => ⟨X M, X.isCompact M, fun y h => X.mem_iff_find_le.2 h⟩ }⟩
  · intro n a y h
    have hy := hsuppW n a y h
    have h1 := hy.2
    simp only [mem_preimage, mem_closedBall, dist_eq_norm] at h1
    refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have := (hO n y hy.1.1).1
    have : ((X.find y : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  · intro y
    have hin : interior (X (X.find y + 1)) ∈ 𝓝 y :=
      isOpen_interior.mem_nhds (X.subset_interior_succ _ (X.mem_find y))
    filter_upwards [hin] with z hz
    exact X.mem_iff_find_le.1 (interior_subset hz)

end SmoothSectionPartitionOfUnity

theorem smooth_approximation_of_sections [Fact ExistsSmoothPartitionOfUnity] : SmoothApproximationOfSections := by
  intro r Y _ _ _ K E _ _ _ R f hs hc
  obtain ⟨Sh⟩ := SmoothSectionPartitionOfUnity.nonempty_shellPartitionOfUnity K (Fact.out : ExistsSmoothPartitionOfUnity) f hc
  exact ⟨Sh.smoothedSection R, fun y => 1 / ((Sh.shellIndex y : ℝ) + 1), Sh.isAssociatedSection_smoothedSection R, Sh.isSmoothFamily_smoothedSection R, Sh.tendsto_inv_shellIndex_cocompact,
    fun i y hy => Sh.norm_smoothedSection_sub_le R hs i y hy⟩

instance instFactSmoothApproximationOfSectionsOfExistsSmoothPartitionOfUnity [Fact ExistsSmoothPartitionOfUnity] : Fact SmoothApproximationOfSections := ⟨smooth_approximation_of_sections⟩

end MonopoleEquations
