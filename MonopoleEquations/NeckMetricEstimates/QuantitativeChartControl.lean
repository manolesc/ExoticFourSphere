import MonopoleEquations.NeckMetricEstimates.StructureEquation
import MonopoleEquations.NeckMetricEstimates.AdmissibleMetricPathCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace JointlySmoothSlice

theorem contMDiff_apply_of_contMDiff_prod {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {g : ℝ → X → ℝ}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => g z.1 z.2) (s : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g s) :=
  h.comp (contMDiff_const.prodMk contMDiff_id)

end JointlySmoothSlice

theorem quantitativeControlOfCharts [Fact ExistsRealisingBundleAndMetrics] [Fact QuantitativeControlOfChartsAtTime] [Fact OrthogonalComplexStructureFacts] : AdmissibleMetricPathRealizable := by
  have hCar := @Fact.out ExistsRealisingBundleAndMetrics _
  have hOne := @Fact.out QuantitativeControlOfChartsAtTime _
  have hL := @Fact.out OrthogonalComplexStructureFacts _
  intro X _ _ _ _ _ _ _ ι F Ω f ρ τ C R η h
  obtain ⟨𝒜, B, M, hr⟩ := hCar F Ω bifundamentalDoubletFirstRep hL.isIneffectiveCentral_representationSpace.1 hL.isIneffectiveCentral_representationSpace.2.1 h.compat
  let S : ℝ → ConformalStructureData B := fun s => ⟨M s, f s, ρ s, τ s⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (Y : Set X) (ζ : X → ℝ) (R' W ε v : ℝ), (0 ≤ R' ∨ Y = univ) →
      0 ≤ W → (IsAdmissibleInCharts F Ω Y s (S s).conformalFactor (S s).cutoff (S s).depth ζ C R' W ε v →
        (S s).QuantitativeControl Ω Y ζ (2 * C ^ 2) R' W ε v) ∧
      (∀ c, F.TotalVolumeGe Ω s c → c ≤ ((S s).metric.frameGeometry.frameVolumeMeasure univ).toReal) := fun s hs Y ζ R' W ε v hR' hW =>
    let k := hOne F Ω Y (S s) s ζ C R' W ε v h.isOpen_domain hr.hasDiagonalTransitions hr.normalizesImagIOn (JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_potential s)
      (JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_cutoff s) (JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_height s) h.one_le_const hR' hW (hr.isLocalIsometry s hs)
    ⟨k.1, k.2.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hC1 := h.one_le_const
  refine ⟨𝒜, B, S, ⟨⟨hr.isSmoothFamily, h.contMDiff_uncurry_potential, h.contMDiff_uncurry_cutoff, h.contMDiff_uncurry_height⟩, hr.hasCocycleDefectIn, h.exists_depth_nonneg,
    fun s => ⟨h.isOpen_domain, hr.hasDiagonalTransitions, hr.normalizesImagIOn, JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_potential s, JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_cutoff s,
      JointlySmoothSlice.contMDiff_apply_of_contMDiff_prod h.contMDiff_uncurry_height s, (h.cutoff_bounds_support_eq_one s).1, (h.cutoff_bounds_support_eq_one s).2.1, (h.cutoff_bounds_support_eq_one s).2.2⟩, ?_, ?_⟩, hr,
    fun s => ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨ζ, W, ε, v, a, b, c, d, e, g⟩ := h.exists_admissible_at_zero
    refine ⟨ζ, W, ε, v, a, b, c, d,
      fun R' => (key 0 h0 univ ζ R' W ε v (Or.inr rfl) a.le).1 (e R'), ?_⟩
    refine le_trans ?_ ((key 0 h0 univ ζ 0 W ε v (Or.inr rfl) a.le).2 _ g)
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  · intro s hs
    obtain ⟨ζ, W, ε, v, a, b, c, d, e⟩ := h.exists_admissible_of_mem_Icc s hs
    exact ⟨ζ, W, ε, v, a, b, c, d, (key s hs _ ζ R W ε v (Or.inl h.radius_nonneg) a.le).1 e⟩

instance instFactAdmissibleMetricPathRealizable [Fact ExistsRealisingBundleAndMetrics] [Fact QuantitativeControlOfChartsAtTime] [Fact OrthogonalComplexStructureFacts] :
    Fact AdmissibleMetricPathRealizable := ⟨quantitativeControlOfCharts⟩

end MonopoleEquations
