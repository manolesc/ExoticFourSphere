import MonopoleEquations.ThickenedFiniteIndexSystems.SliceChartMap
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SliceChartConstruction
open ContinuousLinearMap ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G]

structure SliceChartHypotheses (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ} (z₀ : ℝ × X) (P : X →L[ℝ] RealCoordinateSpace r) (N : Set (ℝ × X))
    (ξ : ℝ × X → L) (s : ℝ × X → X) (f : OpenPartialHomeomorph (ℝ × X) (ℝ × Y × L' × RealCoordinateSpace r))
    (S : Set (ℝ × X)) : Prop where
  isAdmissible : 𝒢.IsAdmissible
  isOpenMap_toOrbitSpace : IsOpenMap 𝒢.toOrbitSpace
  toOrbitSpace_eq_iff : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2
  linearizedEquation_comp_infinitesimalAction : ∀ t x, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t x = 0 → 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0
  isLocalSlice : 𝒢.IsLocalSlice z₀ N ξ s
  chart_eq_chartMap : ∀ z, f z = chartMap 𝒢 (𝒢.gaugeFixing z₀.1 z₀.2) P z₀.2 z
  isOpen_regularLocus : IsOpen S
  regularLocus_subset_slice : S ⊆ N
  exists_fderivEquiv_of_mem_regularLocus : ∀ z ∈ S, ∃ e : (ℝ × X) ≃L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r),
    HasFDerivAt (chartMap 𝒢 (𝒢.gaugeFixing z₀.1 z₀.2) P z₀.2) (e : (ℝ × X) →L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r)) z
  surjective_linearizedEquation_of_mem : ∀ z ∈ S, Function.Surjective (𝒢.linearizedEquation z.1 z.2)
  eq_zero_of_mem_kernels : ∀ z ∈ S, ∀ h, 𝒢.linearizedEquation z.1 z.2 h = 0 → 𝒢.gaugeFixing z₀.1 z₀.2 h = 0 → P h = 0 → h = 0
  basePoint_mem_regularLocus : z₀ ∈ S
  basePoint_mem_chartSource : z₀ ∈ f.source
  basePoint_mem_zeroSet : z₀ ∈ 𝒢.zeroSet

def embedTimeAndFiber (Y L' : Type) [Zero Y] [Zero L'] {r : ℕ} (v : ℝ × RealCoordinateSpace r) : ℝ × Y × L' × RealCoordinateSpace r :=
  (v.1, 0, 0, v.2)

def chartParameterDomain {r : ℕ} (f : OpenPartialHomeomorph (ℝ × X) (ℝ × Y × L' × RealCoordinateSpace r)) (S : Set (ℝ × X)) :
    Set (ℝ × RealCoordinateSpace r) := embedTimeAndFiber Y L' ⁻¹' (f.target ∩ f.symm ⁻¹' S)

def chartLift {r : ℕ} (f : OpenPartialHomeomorph (ℝ × X) (ℝ × Y × L' × RealCoordinateSpace r)) (v : ℝ × RealCoordinateSpace r) : X :=
  (f.symm (embedTimeAndFiber Y L' v)).2

variable {𝒢 : ParametrizedGaugeSystem X Y L L' G} {r : ℕ} {z₀ : ℝ × X} {P : X →L[ℝ] RealCoordinateSpace r} {N : Set (ℝ × X)}
  {ξ : ℝ × X → L} {s : ℝ × X → X} {f : OpenPartialHomeomorph (ℝ × X) (ℝ × Y × L' × RealCoordinateSpace r)}
  {S : Set (ℝ × X)}

theorem continuous_embedTimeAndFiber : Continuous (embedTimeAndFiber Y L' (r := r)) :=
  continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd))

theorem contDiff_embedTimeAndFiber : ContDiff ℝ ∞ (embedTimeAndFiber Y L' (r := r)) :=
  contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))

theorem isOpen_chartParameterDomain (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) : IsOpen (chartParameterDomain f S) :=
  (f.continuousOn_symm.isOpen_inter_preimage f.open_target H.isOpen_regularLocus).preimage continuous_embedTimeAndFiber

theorem mem_domain_of_mem_slice (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {z : ℝ × X} (hz : z ∈ S) : z ∈ 𝒢.domain :=
  H.isLocalSlice.subset_domain (H.regularLocus_subset_slice hz)

theorem chartLift_spec (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ chartParameterDomain f S) :
    f.symm (embedTimeAndFiber Y L' v) = (v.1, chartLift f v) ∧ (v.1, chartLift f v) ∈ S ∧ (v.1, chartLift f v) ∈ f.source ∧
    𝒢.fieldEquation v.1 (chartLift f v) = 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (chartLift f v - z₀.2) = 0 ∧ P (chartLift f v) - P z₀.2 = v.2 := by
  have h1 := f.map_target hv.1
  have h2 := f.right_inv hv.1
  rw [H.chart_eq_chartMap] at h2
  simp only [chartMap, embedTimeAndFiber, Prod.mk.injEq] at h2
  obtain ⟨e1, e2, e3, e4⟩ := h2
  have hy : f.symm (embedTimeAndFiber Y L' v) = (v.1, chartLift f v) := Prod.ext e1 rfl
  refine ⟨hy, hy ▸ hv.2, hy ▸ h1, ?_, ?_, e4⟩
  · rw [← e1]; exact e2
  · rw [map_sub]; exact e3

theorem mem_zeroSet_chartLift (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ chartParameterDomain f S) :
    (v.1, chartLift f v) ∈ 𝒢.zeroSet :=
  ⟨mem_domain_of_mem_slice H (chartLift_spec H hv).2.1, (chartLift_spec H hv).2.2.2.1⟩

theorem contDiffAt_chartLift (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ chartParameterDomain f S) :
    ContDiffAt ℝ ∞ (chartLift f) v := by
  obtain ⟨hy, hS, -⟩ := chartLift_spec H hv
  obtain ⟨e, he⟩ := H.exists_fderivEquiv_of_mem_regularLocus _ hS
  have hfc : (f : ℝ × X → ℝ × Y × L' × RealCoordinateSpace r) = chartMap 𝒢 (𝒢.gaugeFixing z₀.1 z₀.2) P z₀.2 := funext H.chart_eq_chartMap
  have hcd := contDiffOn_chartMap H.isAdmissible (𝒢.gaugeFixing z₀.1 z₀.2) P z₀.2
  have h1 : ContDiffAt ℝ ∞ f.symm (embedTimeAndFiber Y L' v) := by
    refine f.contDiffAt_symm hv.1 (f₀' := e) ?_ ?_
    · rw [hfc, hy]; exact he
    · rw [hfc, hy]; exact hcd.contDiffAt (H.isAdmissible.isOpen_domain.mem_nhds (mem_domain_of_mem_slice H hS))
  exact contDiff_snd.contDiffAt.comp v (h1.comp v contDiff_embedTimeAndFiber.contDiffAt)

theorem injOn_toOrbitSpace_chartLift (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) :
    InjOn (fun v => 𝒢.toOrbitSpace (v.1, chartLift f v)) (chartParameterDomain f S) := by
  intro v hv v' hv' he
  obtain ⟨-, hS, -, -, hδ, hP⟩ := chartLift_spec H hv
  obtain ⟨-, hS', -, -, hδ', hP'⟩ := chartLift_spec H hv'
  obtain ⟨e1, g, hg⟩ := (H.toOrbitSpace_eq_iff _ _).1 he
  simp only at e1 hg
  have hN' : (v.1, 𝒢.action v.1 g (chartLift f v)) ∈ N := by
    rw [← hg, ← e1]; exact H.regularLocus_subset_slice hS'
  have htr := H.isLocalSlice.triv_of_gaugeFixed_of_act_gaugeFixed v.1 (chartLift f v) g (H.regularLocus_subset_slice hS) hN' hδ (by rw [← hg]; exact hδ')
  have hx : chartLift f v' = chartLift f v := by rw [hg, htr.1]
  refine Prod.ext e1.symm ?_
  rw [← hP, ← hP', hx]

end SliceChartConstruction
end MonopoleEquations
