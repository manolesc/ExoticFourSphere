import MonopoleEquations.ThickenedFiniteIndexSystems.SliceChartLift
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
variable {𝒢 : ParametrizedGaugeSystem X Y L L' G} {r : ℕ} {z₀ : ℝ × X} {P : X →L[ℝ] RealCoordinateSpace r} {N : Set (ℝ × X)}
  {ξ : ℝ × X → L} {s : ℝ × X → X} {f : OpenPartialHomeomorph (ℝ × X) (ℝ × Y × L' × RealCoordinateSpace r)}
  {S : Set (ℝ × X)}

theorem exists_isOpen_image_toOrbitSpace_chartLift_eq_inter (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) : ∀ O ⊆ chartParameterDomain f S, IsOpen O → ∃ O', IsOpen O' ∧
    (fun v => 𝒢.toOrbitSpace (v.1, chartLift f v)) '' O = O' ∩ 𝒢.orbitZeroSet := by
  intro O hO hOo
  let a : ℝ × X → ℝ × X := fun z => (z.1, s z)
  let b : ℝ × X → ℝ × RealCoordinateSpace r := fun z => (z.1, P (s z) - P z₀.2)
  have ha : ContinuousOn a N := continuousOn_fst.prodMk H.isLocalSlice.contDiffOn_slicePoint.continuousOn
  have hb : ContinuousOn b N := continuousOn_fst.prodMk
    ((P.continuous.comp_continuousOn H.isLocalSlice.contDiffOn_slicePoint.continuousOn).sub continuousOn_const)
  let N' := (N ∩ a ⁻¹' f.source) ∩ (N ∩ b ⁻¹' O)
  have hN'o : IsOpen N' := (ha.isOpen_inter_preimage H.isLocalSlice.isOpen f.open_source).inter
    (hb.isOpen_inter_preimage H.isLocalSlice.isOpen hOo)
  refine ⟨𝒢.toOrbitSpace '' N', H.isOpenMap_toOrbitSpace _ hN'o, ?_⟩
  ext w; constructor
  · rintro ⟨v, hvO, rfl⟩
    have hvV := hO hvO
    obtain ⟨-, hS, hsrc, -, hδ, hP⟩ := chartLift_spec H hvV
    have hzN := H.regularLocus_subset_slice hS
    have hfix : s (v.1, chartLift f v) = chartLift f v := (H.isLocalSlice.generator_eq_zero_and_eq_of_gaugeFixed _ hzN hδ).2
    refine ⟨⟨(v.1, chartLift f v), ⟨⟨hzN, ?_⟩, ⟨hzN, ?_⟩⟩, rfl⟩, ⟨(v.1, chartLift f v), mem_zeroSet_chartLift H hvV, rfl⟩⟩
    · show (v.1, s (v.1, chartLift f v)) ∈ f.source
      rw [hfix]; exact hsrc
    · show (v.1, P (s (v.1, chartLift f v)) - P z₀.2) ∈ O
      rw [hfix, hP]; exact hvO
  · rintro ⟨⟨z, ⟨⟨hzN, hza⟩, ⟨-, hzb⟩⟩, rfl⟩, ⟨z'', hz''Z, hz''⟩⟩
    obtain ⟨e1, g, hg⟩ := (H.toOrbitSpace_eq_iff _ _).1 hz''
    obtain ⟨hsN, hsδ, hsact⟩ := H.isLocalSlice.slice_decomposition z hzN
    have hFz : 𝒢.fieldEquation z.1 z.2 = 0 := by
      have : 𝒢.fieldEquation z''.1 (𝒢.action z''.1 g z''.2) = 0 := by
        rw [H.isAdmissible.equation_act _ _ g hz''Z.1, hz''Z.2, map_zero]
      rw [hg, e1]; exact this
    have hFs : 𝒢.fieldEquation z.1 (s z) = 0 := by
      have := H.isAdmissible.equation_act z.1 (s z) (𝒢.expMap (ξ z)) (H.isLocalSlice.subset_domain hsN)
      rw [hsact, hFz] at this
      exact (ContinuousLinearEquiv.map_eq_zero_iff _).1 this.symm
    have hfy : f (z.1, s z) = embedTimeAndFiber Y L' (z.1, P (s z) - P z₀.2) := by
      rw [H.chart_eq_chartMap]
      simp only [chartMap, embedTimeAndFiber, Prod.mk.injEq]
      exact ⟨trivial, hFs, by rw [← map_sub]; exact hsδ, trivial⟩
    have hsym : f.symm (embedTimeAndFiber Y L' (z.1, P (s z) - P z₀.2)) = (z.1, s z) := by
      rw [← hfy]; exact f.left_inv hza
    refine ⟨(z.1, P (s z) - P z₀.2), hzb, ?_⟩
    have hψ : chartLift f (z.1, P (s z) - P z₀.2) = s z := by
      simp only [chartLift]; rw [hsym]
    show 𝒢.toOrbitSpace (z.1, chartLift f (z.1, P (s z) - P z₀.2)) = 𝒢.toOrbitSpace z
    rw [hψ]
    exact (H.toOrbitSpace_eq_iff _ _).2 ⟨rfl, _, hsact.symm⟩

theorem fibreFderiv_chartLift_comp_eq (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ chartParameterDomain f S) :
    𝒢.linearizedEquation v.1 (chartLift f v) ∘L fibreFderiv (chartLift f) v = 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 ∘L fibreFderiv (chartLift f) v = 0 ∧
    P ∘L fibreFderiv (chartLift f) v = 1 := by
  have hpair : Continuous (fun u : RealCoordinateSpace r => (v.1, u)) := continuous_const.prodMk continuous_id
  have hgd : DifferentiableAt ℝ (fun u => chartLift f (v.1, u)) v.2 := by
    have h2 : DifferentiableAt ℝ (fun u : RealCoordinateSpace r => (v.1, u)) v.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have h1 : DifferentiableAt ℝ (chartLift f) ((fun u : RealCoordinateSpace r => (v.1, u)) v.2) :=
      (contDiffAt_chartLift H hv).differentiableAt (by simp)
    exact h1.comp v.2 h2
  have hg : HasFDerivAt (fun u => chartLift f (v.1, u)) (fibreFderiv (chartLift f) v) v.2 := hgd.hasFDerivAt
  have hev : ∀ᶠ u in 𝓝 v.2, (v.1, u) ∈ chartParameterDomain f S :=
    hpair.continuousAt.preimage_mem_nhds ((isOpen_chartParameterDomain H).mem_nhds hv)
  obtain ⟨-, hS, -⟩ := chartLift_spec H hv
  have hΩ := mem_domain_of_mem_slice H hS
  refine ⟨?_, ?_, ?_⟩
  · have hFd : DifferentiableAt ℝ (𝒢.fieldEquation v.1) (chartLift f v) :=
      ((hasFDerivAt_fieldEquation_uncurry H.isAdmissible hΩ).comp (chartLift f v)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 (chartLift f v))).differentiableAt
    have h1 : HasFDerivAt (fun u => 𝒢.fieldEquation v.1 (chartLift f (v.1, u)))
        (𝒢.linearizedEquation v.1 (chartLift f v) ∘L fibreFderiv (chartLift f) v) v.2 := hFd.hasFDerivAt.comp v.2 hg
    have h1' : HasFDerivAt (fun u => 𝒢.fieldEquation v.1 (chartLift f (v.1, u))) (0 : RealCoordinateSpace r →L[ℝ] Y) v.2 :=
      (hasFDerivAt_const (0 : Y) v.2).congr_of_eventuallyEq
        (hev.mono fun u hu => (chartLift_spec H hu).2.2.2.1)
    exact h1.unique h1'
  · have h1 : HasFDerivAt (fun u => 𝒢.gaugeFixing z₀.1 z₀.2 (chartLift f (v.1, u)) - 𝒢.gaugeFixing z₀.1 z₀.2 z₀.2)
        (𝒢.gaugeFixing z₀.1 z₀.2 ∘L fibreFderiv (chartLift f) v) v.2 :=
      ((𝒢.gaugeFixing z₀.1 z₀.2).hasFDerivAt.comp v.2 hg).sub_const _
    have h1' : HasFDerivAt (fun u => 𝒢.gaugeFixing z₀.1 z₀.2 (chartLift f (v.1, u)) - 𝒢.gaugeFixing z₀.1 z₀.2 z₀.2)
        (0 : RealCoordinateSpace r →L[ℝ] L') v.2 :=
      (hasFDerivAt_const (0 : L') v.2).congr_of_eventuallyEq
        (hev.mono fun u hu => by
          show _ - _ = (0 : L'); rw [← map_sub]; exact (chartLift_spec H hu).2.2.2.2.1)
    exact h1.unique h1'
  · have h1 : HasFDerivAt (fun u => P (chartLift f (v.1, u)) - P z₀.2) (P ∘L fibreFderiv (chartLift f) v) v.2 :=
      (P.hasFDerivAt.comp v.2 hg).sub_const _
    have h1' : HasFDerivAt (fun u => P (chartLift f (v.1, u)) - P z₀.2) (ContinuousLinearMap.id ℝ _) v.2 :=
      (hasFDerivAt_id v.2).congr_of_eventuallyEq (hev.mono fun u hu => (chartLift_spec H hu).2.2.2.2.2)
    exact h1.unique h1'

theorem isKernelBasisModOrbit_fibreFderiv_chartLift (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ chartParameterDomain f S) :
    𝒢.IsKernelBasisModOrbit v.1 (chartLift f v) (fibreFderiv (chartLift f) v) := by
  obtain ⟨-, hS, -, hF, -, -⟩ := chartLift_spec H hv
  obtain ⟨a1, a2, a3⟩ := fibreFderiv_chartLift_comp_eq H hv
  have hlap := H.isLocalSlice.isInvertible_convexComb_comp_infinitesimalAction _ (H.regularLocus_subset_slice hS) 0 ⟨le_refl 0, zero_le_one⟩
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hlap
  exact injective_coprod_and_range_eq_ker a1 a2 a3 (H.linearizedEquation_comp_infinitesimalAction _ _ (mem_domain_of_mem_slice H hS) hF) hlap (H.eq_zero_of_mem_kernels _ hS)

theorem mem_chartParameterDomain_and_chartLift_eq_basePoint (H : SliceChartHypotheses 𝒢 z₀ P N ξ s f S) : (z₀.1, (0 : RealCoordinateSpace r)) ∈ chartParameterDomain f S ∧
    chartLift f (z₀.1, 0) = z₀.2 := by
  have hfz : f z₀ = embedTimeAndFiber Y L' (z₀.1, (0 : RealCoordinateSpace r)) := by
    rw [H.chart_eq_chartMap]
    exact Prod.ext rfl (Prod.ext H.basePoint_mem_zeroSet.2 (Prod.ext (sub_self _) (sub_self _)))
  have hs : f.symm (embedTimeAndFiber Y L' (z₀.1, (0 : RealCoordinateSpace r))) = z₀ := by rw [← hfz]; exact f.left_inv H.basePoint_mem_chartSource
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hfz]; exact f.map_source H.basePoint_mem_chartSource
  · show f.symm (embedTimeAndFiber Y L' (z₀.1, (0 : RealCoordinateSpace r))) ∈ S
    rw [hs]; exact H.basePoint_mem_regularLocus
  · simp only [chartLift]; rw [hs]

end SliceChartConstruction
end MonopoleEquations
