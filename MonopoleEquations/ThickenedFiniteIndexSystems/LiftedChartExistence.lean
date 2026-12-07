import MonopoleEquations.ThickenedFiniteIndexSystems.SliceChartLiftImage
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

theorem exists_isLiftedChart (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible)
    (hSE : ∀ z₀ ∈ 𝒢.domain, ∀ N₀ ∈ 𝓝 z₀, ∃ N ξ s, N ⊆ N₀ ∧ 𝒢.IsLocalSlice z₀ N ξ s)
    (hOT : ∀ t x, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t x = 0 → 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0)
    (hπo : IsOpenMap 𝒢.toOrbitSpace)
    (hπe : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2)
    (r : ℕ) (z₀ : ℝ × X) (hz₀ : z₀ ∈ 𝒢.zeroSet) (hsurj : Function.Surjective (𝒢.linearizedEquation z₀.1 z₀.2))
    (v₀ : RealCoordinateSpace r →L[ℝ] X) (hb : 𝒢.IsKernelBasisModOrbit z₀.1 z₀.2 v₀) (hδv : 𝒢.gaugeFixing z₀.1 z₀.2 ∘L v₀ = 0)
    (N₀ : Set (ℝ × X)) (hN₀ : N₀ ∈ 𝓝 z₀) :
    ∃ V ψ, 𝒢.IsLiftedChart V ψ ∧ (z₀.1, 0) ∈ V ∧ ψ (z₀.1, 0) = z₀.2 ∧ fibreFderiv ψ (z₀.1, 0) = v₀ ∧
      ∀ v ∈ V, (v.1, ψ v) ∈ N₀ ∧ Function.Surjective (𝒢.linearizedEquation v.1 (ψ v)) := by
  set D := 𝒢.gaugeFixing z₀.1 z₀.2 with hD
  have hz₀Ω := hz₀.1
  have hlap0 := hv.isInvertible_gaugeFixing_comp_infinitesimalAction z₀.1 z₀.2 hz₀Ω
  have hv₀inj : Function.Injective v₀ := fun a b hab => by
    have := hb.1 (a₁ := (a, 0)) (a₂ := (b, 0)) (by simp [hab])
    exact congrArg Prod.fst this
  obtain ⟨P, hP⟩ := exists_comp_eq_one_of_injective v₀ hv₀inj
  obtain ⟨N, ξ, s, hNN₀, hsl⟩ := hSE z₀ hz₀Ω N₀ hN₀
  have hcd := contDiffOn_chartMap hv D P z₀.2
  have hJ := fderiv_fieldEquation_uncurry_zero_prod hv hz₀Ω
  have hbij := bijective_chartMapLinearization_of_forall (J := fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z₀) (D := D) (P := P)
    (fun h h1 h2 h3 => eq_zero_of_range_coprod_eq_ker hb.2 hδv hlap0 hP h (by rw [← hJ]; exact h1) h2 h3)
    (fun y l p => by
      obtain ⟨h, h1, h2, h3⟩ := exists_eq_and_eq_and_eq_of_range_coprod_eq_ker hsurj hb.2 hδv hlap0 hP y l p
      exact ⟨h, by rw [hJ]; exact h1, h2, h3⟩)
  let e₀ := ContinuousLinearEquiv.ofBijective
    (chartMapLinearization (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z₀) D P)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hd₀ : HasFDerivAt (chartMap 𝒢 D P z₀.2) (e₀ : (ℝ × X) →L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r)) z₀ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]; exact hasFDerivAt_chartMap hv D P z₀.2 hz₀Ω
  let f := (hcd.contDiffAt (hv.isOpen_domain.mem_nhds hz₀Ω)).toOpenPartialHomeomorph
    (chartMap 𝒢 D P z₀.2) hd₀ (by simp)
  let U := 𝒢.domain ∩ fderiv ℝ (chartMap 𝒢 D P z₀.2) ⁻¹'
    range ((↑) : ((ℝ × X) ≃L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r)) → (ℝ × X) →L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r))
  have hUo : IsOpen U := (hcd.continuousOn_fderiv_of_isOpen hv.isOpen_domain (by simp)).isOpen_inter_preimage
    hv.isOpen_domain ContinuousLinearEquiv.isOpen
  have hUp : ∀ z ∈ U, (∃ e : (ℝ × X) ≃L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r),
      HasFDerivAt (chartMap 𝒢 D P z₀.2) (e : (ℝ × X) →L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r)) z) ∧
      Function.Surjective (𝒢.linearizedEquation z.1 z.2) ∧
      ∀ h, 𝒢.linearizedEquation z.1 z.2 h = 0 → D h = 0 → P h = 0 → h = 0 := by
    rintro z ⟨hzΩ, e, he⟩
    have hd := hasFDerivAt_chartMap hv D P z₀.2 hzΩ
    have hfe : (e : (ℝ × X) →L[ℝ] (ℝ × Y × L' × RealCoordinateSpace r)) =
        chartMapLinearization (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z) D P := he.trans hd.fderiv
    have hJz := fderiv_fieldEquation_uncurry_zero_prod hv hzΩ
    have hinj : Function.Injective (chartMapLinearization (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z) D P) := by
      rw [← hfe]; exact e.injective
    have hsur : Function.Surjective (chartMapLinearization (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z) D P) := by
      rw [← hfe]; exact e.surjective
    refine ⟨⟨e, hfe ▸ hd⟩, fun y => ?_, fun h h1 h2 h3 => eq_zero_of_injective_chartMapLinearization hinj h (by rw [hJz]; exact h1) h2 h3⟩
    obtain ⟨h, hh⟩ := exists_eq_of_surjective_chartMapLinearization hsur y
    exact ⟨h, by rw [← hJz]; exact hh⟩
  have hz₀U : z₀ ∈ U := ⟨hz₀Ω, e₀, hd₀.fderiv.symm⟩
  have H : SliceChartHypotheses 𝒢 z₀ P N ξ s f (N ∩ U) :=
    { isAdmissible := hv, isOpenMap_toOrbitSpace := hπo, toOrbitSpace_eq_iff := hπe, linearizedEquation_comp_infinitesimalAction := hOT, isLocalSlice := hsl, chart_eq_chartMap := fun _ => rfl,
      isOpen_regularLocus := hsl.isOpen.inter hUo, regularLocus_subset_slice := inter_subset_left,
      exists_fderivEquiv_of_mem_regularLocus := fun z hz => (hUp z hz.2).1, surjective_linearizedEquation_of_mem := fun z hz => (hUp z hz.2).2.1,
      eq_zero_of_mem_kernels := fun z hz => (hUp z hz.2).2.2, basePoint_mem_regularLocus := ⟨hsl.basepoint_mem, hz₀U⟩,
      basePoint_mem_chartSource := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, basePoint_mem_zeroSet := hz₀ }
  refine ⟨chartParameterDomain f (N ∩ U), chartLift f, ⟨isOpen_chartParameterDomain H, fun v hv => (contDiffAt_chartLift H hv).contDiffWithinAt,
    fun v hv => mem_zeroSet_chartLift H hv, injOn_toOrbitSpace_chartLift H, exists_isOpen_image_toOrbitSpace_chartLift_eq_inter H, fun v hv => isKernelBasisModOrbit_fibreFderiv_chartLift H hv⟩, (mem_chartParameterDomain_and_chartLift_eq_basePoint H).1, (mem_chartParameterDomain_and_chartLift_eq_basePoint H).2,
    ?_, fun v hv => ⟨hNN₀ (H.regularLocus_subset_slice (chartLift_spec H hv).2.1), H.surjective_linearizedEquation_of_mem _ (chartLift_spec H hv).2.1⟩⟩
  obtain ⟨a1, a2, a3⟩ := fibreFderiv_chartLift_comp_eq H (mem_chartParameterDomain_and_chartLift_eq_basePoint H).1
  rw [(mem_chartParameterDomain_and_chartLift_eq_basePoint H).2] at a1
  have hAv : 𝒢.linearizedEquation z₀.1 z₀.2 ∘L v₀ = 0 := ContinuousLinearMap.ext fun a => by
    simpa using apply_left_eq_zero_of_range_coprod_eq_ker hb.2 a
  exact eq_of_comp_eq_zero_of_comp_eq_one a1 a2 a3 hAv hδv hP (H.eq_zero_of_mem_kernels _ H.basePoint_mem_regularLocus)

end SliceChartConstruction

theorem hasLiftedCharts [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] : HasLiftedCharts := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv
  have hQ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv
  exact SliceChartConstruction.exists_isLiftedChart 𝒢 hv ((Fact.out : HasLocalSlices) X Y L L' G 𝒢 hv)
    (fun t x h => (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hv).2.2.2.2 t x h).1) hQ.1 hQ.2.2.1

instance instFactExistsLocalChart [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] :
    Fact HasLiftedCharts := ⟨hasLiftedCharts⟩

end MonopoleEquations
