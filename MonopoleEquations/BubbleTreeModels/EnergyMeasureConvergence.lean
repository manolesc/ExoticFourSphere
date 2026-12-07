import MonopoleEquations.BubbleTreeModels.AtomEnergyRootChildren
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {C : ChartCutoffs 𝒜}

theorem tendsto_inverse_of_isInvertible {κ : Type} {l' : Filter κ} {F : κ → RealFourSpace →L[ℝ] RealFourSpace} {F0 : RealFourSpace →L[ℝ] RealFourSpace}
    (hF : Tendsto F l' (𝓝 F0)) (h0 : F0.IsInvertible) :
    Tendsto (fun n => (F n).inverse) l' (𝓝 F0.inverse) := by
  obtain ⟨e, rfl⟩ := h0
  have hu : IsUnit (e : RealFourSpace →L[ℝ] RealFourSpace) := ⟨(ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace).symm e, rfl⟩
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at hc
  exact hc.tendsto.comp hF

theorem tendsto_apply_of_tendsto {κ : Type} {l' : Filter κ} {F : κ → RealFourSpace →L[ℝ] RealFourSpace} {F0 : RealFourSpace →L[ℝ] RealFourSpace} {v : κ → RealFourSpace}
    {w : RealFourSpace} (hF : Tendsto F l' (𝓝 F0)) (hv : Tendsto v l' (𝓝 w)) :
    Tendsto (fun n => F n (v n)) l' (𝓝 (F0 w)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (F0, w)).comp (hF.prodMk_nhds hv)

theorem det_ne_zero_of_isInvertible {F : RealFourSpace →L[ℝ] RealFourSpace} (h : F.IsInvertible) : F.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

theorem metric_frame_isInvertible [Fact AtlasPropertiesHold] {a : Fin 𝒜.numCharts} (t : ℝ) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    ((𝒟.metric t).frame a x).IsInvertible := ((𝒟.metric t).frame_isSmoothOn a).isInvertible x hx

theorem tendsto_metric_frame_apply {κ : Type} {l' : Filter κ} {a : Fin 𝒜.numCharts} {tt : κ → ℝ} {t0 : ℝ} {xx : κ → RealFourSpace} {x0 : RealFourSpace}
    (ht : Tendsto tt l' (𝓝 t0)) (hx : Tendsto xx l' (𝓝 x0)) (hx0 : x0 ∈ 𝒜.chartTarget a) :
    Tendsto (fun n => (𝒟.metric (tt n)).frame a (xx n)) l' (𝓝 ((𝒟.metric t0).frame a x0)) := by
  have hc : ContinuousAt (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (t0, x0) :=
    ((𝒟.isSmoothFamily_metric a).continuousOn).continuousAt
      ((isOpen_univ.prod (𝒜.chart a).open_target).mem_nhds ⟨mem_univ _, hx0⟩)
  exact hc.tendsto.comp (ht.prodMk_nhds hx)

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have h1 : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  exact (h1.abs).inv₀ fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem antiSelfDualEnergyDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A x := sq_nonneg _

theorem continuousOn_antiSelfDualEnergyDensity [Fact HasSmoothOperations] (hv : P.IsQuaternionicUnitary) {B' : LiftedPrincipalBundle P 𝒜} (M' : CompatibleMetric B') {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M'.IsConnection A) (a : Fin 𝒜.numCharts) : ContinuousOn (antiSelfDualEnergyDensity (M'.frame a) (A a)) (𝒜.chartTarget a) := by
  have hM := (‹Fact HasSmoothOperations›).out M' (fun _ => 1) hv
  have h := continuousOn_finsetSum Finset.univ fun f _ => (hM.isContinuous_factorNormSq_of_antiSelfDual (hM.isSmoothSection_antiSelfDualFieldStrength hA) f).2 a
  refine h.congr fun x _ => ?_
  simp only [antiSelfDualEnergyDensity]
  rw [← sum_factorNormSq]

theorem integrable_mul_mul_of_tsupport_subset {f rt h : RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hf : Continuous f) (hrt : Continuous rt)
    (hrc : HasCompactSupport rt) (hs : tsupport rt ⊆ U) (hh : ContinuousOn h U) :
    Integrable (fun u => f u * rt u * h u) := by
  have hc : Continuous (fun u => f u * rt u * h u) := by
    have := hf.mul (continuous_mul_of_tsupport_subset hU hrt hs hh)
    refine this.congr fun u => ?_
    simp only [Pi.mul_apply]; ring
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hrc fun u hu => ?_)
  rw [image_eq_zero_of_notMem_tsupport hu]; ring

theorem eventually_outerCutoff_eq_one (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ tsupport (C.innerCutoff a)) : ∀ᶠ u in 𝓝 x, C.outerCutoff a u = 1 :=
  eventually_nhdsSet_iff_forall.1 (C.outerCutoff_eventually_eq_one a) x hx

theorem mem_chartTarget_of_mem_tsupport_innerCutoff (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ tsupport (C.innerCutoff a)) : x ∈ 𝒜.chartTarget a := by
  refine (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ ?_)
  rw [Function.mem_support, (eventually_outerCutoff_eq_one a hx).self_of_nhds]; norm_num

end EnergyMeasureConvergence
end MonopoleEquations
