import MonopoleEquations.BubbleTreeModels.EnergyMeasureConvergence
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

theorem tendsto_energyFunctional_rescaled_root [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [l.NeBot] (hv : P.IsQuaternionicUnitary)
    (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) (ξ : ι → BubbleParameters r s)
    (ξ₀ : BubbleParameters r s) (φ : RealFourSpace → ℝ) (hφ : IsContinuousTestFunction φ) (hρ : ∀ᶠ n in l, C.innerCutoff a (ξ n).1 ≠ 0) (h0 : 0 < ξ₀.2.1)
    (hξ : Tendsto (fun n => ((ξ n).1, (ξ n).2.1)) l (𝓝 (ξ₀.1, ξ₀.2.1))) :
    Tendsto (fun n => let Λ := (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none
      Λ.energyFunctional fun u => φ (Λ.rescaledCoord (ξ n).1 (ξ n).2.1 u)) l
      (𝓝 (let Λ := T.localModel 𝒟.metric C a none; Λ.energyFunctional fun u => φ (Λ.rescaledCoord ξ₀.1 ξ₀.2.1 u))) := by
  classical
  have hA : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hy : Tendsto (fun n => (ξ n).1) l (𝓝 ξ₀.1) := (continuous_fst.tendsto (ξ₀.1, ξ₀.2.1)).comp hξ
  have hμ : Tendsto (fun n => (ξ n).2.1) l (𝓝 ξ₀.2.1) := (continuous_snd.tendsto (ξ₀.1, ξ₀.2.1)).comp hξ
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (H.tendsto_changeCharts a).tendsto_base.tendsto_time
  have hy0 : ξ₀.1 ∈ tsupport (C.innerCutoff a) := mem_closure_of_tendsto hy (hρ.mono fun n hn => hn)
  have hy0U : ξ₀.1 ∈ 𝒜.chartTarget a := mem_chartTarget_of_mem_tsupport_innerCutoff a hy0
  have hE := tendsto_metric_frame_apply (𝒟 := 𝒟) ht hy hy0U
  have hEi := tendsto_inverse_of_isInvertible hE (metric_frame_isInvertible T.configuration.time hy0U)
  set f : ι → RealFourSpace → ℝ := fun n u => φ ((ξ n).2.1⁻¹ • ((𝒟.metric (z n).time).frame a (ξ n).1).inverse (u - (ξ n).1))
    with hf
  set f0 : RealFourSpace → ℝ := fun u => φ (ξ₀.2.1⁻¹ • ((𝒟.metric T.configuration.time).frame a ξ₀.1).inverse (u - ξ₀.1)) with hf0
  have hf0c : Continuous f0 := hφ.1.comp (by fun_prop)
  have hcc : ∀ x, Tendsto (fun q : ι × RealFourSpace => f q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (f0 x)) := fun x =>
    (hφ.1.tendsto _).comp (((hμ.inv₀ h0.ne').comp tendsto_fst).smul
      (tendsto_apply_of_tendsto (hEi.comp tendsto_fst) (tendsto_snd.sub (hy.comp tendsto_fst))))
  have hU := forall_eventually_abs_sub_le_of_tendsto_prod (K := tsupport (C.outerCutoff a)) (C.hasCompactSupport_outerCutoff a).1 hf0c (fun x _ => hcc x)
  have hU' : ∀ ε > 0, ∀ᶠ n in l, ∀ u, |f n u * C.outerCutoff a u - f0 u * C.outerCutoff a u| ≤ ε * C.outerCutoff a u := by
    intro ε hε
    filter_upwards [hU ε hε] with n hn u
    by_cases hu : u ∈ tsupport (C.outerCutoff a)
    · rw [← sub_mul, abs_mul, abs_of_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1]
      exact mul_le_mul_of_nonneg_right (hn u hu) (C.cutoffs_nonneg_le_one a u).2.2.1
    · rw [image_eq_zero_of_notMem_tsupport hu]; simp
  have hpot : ∀ᶠ n in l, (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).IsConnection (z n).configuration.potential :=
    H.eventually_trivialTree_isAdmissible.mono fun n hn => hn.isSolution.isSmoothConfiguration.isConnection
  have hcont : ∀ᶠ n in l, ContinuousOn (fun u => antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u *
      ((𝒟.metric (z n).time).frame a).volumeDensity u) (𝒜.chartTarget a) := hpot.mono fun n hn =>
    (continuousOn_antiSelfDualEnergyDensity hv _ hn a).mul (continuousOn_volumeDensity ((𝒟.metric (z n).time).frame_isSmoothOn a))
  have hrtc : Continuous (C.outerCutoff a) := (C.contDiff_innerCutoff_outerCutoff a).2.continuous
  have hsub : tsupport (C.outerCutoff a) ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2
  have hI : ∀ {f' : RealFourSpace → ℝ}, Continuous f' → ∀ᶠ n in l, Integrable (fun u => f' u * C.outerCutoff a u *
      (antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u * ((𝒟.metric (z n).time).frame a).volumeDensity u)) := fun hf' =>
    hcont.mono fun n hn => integrable_mul_mul_of_tsupport_subset (hA.isOpen_chartTarget a) hf' hrtc (C.hasCompactSupport_outerCutoff a).1 hsub hn
  have hfn : ∀ n, Continuous (f n) := fun n => hφ.1.comp (by fun_prop)
  have hΨ : tsupport (fun u => f0 u * C.outerCutoff a u) ⊆ 𝒜.chartTarget a :=
    (tsupport_mul_subset_right).trans hsub
  have main := tendsto_integral_mul_of_uniform_approx (Θ := fun n u => f n u * C.outerCutoff a u)
    (F := fun n u => antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u * ((𝒟.metric (z n).time).frame a).volumeDensity u)
    (ψ := fun u => f0 u * C.outerCutoff a u) (β := C.outerCutoff a)
    (Eventually.of_forall fun n u => mul_nonneg (antiSelfDualEnergyDensity_nonneg _ _ _) (volumeDensity_nonneg _ _)) hU'
    (hcont.mono fun n hn => integrable_mul_mul_of_tsupport_subset (hA.isOpen_chartTarget a) (hfn n) hrtc (C.hasCompactSupport_outerCutoff a).1 hsub hn)
    (hI hf0c) (by simpa using hI (f' := fun _ => (1 : ℝ)) continuous_const)
    (tendsto_integral_antiSelfDualEnergyDensity_chart hv H a (hf0c.mul hrtc) (C.hasCompactSupport_outerCutoff a).1.mul_left hΨ)
    (tendsto_integral_antiSelfDualEnergyDensity_chart hv H a hrtc (C.hasCompactSupport_outerCutoff a).1 hsub)
  have hL : ∀ n, (let Λ := (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none
      Λ.energyFunctional fun u => φ (Λ.rescaledCoord (ξ n).1 (ξ n).2.1 u)) = ∫ u, f n u * C.outerCutoff a u *
        (antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u * ((𝒟.metric (z n).time).frame a).volumeDensity u) := by
    intro n
    simp only [BubbleTree.localModel, ChartPotentialData.rescaledCoord, BubbleTree.ofStabilizedConfiguration]
    rw [Finset.sum_eq_zero fun x _ => Fin.elim0 x, add_zero]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [hf]
    ring
  have hR : (let Λ := T.localModel 𝒟.metric C a none; Λ.energyFunctional fun u => φ (Λ.rescaledCoord ξ₀.1 ξ₀.2.1 u)) =
      (∫ u, f0 u * C.outerCutoff a u * (antiSelfDualEnergyDensity ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a) u * ((𝒟.metric T.configuration.time).frame a).volumeDensity u)) +
        ∑ c, if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then
          T.descendantEnergy c * (f0 (𝒜.chart a (T.basePoint c)) * C.outerCutoff a (𝒜.chart a (T.basePoint c))) else 0 := by
    simp only [BubbleTree.localModel, ChartPotentialData.rescaledCoord]
    congr 1
    · apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      simp only [hf0]
      ring
    · refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · simp only [hf0]; ring
      · rfl
  rw [hR]
  exact main.congr fun n => (hL n).symm

end EnergyMeasureConvergence
end MonopoleEquations
