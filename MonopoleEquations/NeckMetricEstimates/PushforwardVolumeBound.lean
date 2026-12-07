import MonopoleEquations.NeckMetricEstimates.ComplexStructureSignTransport
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureSignTransport

theorem multiplicityLe_one_of_injOn {Y : Type} {ψ : RealFourSpace → Y} {D : Set RealFourSpace} (hinj : InjOn ψ D) : MultiplicityLe ψ D 1 := by
  intro y
  rw [Nat.cast_one, Set.encard_le_one_iff]
  intro a b ha hb
  exact hinj ha.1 hb.1 ((show ψ a = y from ha.2).trans (show ψ b = y from hb.2).symm)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {Ω : Set X} {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}

theorem map_restrict_le_smul_volume [Fact AreaFormulaInequalities] (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {K : Set RealFourSpace} {C : ℝ}
    (hK : MeasurableSet K) (hKW : K ⊆ W) (hinj : InjOn ψ K) (hC : 0 < C)
    (hvol : ∀ z ∈ K, 1 ≤ C * e.volumeDensity z) :
    Measure.map ψ (volume.restrict K) ≤ ENNReal.ofReal C • M.frameGeometry.frameVolumeMeasure := by
  have hae : AEMeasurable ψ (volume.restrict K) := (hL.continuousOn.mono hKW).aemeasurable hK
  rw [Measure.le_iff]; intro T hT
  rw [Measure.map_apply_of_aemeasurable hae hT, Measure.smul_apply, smul_eq_mul]
  have hlv := ((@Fact.out AreaFormulaInequalities _) M.frameGeometry Ω W ψ e O hL K hK hKW).2 1 (T.indicator 1)
    (measurable_one.indicator hT) (multiplicityLe_one_of_injOn hinj)
  rw [lintegral_indicator_one hT, Nat.cast_one, one_mul] at hlv
  calc volume.restrict K (ψ ⁻¹' T) = ∫⁻ x in K, (ψ ⁻¹' T).indicator 1 x :=
        (lintegral_indicator_one₀ (hae.nullMeasurable hT)).symm
    _ ≤ ∫⁻ x in K, ENNReal.ofReal C * (T.indicator 1 (ψ x) * ENNReal.ofReal (e.volumeDensity x)) := by
        refine setLIntegral_mono' hK fun x hx => ?_
        by_cases h : ψ x ∈ T
        · rw [Set.indicator_of_mem (show x ∈ ψ ⁻¹' T from h), Set.indicator_of_mem h, Pi.one_apply,
            Pi.one_apply, one_mul, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hvol x hx)
        · rw [Set.indicator_of_notMem (show x ∉ ψ ⁻¹' T from h)]; exact bot_le
    _ = ENNReal.ofReal C * ∫⁻ x in K, T.indicator 1 (ψ x) * ENNReal.ofReal (e.volumeDensity x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * M.frameGeometry.frameVolumeMeasure T := by gcongr

theorem aemeasurable_and_map_comp_le_smul_volume [Fact AreaFormulaInequalities] (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {D : Set RealFourSpace} {Z : Type}
    [MeasurableSpace Z] {μ : Measure Z} {c : Z → RealFourSpace} {t : ℝ≥0∞} (hD : MeasurableSet D) (hDW : D ⊆ W)
    (hinj : InjOn ψ D) (hc : AEMeasurable c μ)
    (hwt : Measure.map c μ ≤ t • (volume.restrict D).withDensity fun x => ENNReal.ofReal (e.volumeDensity x)) :
    AEMeasurable (fun p => ψ (c p)) μ ∧ Measure.map (fun p => ψ (c p)) μ ≤ t • M.frameGeometry.frameVolumeMeasure := by
  have haeD : AEMeasurable ψ (volume.restrict D) := (hL.continuousOn.mono hDW).aemeasurable hD
  have hψ : AEMeasurable ψ (Measure.map c μ) :=
    haeD.mono_ac ((Measure.absolutelyContinuous_of_le hwt).trans
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))
  refine ⟨hψ.comp_aemeasurable hc, ?_⟩
  rw [show (fun p => ψ (c p)) = ψ ∘ c from rfl, ← AEMeasurable.map_map_of_aemeasurable hψ hc]
  rw [Measure.le_iff]; intro T hT
  rw [Measure.map_apply_of_aemeasurable hψ hT, Measure.smul_apply, smul_eq_mul]
  refine (Measure.le_iff'.1 hwt _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  gcongr
  have hlv := ((@Fact.out AreaFormulaInequalities _) M.frameGeometry Ω W ψ e O hL D hD hDW).2 1 (T.indicator 1)
    (measurable_one.indicator hT) (multiplicityLe_one_of_injOn hinj)
  rw [lintegral_indicator_one hT, Nat.cast_one, one_mul] at hlv
  refine (le_of_eq ?_).trans hlv
  rw [withDensity_apply' _ _, ← lintegral_indicator₀ (haeD.nullMeasurable hT)]
  refine lintegral_congr fun x => ?_
  by_cases h : ψ x ∈ T
  · rw [Set.indicator_of_mem (show x ∈ ψ ⁻¹' T from h), Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show x ∉ ψ ⁻¹' T from h), Set.indicator_of_notMem h, zero_mul]
end

end ComplexStructureSignTransport
end MonopoleEquations
