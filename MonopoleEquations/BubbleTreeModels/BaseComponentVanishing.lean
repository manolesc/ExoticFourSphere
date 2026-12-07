import MonopoleEquations.BubbleTreeModels.BubbleComponentVanishing
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

theorem sum_smul_baseComponent_eq_zero_of_outerCutoff_ne_zero [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hP : P.IsQuaternionicUnitary) (hstar : 𝒜.HasConvexCharts) (hT : T.IsAdmissible 𝒟 ε₀)
    {R : ℝ} (y : Fin T.numVertices → RealFourSpace) (l : Fin T.numVertices → ℝ) (c : Fin k → ℝ) (a : Fin 𝒜.numCharts)
    (h : ∀ φ v, IsSmoothTestFunction φ → ∑ j, c j * T.evalSampleFunctional M C (T.toShape (vertexChart C T) R) some
      (referenceParameters C (T.toShape (vertexChart C T) R) y l) j (LinearCoordinate.chartPairing a φ v) = 0) :
    ∀ x ∈ 𝒜.chartTarget a, C.outerCutoff a x ≠ 0 → ∑ j, c j • (T.baseComponent j).1 a x = 0 := by
  intro x hx hrt
  obtain ⟨hy, -⟩ := chartPoint_mem_and_innerCutoff_pos C a ⟨x, hx⟩
  set Λ := T.localModel M C a none
  have hM := (M T.configuration.time).frame_isSmoothOn a
  have hAsm : ContDiffOn ℝ ∞ Λ.potential (𝒜.chartTarget a) := contDiffOn_coordinatePotential hM (hT.isSolution.isSmoothConfiguration.isConnection.smooth a)
  have pu := (Fact.out : SegmentTransportProperties) r s (𝒜.chartTarget a) Λ.potential hM.isOpen (hstar a) hAsm
  set y0 := chartBasePoint C a
  have hS : ∀ u ∈ 𝒜.chartTarget a, Λ.radialGauge y0 1 u ∈ unitary (GaugeAmbientAlgebra r s) := fun u hu =>
    mul_mem (pu.1 _ hy _ hu).1 (1 : GaugeGroup r s).2
  have hSc : ContinuousOn (fun u => Λ.radialGauge y0 1 u) (𝒜.chartTarget a) :=
    (pu.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hy, hu⟩).mul
      continuousOn_const
  have hχ : ∀ j, ContinuousOn ((T.baseComponent j).1 a) (𝒜.chartTarget a) := fun j => ((hT.component_mem j).1.1.1.1 a).continuousOn
  set ψ : RealFourSpace → V := fun u => ∑ j, c j • (T.baseComponent j).1 a u
  have hψ : ContinuousOn ψ (𝒜.chartTarget a) := continuousOn_finset_sum _ fun j _ => continuousOn_const.smul (hχ j)
  have hact : Continuous P.groupAction := hP.contDiff_groupAction.continuous
  have hA : ContinuousOn (fun z => P.groupAction (star (Λ.radialGauge y0 1 z))) (𝒜.chartTarget a) :=
    hact.comp_continuousOn (continuous_star.comp_continuousOn hSc)
  set F : V → Fin k → RealFourSpace → ℝ := fun v j z => 1 * C.outerCutoff a z * ⟪v, P.groupAction (star (Λ.radialGauge y0 1 z)) ((T.baseComponent j).1 a z)⟫
  have h' : ∀ φ v, IsSmoothTestFunction φ → ∑ j, c j * ∫ z, φ z * F v j z = 0 := fun φ v hφ => h φ v hφ
  have hrtc : Continuous (C.outerCutoff a) := (C.contDiff_innerCutoff_outerCutoff a).2.continuous
  have key := eq_of_integral_mul_inner_eq volume hM.isOpen (c := fun z => 1 * C.outerCutoff a z)
    (F := fun z => P.groupAction (star (Λ.radialGauge y0 1 z)) (ψ z)) (G := fun _ => 0)
    (continuous_const.mul hrtc).continuousOn (hA.clm_apply hψ) continuousOn_const (fun φ v hφ hs => by
      simp only [inner_zero_right, mul_zero, integral_zero]
      rw [← h' φ v hφ]
      have hF : ∀ j, ContinuousOn (F v j) (𝒜.chartTarget a) := fun j =>
        (continuous_const.mul hrtc).continuousOn.mul (continuousOn_const.inner (hA.clm_apply (hχ j)))
      rw [sum_mul_integral_eq_integral_mul_sum volume Finset.univ c hM.isOpen hφ hs hF]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [ψ, F, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
  exact eq_zero_of_groupAction_star_eq_zero hP (hS x hx) (key x hx (by simpa using hrt))

theorem sum_smul_baseComponent_eq_zero [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hP : P.IsQuaternionicUnitary) (hstar : 𝒜.HasConvexCharts) (hT : T.IsAdmissible 𝒟 ε₀)
    {R : ℝ} (y : Fin T.numVertices → RealFourSpace) (l : Fin T.numVertices → ℝ) (c : Fin k → ℝ)
    (h : ∀ a φ v, IsSmoothTestFunction φ → ∑ j, c j * T.evalSampleFunctional M C (T.toShape (vertexChart C T) R) some
      (referenceParameters C (T.toShape (vertexChart C T) R) y l) j (LinearCoordinate.chartPairing a φ v) = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∑ j, c j • (T.baseComponent j).1 a x = 0 := by
  intro a x hx
  obtain ⟨b, hqb, hρ⟩ := C.exists_mem_source_innerCutoff_pos ((𝒜.chart a).symm x)
  have hb : 𝒜.chart b ((𝒜.chart a).symm x) ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hqb
  have h0 := sum_smul_baseComponent_eq_zero_of_outerCutoff_ne_zero M C hP hstar hT y l c b (h b) _ hb (by rw [outerCutoff_eq_one_of_innerCutoff_pos C hρ]; exact one_ne_zero)
  have hsec : (∑ j, c j • (T.baseComponent j).1) ∈ T.bundle.1.negativeActionCocycle.smoothSections :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hT.component_mem j).1.1
  have := hsec.1.2 a b x ⟨hx, hqb⟩
  simp only [Finset.sum_apply, Pi.smul_apply] at this
  rw [this]
  have e : 𝒜.transition a b x = 𝒜.chart b ((𝒜.chart a).symm x) := rfl
  rw [e, h0, map_zero]

end ChartTreeParameters
end MonopoleEquations
