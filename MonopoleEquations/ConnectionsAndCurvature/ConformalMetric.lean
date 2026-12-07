import MonopoleEquations.ConnectionsAndCurvature.WithDensityIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ConformalMetric
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def conformalMetric (hC : MetricConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : X → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ p, 0 < φ p) : CompatibleMetric B where
  frame a := (M.frame a).conformalRescale (𝒜.localize φ a)
  frame_isSmoothOn a := hC.isSmoothOn_conformalRescale (M.frame_isSmoothOn a) (hA.isSmooth_localize hφ a) fun _ _ => hpos _
  isTransition a b := isTransition_conformalRescale (M.isTransition a b) ((hC.isSmoothOn_conformalRescale (M.frame_isSmoothOn a) (hA.isSmooth_localize hφ a) fun _ _ => hpos _).mono
      (hA.isOpen_overlap a b) (hA.overlap_subset a b))
    (hC.isSmoothOn_conformalRescale (M.frame_isSmoothOn b) (hA.isSmooth_localize hφ b) fun _ _ => hpos _)
    fun x hx => hA.isCompatible_localize φ a b x hx

variable [MeasurableSpace X] [BorelSpace X]

theorem conformalMetric_volume (hC : MetricConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : X → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ p, 0 < φ p) :
    (conformalMetric hC hA M φ hφ hpos).frameGeometry.frameVolumeMeasure =
      M.frameGeometry.frameVolumeMeasure.withDensity fun p => ENNReal.ofReal ((φ p ^ 4)⁻¹) := by
  have hh : Measurable fun p => ENNReal.ofReal ((φ p ^ 4)⁻¹) :=
    ((hφ.continuous.measurable.pow_const 4).inv).ennreal_ofReal
  unfold OrthonormalFrameMetric.frameVolumeMeasure
  rw [withDensity_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsub : volume.restrict (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' 𝒜.disjointPiece a) ≤ volume.restrict (𝒜.chartTarget a) :=
    Measure.restrict_mono Set.inter_subset_left le_rfl
  have hg : AEMeasurable (𝒜.chart a).symm
      (volume.restrict (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' 𝒜.disjointPiece a)) :=
    ((𝒜.chart a).continuousOn_symm.aemeasurable (hA.isOpen_chartTarget a).measurableSet).mono_measure hsub
  have hv : AEMeasurable (fun x => ENNReal.ofReal ((M.frameGeometry.frame a).volumeDensity x))
      (volume.restrict (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' 𝒜.disjointPiece a)) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn (M.frameGeometry.frame_isSmoothOn a).contDiffOn_volumeDensity.continuousOn).aemeasurable
      (hA.isOpen_chartTarget a).measurableSet).mono_measure hsub
  rw [← map_withDensity_comp (hg.mono_ac (withDensity_absolutelyContinuous _ _)) hh,
    ← withDensity_mul₀ hv (hh.comp_aemeasurable hg)]
  congr 2
  funext x
  show ENNReal.ofReal (((M.frame a).conformalRescale (𝒜.localize φ a)).volumeDensity x) = _
  rw [hC.volumeDensity_conformalRescale, ENNReal.ofReal_mul (by have := hpos ((𝒜.chart a).symm x); positivity), mul_comm]
  rfl

theorem integral_conformalMetric_volume (hC : MetricConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : X → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ p, 0 < φ p) (f : X → ℝ) :
    ∫ p, f p ∂(conformalMetric hC hA M φ hφ hpos).frameGeometry.frameVolumeMeasure = ∫ p, f p * (φ p ^ 4)⁻¹ ∂M.frameGeometry.frameVolumeMeasure := by
  rw [conformalMetric_volume]
  have hm : Measurable fun p => Real.toNNReal ((φ p ^ 4)⁻¹) :=
    ((hφ.continuous.measurable.pow_const 4).inv).real_toNNReal
  rw [show (fun p => ENNReal.ofReal ((φ p ^ 4)⁻¹)) =
    fun p => ((Real.toNNReal ((φ p ^ 4)⁻¹) : ℝ≥0) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hm]
  congr 1
  funext p
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by have := hpos p; positivity), smul_eq_mul, mul_comm]

theorem isConnection_iff_conformalMetric (hC : MetricConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : X → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ p, 0 < φ p) (A : Fin 𝒜.numCharts → GaugePotential r s) :
    M.IsConnection A ↔ (conformalMetric hC hA M φ hφ hpos).IsConnection fun a y => 𝒜.localize φ a y • A a y := by
  have key : ∀ a b, ∀ x ∈ 𝒜.overlap a b, transitionPotential ((conformalMetric hC hA M φ hφ hpos).frame a) (𝒜.transition a b) (B.liftedTransition a b)
      (fun y => 𝒜.localize φ b y • A b y) x = 𝒜.localize φ a x • transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (A b) x :=
    fun a b x hx => transitionPotential_conformalRescale hC _ _ _ _ _ _ x (hA.isCompatible_localize φ a b x hx)
  constructor
  · intro h
    refine ⟨fun a => (hA.isSmooth_localize hφ a).smul (h.smooth a), fun a b x hx => ?_⟩
    rw [key a b x hx, h.eq_transitionPotential a b x hx]
  · intro h
    refine ⟨fun a => ?_, fun a b x hx => ?_⟩
    · refine (((hA.isSmooth_localize hφ a).inv fun x _ => (hpos _).ne').smul (h.smooth a)).congr
        fun x _ => ?_
      show A a x = (φ ((𝒜.chart a).symm x))⁻¹ • (φ ((𝒜.chart a).symm x) • A a x)
      rw [smul_smul, inv_mul_cancel₀ (hpos ((𝒜.chart a).symm x)).ne', one_smul]
    · have := h.eq_transitionPotential a b x hx
      rw [key a b x hx] at this
      exact smul_right_injective _ (hpos ((𝒜.chart a).symm x)).ne' this

theorem topologicalCharge_conformalMetric (hC : MetricConformalChange) (hG : GaugeConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : X → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ p, 0 < φ p) (A : Fin 𝒜.numCharts → GaugePotential r s)
    (hP : M.IsConnection A) (f : GaugeFactor r s) :
    (conformalMetric hC hA M φ hφ hpos).topologicalCharge f (fun a y => 𝒜.localize φ a y • A a y) = M.topologicalCharge f A := by
  unfold CompatibleMetric.topologicalCharge OrthonormalFrameMetric.integral
  rw [integral_conformalMetric_volume]
  congr 2
  funext p
  have hp := hA.mem_chart_chartIndex_source p
  have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart (𝒜.chartIndex p)).map_source hp
  have hl : 𝒜.localize φ (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = φ p := by
    simp only [FiniteAtlas.localize, Function.comp, (𝒜.chart (𝒜.chartIndex p)).left_inv hp]
  unfold FiniteAtlas.globalize
  show topologicalChargeDensity f (fieldStrength ((M.frame (𝒜.chartIndex p)).conformalRescale (𝒜.localize φ (𝒜.chartIndex p)))
    (fun y => 𝒜.localize φ (𝒜.chartIndex p) y • A (𝒜.chartIndex p) y) (𝒜.chart (𝒜.chartIndex p) p)) * (φ p ^ 4)⁻¹ = _
  rw [hG.fieldStrength_conformalRescale (M.frame_isSmoothOn _) (hA.isSmooth_localize hφ _) (fun _ _ => hpos _) _ hx
    ((M.frame_isSmoothOn _).differentiableAt (hP.smooth _) hx), topologicalChargeDensity_smul, hl]
  have := (hpos p).ne'
  field_simp

theorem isSmoothFamily_conformalMetric (hC : MetricConformalChange) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (φ : ℝ × X → ℝ)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ z, 0 < φ z) :
    CompatibleMetric.IsSmoothFamily fun τ => conformalMetric hC hA M (fun p => φ (τ, p))
      (hφ.comp (contMDiff_const.prodMk contMDiff_id)) fun _ => hpos _ := by
  intro a
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => φ (z.1, (𝒜.chart a).symm z.2)) (Set.univ ×ˢ 𝒜.chartTarget a) := by
    have h1 := (hφ.contMDiffOn (s := Set.univ)).comp (contMDiffOn_fst.prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)).comp
        (contMDiffOn_snd (s := Set.univ ×ˢ 𝒜.chartTarget a)) fun z hz => hz.2))
      (fun _ _ => Set.mem_univ _)
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1
  exact h2.smul ((M.frame_isSmoothOn a).contDiffOn.comp contDiffOn_snd fun z hz => hz.2)

end ConformalMetric

theorem existsConformalCompatibleMetric [Fact AtlasPropertiesHold] [Fact MetricConformalChange] [Fact GaugeConformalChange] : ExistsConformalCompatibleMetric := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M _
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hC : MetricConformalChange := Fact.out (p := MetricConformalChange)
  have hG : GaugeConformalChange := Fact.out (p := GaugeConformalChange)
  refine ⟨fun φ hφ hpos => ⟨ConformalMetric.conformalMetric hC hA M φ hφ hpos, fun a => rfl,
    ConformalMetric.integral_conformalMetric_volume hC hA M φ hφ hpos, ConformalMetric.isConnection_iff_conformalMetric hC hA M φ hφ hpos,
    fun A hP f => ConformalMetric.topologicalCharge_conformalMetric hC hG hA M φ hφ hpos A hP f⟩, fun φ hφ hpos => ?_⟩
  exact ⟨fun τ => ConformalMetric.conformalMetric hC hA M (fun p => φ (τ, p))
      (hφ.comp (contMDiff_const.prodMk contMDiff_id)) fun p => hpos _,
    ConformalMetric.isSmoothFamily_conformalMetric hC hA M φ hφ hpos, fun τ a => rfl⟩

instance instFactExistsConformalCompatibleMetric [Fact AtlasPropertiesHold] [Fact MetricConformalChange]
    [Fact GaugeConformalChange] : Fact ExistsConformalCompatibleMetric := ⟨existsConformalCompatibleMetric⟩

end MonopoleEquations
