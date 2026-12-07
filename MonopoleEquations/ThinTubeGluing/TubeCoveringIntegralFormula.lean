import MonopoleEquations.ThinTubeGluing.CoveringMapLocalMeasure
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem tubeChartIntegralFormula_of_properties [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] : TubeChartIntegralFormula := by
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω L ρ T hdiag u ρ₁ ρ₂ hρ hu
  have hC : CoverCoordinateDeckProperties := Fact.out
  obtain ⟨hs1, -, -, hs4, hs5, -⟩ := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hdiag
  obtain ⟨harea, h00, hsinv, huniq, hcell⟩ := CoveringChangeOfVariables.area_pos_and_deckTransform_fundamentalCell hC L
  have hsm : Measurable threeHalvesRadius := (CoveringChangeOfVariables.continuous_threeHalvesRadius hC).measurable
  set D := L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂} with hDdef
  have hDtube : D ⊆ tube ρ := fun x hx => show threeHalvesRadius x < ρ from lt_trans hx.2.2 hρ
  have hD : MeasurableSet D :=
    hcell.inter ((measurableSet_le measurable_const hsm).inter (measurableSet_lt hsm measurable_const))
  have hinj : InjOn T.coveringMap D := by
    intro x hx y hy hxy
    obtain ⟨a, b, hab⟩ := (T.eq_iff_exists_deckTransform x (hDtube hx) y (hDtube hy)).1 hxy
    obtain ⟨p, -, hp⟩ := huniq x
    have e1 : ((0 : ℤ), (0 : ℤ)) = p := hp (0, 0) (by simpa [h00] using hx.1)
    have e2 : (a, b) = p := hp (a, b) (by simpa [← hab] using hy.1)
    have e3 : (a, b) = ((0 : ℤ), (0 : ℤ)) := e2.trans e1.symm
    simp only [Prod.mk.injEq] at e3
    rw [hab, e3.1, e3.2, h00]
  have hS : {p | ρ₁ ≤ T.radius p ∧ T.radius p < ρ₂} = T.coveringMap '' D := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : p ∈ {p | T.radius p < ρ₂} := h2
      rw [hs4 ρ₂ hρ.le] at h2'
      obtain ⟨x, hx, rfl⟩ := h2'
      obtain ⟨⟨a, b⟩, hab, -⟩ := huniq x
      have hxρ : x ∈ tube ρ := show threeHalvesRadius x < ρ from lt_trans hx hρ
      have hsy : threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x := hsinv a b x
      have hyρ : L.deckTransform a b x ∈ tube ρ := show threeHalvesRadius (L.deckTransform a b x) < ρ by rw [hsy]; exact hxρ
      have hψ : T.coveringMap x = T.coveringMap (L.deckTransform a b x) := (T.eq_iff_exists_deckTransform x hxρ _ hyρ).2 ⟨a, b, rfl⟩
      refine ⟨L.deckTransform a b x, ⟨hab, ?_, ?_⟩, hψ.symm⟩
      · rw [hsy, ← hs1 x hxρ]; exact h1
      · rw [hsy]; exact hx
    · rintro ⟨x, ⟨-, h1, h2⟩, rfl⟩
      have hxρ : x ∈ tube ρ := show threeHalvesRadius x < ρ from lt_trans h2 hρ
      show ρ₁ ≤ T.radius (T.coveringMap x) ∧ T.radius (T.coveringMap x) < ρ₂
      rw [hs1 x hxρ]; exact ⟨h1, h2⟩
  have hopen : IsOpen (T.coveringMap '' tube ρ) := hs5 _ subset_rfl (CoveringChangeOfVariables.isOpen_tube hC ρ)
  have hmeq := CoveringChangeOfVariables.restrict_volume_image_eq_map_localMeasure T hC hD hDtube hinj
  have hψ := CoveringChangeOfVariables.aemeasurable_coveringMap_localMeasure T hC hDtube
  have hum : AEStronglyMeasurable u (M.frameGeometry.frameVolumeMeasure.restrict (T.coveringMap '' D)) :=
    (hu.aestronglyMeasurable hopen.measurableSet).mono_measure
      (Measure.restrict_mono (image_mono hDtube) le_rfl)
  rw [hmeq] at hum
  have hlt : ∀ᵐ x ∂(volume.restrict D), ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hcomp : ContinuousOn (fun x => u (T.coveringMap x)) (tube ρ) := hu.comp T.continuousOn_coveringMap (mapsTo_image _ _)
  have htr : ∀ x, (ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x))).toReal = branchedCoverMetric.volumeDensity (planeComplexCoord x) := fun x =>
    ENNReal.toReal_ofReal (CoveringChangeOfVariables.volumeDensity_orthonormalFrame_eq_and_pos hC x).2.le
  rw [hS]
  constructor
  · show Integrable u (M.frameGeometry.frameVolumeMeasure.restrict (T.coveringMap '' D))
    rw [hmeq, integrable_map_measure hum hψ, CoveringChangeOfVariables.localMeasure,
      integrable_withDensity_iff_integrable_smul' (CoveringChangeOfVariables.measurable_ofReal_volumeDensity hC) hlt]
    have hP := ((Fact.out : NormalizedIntegralProperties) L ρ (fun x => |u (T.coveringMap x)|) hcomp.abs
      (fun x _ => abs_nonneg _) ρ₁ ρ₂ hρ).2.1
    refine hP.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hc : ContinuousOn (fun x => (ENNReal.ofReal (branchedCoverMetric.volumeDensity (planeComplexCoord x))).toReal • (u ∘ T.coveringMap) x) (tube ρ) := by
        simp only [htr, Function.comp]
        exact (CoveringChangeOfVariables.continuous_volumeDensity_complexCoord hC).continuousOn.smul hcomp
      exact (hc.aestronglyMeasurable (CoveringChangeOfVariables.isOpen_tube hC ρ).measurableSet).mono_measure
        (Measure.restrict_mono hDtube le_rfl)
    · simp only [htr, Function.comp, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (CoveringChangeOfVariables.volumeDensity_orthonormalFrame_eq_and_pos hC x).2]
      exact le_of_eq (mul_comm _ _)
  · rw [hmeq, integral_map hψ hum, CoveringChangeOfVariables.localMeasure,
      integral_withDensity_eq_integral_toReal_smul (CoveringChangeOfVariables.measurable_ofReal_volumeDensity hC) hlt]
    unfold DeckLattice.normalizedIntegral
    rw [← mul_assoc, mul_inv_cancel₀ harea.ne', one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [htr, Function.comp, smul_eq_mul]
    ring

instance instFactTubeCoveringIntegralFormula [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] :
    Fact TubeChartIntegralFormula := ⟨tubeChartIntegralFormula_of_properties⟩

end MonopoleEquations
