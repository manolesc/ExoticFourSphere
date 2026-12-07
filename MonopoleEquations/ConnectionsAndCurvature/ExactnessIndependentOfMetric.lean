import MonopoleEquations.ConnectionsAndCurvature.TransferredClosedForms
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
open CoordinateFormTransfer

theorem exactnessIndependentOfMetric [Fact AtlasPropertiesHold] : ExactnessIndependentOfMetric := by
  intro X _ _ _ _ _ 𝒜 𝒜' G G'
  have hadm : ∀ 𝒟 : FiniteAtlas X, 𝒟.IsAdmissible := fun 𝒟 => (Fact.out (p := AtlasPropertiesHold)) 𝒟
  have hC := hadm (unionAtlas 𝒜 𝒜')
  have hA := hadm 𝒜
  have hA' := hadm 𝒜'
  have hL : ∀ a, (unionAtlas 𝒜 𝒜').chart (Fin.castAdd 𝒜'.numCharts a) = 𝒜.chart a := unionAtlas_chart_castAdd 𝒜 𝒜'
  have hR : ∀ b, (unionAtlas 𝒜 𝒜').chart (Fin.natAdd 𝒜.numCharts b) = 𝒜'.chart b := unionAtlas_chart_natAdd 𝒜 𝒜'
  have iL : Function.Injective (Fin.castAdd 𝒜'.numCharts : Fin 𝒜.numCharts → Fin (unionAtlas 𝒜 𝒜').numCharts) :=
    Fin.castAdd_injective _ _
  have iR : Function.Injective (Fin.natAdd 𝒜.numCharts : Fin 𝒜'.numCharts → Fin (unionAtlas 𝒜 𝒜').numCharts) :=
    Fin.natAdd_injective _ _
  refine ⟨fun f hf => ?_, fun α hα hcl => ?_⟩
  · have hB := transferTwoForm_isCompatibleSmoothFamily hL hC hA iL G hf
    have hUR : ∀ b, ∀ y ∈ 𝒜'.chartTarget b, y ∈ (unionAtlas 𝒜 𝒜').chartTarget (Fin.natAdd 𝒜.numCharts b) := fun b y hy => by
      rw [chartTarget_reindex hR]; exact hy
    refine ⟨fun b => twoFormFrameComponents (G'.frame b) (transferTwoForm (unionAtlas 𝒜 𝒜') (Fin.castAdd 𝒜'.numCharts) G f (Fin.natAdd 𝒜.numCharts b)),
      ⟨isSmoothSection_twoFormFrameComponents hR hC hA' iR G' hB.1, fun b y hy i j => ?_, fun b y hy i j k => ?_⟩,
      fun α' hα' hd => ?_⟩
    · exact transferTwoForm_apply_swap hL hC hA iL G hf (hUR b y hy) _ _
    · rw [covariantDeriv_twoFormFrameComponents_cyclic_sum (G'.frame_isSmoothOn b) (by rw [← chartTarget_reindex hR]; exact hB.1.contDiffOn _) hy
        (fun v w => transferTwoForm_apply_swap hL hC hA iL G hf (hUR b y hy) v w),
        extDerivTwoForm_transferTwoForm_eq_zero hL hC hA iL G hf (hUR b y hy)]
      rfl
    · have hT := transferOneForm_isCompatibleSmoothFamily hR hC hA' iR G' hα'
      refine ⟨fun a => frameComponents (G.frame a) (transferOneForm (unionAtlas 𝒜 𝒜') (Fin.natAdd 𝒜.numCharts) G' α' (Fin.castAdd 𝒜'.numCharts a)),
        isSmoothSection_frameComponents hL hC hA iL G hT.1, fun a x hx => ?_⟩
      have hx' : x ∈ (unionAtlas 𝒜 𝒜').chartTarget (Fin.castAdd 𝒜'.numCharts a) := by rw [chartTarget_reindex hL]; exact hx
      ext i j
      rw [antisymmetrize_covariantDeriv_frameComponents (G.frame_isSmoothOn a) (by rw [← chartTarget_reindex hL]; exact hT.1.contDiffOn _) hx,
        extDerivOneForm_transferOneForm_eq hR hC hA' iR G' hα' hB.1 hd hx', hB.2 a x hx, twoFormInCoords_basisVector (G.frame_isSmoothOn a) hx]
  · have hT := transferOneForm_isCompatibleSmoothFamily hL hC hA iL G hα
    refine ⟨fun b => frameComponents (G'.frame b) (transferOneForm (unionAtlas 𝒜 𝒜') (Fin.castAdd 𝒜'.numCharts) G α (Fin.natAdd 𝒜.numCharts b)),
      isSmoothSection_frameComponents hR hC hA' iR G' hT.1, fun b y hy => ?_, fun u hu hcov a x hx => ?_⟩
    · have hy' : y ∈ (unionAtlas 𝒜 𝒜').chartTarget (Fin.natAdd 𝒜.numCharts b) := by rw [chartTarget_reindex hR]; exact hy
      ext i j
      rw [antisymmetrize_covariantDeriv_frameComponents (G'.frame_isSmoothOn b) (by rw [← chartTarget_reindex hR]; exact hT.1.contDiffOn _) hy,
        extDerivOneForm_transferOneForm_eq_zero hL hC hA iL G hα hcl hy']
      rfl
    · have hx' : x ∈ (unionAtlas 𝒜 𝒜').chartTarget (Fin.castAdd 𝒜'.numCharts a) := by rw [chartTarget_reindex hL]; exact hx
      have h1 : fderiv ℝ (𝒜.localize u a) x = oneFormInCoords (G.frame a) (α a) x := by
        rw [← localize_reindex hL, fderiv_localize_eq hR hC hA' iR G' hT.1 hu hcov hx', hT.2 a x hx]
      rw [covariantDeriv_zero_eq_frameComponents]
      calc frameComponents (G.frame a) (fderiv ℝ (𝒜.localize u a)) x = frameComponents (G.frame a) (oneFormInCoords (G.frame a) (α a)) x := by
            simp only [frameComponents, h1]
        _ = α a x := frameComponents_oneFormInCoords (G.frame_isSmoothOn a) hx (α a)

instance instFactExactnessIndependentOfMetric [Fact AtlasPropertiesHold] : Fact ExactnessIndependentOfMetric := ⟨exactnessIndependentOfMetric⟩

end MonopoleEquations
