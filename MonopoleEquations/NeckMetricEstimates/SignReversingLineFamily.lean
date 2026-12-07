import MonopoleEquations.NeckMetricEstimates.PushforwardVolumeBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open ComplexStructureSignTransport FrameChangePullback

theorem signReversingLineFamilyOfChartLevel [Fact OrthogonalComplexStructureFacts] [Fact AdaptedIsLocalIsometry] [Fact AreaFormulaInequalities] : SignReversingLineFamilyOfChartLevel := by
  intro X _ _ _ _ _ _ _ I F Ω P 𝒜 B M ζ K₀ K C l hΩo hR hK hK₀ hC s hs hne
  obtain ⟨L⟩ := hne
  obtain ⟨W', ι, e, ad, sub, maps, core, inj, Wn, D, ψ, en, adn, mapsn, measD, subD, injn, Y, mY, ν,
    prob, H, hH, c, c_sm, line, mc, wt, χ₁, χ₂, mχ₁, mχ₂, wt₁, wt₂, sg, hsg, end₁, end₂⟩ := L
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨O, hO⟩ := (@Fact.out AdaptedIsLocalIsometry _) F Ω (M s).frameGeometry s (hR.isLocalIsometry s hs) W' ι e ad
  obtain ⟨On, hOn⟩ := (@Fact.out AdaptedIsLocalIsometry _) F Ω (M s).frameGeometry s (hR.isLocalIsometry s hs) Wn ψ en adn
  have hN := hR.normalizesImagIOn
  have hwt := aemeasurable_and_map_comp_le_smul_volume (M s) hOn measD subD injn mc wt
  have hin : ∀ h ∈ Ioo (0 : ℝ) H, ∀ y, c (h, y) ∈ Wn := fun h hh y => subD (line h hh y).1
  have hend : ∀ h ∈ Ioo (0 : ℝ) H, ∀ y (χ : RealFourSpace) (sg' : ℝ), χ ∈ K₀ → (∃ φ : RealFourSpace → RealFourSpace, φ (c (h, y)) = χ ∧
      IsSmoothNear φ (c (h, y)) ∧ ι ∘ φ =ᶠ[𝓝 (c (h, y))] ψ ∧ complexStructureSign (frameChangeDerivative en e φ (c (h, y))) = sg') →
      ψ (c (h, y)) = ι χ ∧ ∀ a, ψ (c (h, y)) ∈ (𝒜.chart a).source →
        complexStructureSign (On a (c (h, y))) = complexStructureSign (O a χ) * sg' := by
    rintro h hh y χ sg' hχ ⟨φ, hφ, hsm, hev, hsg'⟩
    have hcW := hin h hh y
    have hpx : ι (φ (c (h, y))) = ψ (c (h, y)) := hev.self_of_nhds
    refine ⟨by rw [← hφ, hpx], fun a ha => ?_⟩
    rw [complexStructureSign_eq_mul_frameChangeDerivative (M s) hOn hO hcW (mapsn _ hcW) (by rw [hφ]; exact sub (hK₀ hχ)) hsm hev ha, hsg', hφ]
  refine ⟨{
    baseMap := ι
    embeddingDomain := W'
    embeddingSign := fun a z => 1 * complexStructureSign (O a z)
    fit_embedding := isControlledMap_of_isLocalIsometry (M s) hO sub maps (fun z hz => (core z hz).1) (fun z hz => (core z hz).2.1)
    branch_embedding := isContinuousSignBranch hA (M s) hO hN id continuousOn_id (fun z hz => hz) maps (Or.inl rfl)
    map_embedding_le_smul_volume := map_restrict_le_smul_volume (M s) hO hK.measurableSet sub inj hC (fun z hz => (core z hz).2.2)
    ParamSpace := Y
    paramMeasurableSpace := mY
    paramMeasure := ν
    isProbabilityMeasure_paramMeasure := prob
    length := H
    two_le_length := hH
    lines := fun p => ψ (c p)
    lineSign := fun a p => sg * complexStructureSign (On a (c p))
    fit_lines := fun y => isControlledMap_curve (M s) hOn subD mapsn (c_sm y) (fun h hh => line h hh y)
    branch_lines := fun y => isContinuousSignBranch hA (M s) hOn hN (fun h => c (h, y)) (c_sm y).continuousOn
      (fun h hh => hin h hh y) (fun h hh => mapsn _ (hin h hh y)) hsg
    aemeasurable_lines := hwt.1
    map_lines_le_smul_volume := hwt.2
    startCoord := χ₁
    endCoord := χ₂
    aemeasurable_startCoord := mχ₁
    aemeasurable_endCoord := mχ₂
    map_startCoord_le_smul_volume := wt₁
    map_endCoord_le_smul_volume := wt₂
    startCoord_mem_and_sign_eq := ?_
    endCoord_mem_and_sign_neg := ?_ }⟩
  · intro h hh y
    have hhH : h ∈ Ioo (0 : ℝ) H := ⟨hh.1, by linarith [hh.2]⟩
    obtain ⟨hK0, hφ⟩ := end₁ h hh y
    obtain ⟨he, hs⟩ := hend h hhH y _ _ hK0 hφ
    refine ⟨hK0, he, fun a ha => ?_⟩
    show sg * complexStructureSign (On a (c (h, y))) = 1 * complexStructureSign (O a (χ₁ (h, y)))
    rw [hs a ha]
    rcases hsg with rfl | rfl <;> ring
  · intro h hh y
    have hhH : h ∈ Ioo (0 : ℝ) H := ⟨by linarith [hh.1], hh.2⟩
    obtain ⟨hK0, hφ⟩ := end₂ h hh y
    obtain ⟨he, hs⟩ := hend h hhH y _ _ hK0 hφ
    refine ⟨hK0, he, fun a ha => ?_⟩
    show sg * complexStructureSign (On a (c (h, y))) = -(1 * complexStructureSign (O a (χ₂ (h, y))))
    rw [hs a ha]
    rcases hsg with rfl | rfl <;> ring

instance instFactSignReversingLineFamilyOfChartLevel [Fact OrthogonalComplexStructureFacts] [Fact AdaptedIsLocalIsometry] [Fact AreaFormulaInequalities] :
    Fact SignReversingLineFamilyOfChartLevel := ⟨signReversingLineFamilyOfChartLevel⟩

end MonopoleEquations
