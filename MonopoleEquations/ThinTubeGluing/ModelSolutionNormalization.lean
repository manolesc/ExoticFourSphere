import MonopoleEquations.ThinTubeGluing.TorusGaugeExtension
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions CutoffGaugeExtension

theorem CutoffGaugeExtension.exists_norm_lt_of_tendsto_cocompact {A : Type} [NormedAddCommGroup A] {f : ℂ → A}
    (h : Tendsto f (cocompact ℂ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ < ε := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h
  have := h.eventually (Metric.ball_mem_nhds (0 : A) hε)
  rw [Filter.eventually_comap, Filter.eventually_atTop] at this
  obtain ⟨R, hR⟩ := this
  exact ⟨R, fun z hz => by simpa using hR ‖z‖ hz z rfl⟩

theorem modelSolution_normalization [Fact WeightedSolutionExtendsToUPlane] [Fact RegularityTransfersToUPlane] [Fact WeightedGaugeGroupAction] [Fact AdmissiblePerturbationOperations] [Fact NormalizedOneAddIsGaugeChart] [Fact RotatingSeedSliceProperties]
    [Fact FrameChangeActionProperties] [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties] [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact DiscSupInterpolationBounds] [Fact TorusGaugeCylinderProperties]
    [Fact GaugeActionCoordFormulas] [Fact ExtensionGaugeEquivalentOfWeighted] [Fact BranchedCoverMetricProperties] [Fact InterpolatedMetricFamilyProperties] : ModelSolutionsNormalizable := by
  refine ⟨2, le_rfl, fun R₁ hR₁ R₂ hR₂ N e he => ⟨1, one_pos, fun l _ y hy c hsol hreg δ hδ => ?_⟩⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hA := (Fact.out : FrameChangeActionProperties)
  have hyT : y ∈ PlanarFieldEquations.allTypes := by
    obtain ⟨h1, h2⟩ := hy
    exact ⟨h1, by rcases h2 with h | h <;> simp [h]⟩
  set E := linearCombination l e with hE
  have hpert : AdmissiblePerturbation R₁ R₂ (-Real.pi) E := (Fact.out : AdmissiblePerturbationOperations).1 R₁ R₂ (-Real.pi) N e l he
  obtain ⟨c₀, cU, hW0, hE0, hU0⟩ :=
    (Fact.out : WeightedSolutionExtendsToUPlane) 1 3 le_rfl (by norm_num) R₁ R₂ E (by linarith) hpert y hy c hsol
  obtain ⟨-, -, -, hgc, -, -, -, hcl, hsl⟩ := (Fact.out : WeightedGaugeGroupAction) 0 h0 y
  have hcfg : WeightedConfiguration 0 y c := hsol.1.weightedConfiguration
  have hcfg0 : WeightedConfiguration 0 y c₀ := ((hcl c hcfg).2.2.2.2 c₀ hW0).1
  obtain ⟨hc0s, -, -, -, -, -, hc0T, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 h0).2.2 y c₀ hcfg0
  obtain ⟨Z, δz, Kz, hZ⟩ := exists_sliceUnitariserData y hy
  set η := min δz (δ / (Kz + 1)) with hη
  have hKz := hZ.pos.2
  have hηpos : 0 < η := lt_min hZ.pos.1 (div_pos hδ (by linarith))
  obtain ⟨Rψ, hRψ⟩ := exists_norm_lt_of_tendsto_cocompact hc0T hηpos
  set ρ := max 1 Rψ with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  set k := cutoffGaugeTransformation Z ρ c₀ with hk
  have hkG : WeightedGauge y k := weightedGauge_cutoffGaugeTransformation hZ hρ1 hcfg0
  set c3 := planarGaugeAction (warpedMetric 0) k c₀ with hc3
  have hW03 : WeightedGaugeEquivalent 0 y c₀ c3 := ⟨k, hkG, fun z _ => rfl⟩
  have hW3 : WeightedGaugeEquivalent 0 y c c3 := ((hcl c hcfg).2.2.2.2 c₀ hW0).2.2 c3 hW03
  have hcfg3 : WeightedConfiguration 0 y c3 := hgc k c₀ hkG hcfg0
  obtain ⟨hc3s, hc3eq, hc3F, -, -, -, hc3T, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 h0).2.2 y c3 hcfg3
  obtain ⟨hsol3, hreg3⟩ := hsl 1 3 R₁ E c c3 hpert.isEquivariant (by linarith) hW3 hsol
  have hCT := ((Fact.out : TorusGaugeCylinderProperties) y).2.2 c3 hc3s hc3eq
  have htoU : ContDiffOn ℝ ∞ (toBranchedFrame y c3) puncturedPlane := (hCT.2.2.2 hyT).1
  have hzn : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := fun u => ((Fact.out : BranchedCoverMetricProperties).2.1 u).1
  have hnear : ∀ u, u ≠ 0 → ‖u‖ < 1 → toBranchedFrame y c3 u = cU u := by
    intro u hu hu1
    have hz0 : threeHalvesPow u ≠ 0 := by
      intro h
      have := hzn u
      rw [h, norm_zero] at this
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) (3 / 2 : ℝ)).ne this
    have hz1 : ‖threeHalvesPow u‖ < ρ := by
      rw [hzn]
      exact lt_of_lt_of_le (Real.rpow_lt_one (norm_nonneg _) hu1 (by norm_num)) hρ1
    rw [toBranchedFrame_congr y (gaugeAction_cutoffGaugeTransformation_eq_self_of_norm_lt hc0s hz0 hz1), hE0.2 u hu]
  set zU := extendByTorusGauge y cU c3 with hzU
  have hext : IsBranchedExtension y c3 zU := isExt_of_eq_on_punctured_unit_disk hU0.contDiff htoU hnear
  obtain ⟨g, hg, hgz⟩ := (Fact.out : ExtensionGaugeEquivalentOfWeighted) y hyT c₀ c3 cU zU hcfg0 hE0 hext hW03
  have heq3 : IsThreefoldEquivariant (typeIsotropy y) zU := ((hCT.2.2.2 hyT).2.2 zU hext).2.2
  have hpU : ∀ u, (polynomialToBranchedFrame E u).IsEquivariant := ((Fact.out : AdmissiblePerturbationOperations).2.1 R₁ R₂ E (by linarith) hpert).1.isEquivariant
  have husol : IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame E) (typeIsotropy y) zU := uPlaneSolution_gaugeTransform g hg hU0 hpU hgz hext.1 heq3
  have hureg : HasTrivialEquivariantKernel 1 3 (polynomialToBranchedFrame E) (typeIsotropy y) zU :=
    (Fact.out : RegularityTransfersToUPlane) 1 3 le_rfl (by norm_num) R₁ R₂ E (by linarith) hpert y hy c3 zU hsol3 hext (hreg3 hreg)
  obtain ⟨Rc, hRc⟩ := exists_norm_lt_of_tendsto_cocompact hc3T hδ
  refine ⟨max (R₂ + 4) (max (ρ + 3) (Rc + 2)), fun R hR => ⟨c3, zU, hW3, hcfg3, hext, ?_, ?_⟩⟩
  · have hR' : R₂ + 4 ≤ R := le_trans (le_max_left _ _) hR
    have hRρ : ρ + 3 ≤ R := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hR
    have hRc' : Rc + 2 ≤ R := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hR
    refine ⟨⟨hR₁, hR₂, hR'⟩, hpert, hy, husol, hureg, fun x hx => ?_⟩
    have hsR : threeHalvesRadius x = ‖threeHalvesPow (planeComplexCoord x)‖ := rfl
    have hz1 : ρ + 1 ≤ ‖threeHalvesPow (planeComplexCoord x)‖ := by rw [← hsR]; linarith
    have hzc : Rc ≤ ‖threeHalvesPow (planeComplexCoord x)‖ := by rw [← hsR]; linarith
    have hzψ : Rψ ≤ ‖threeHalvesPow (planeComplexCoord x)‖ := le_trans (le_max_right 1 Rψ) (by linarith)
    have hu0 : planeComplexCoord x ≠ 0 := by
      intro h
      rw [h] at hz1
      have := hzn 0
      rw [norm_zero, Real.zero_rpow (by norm_num)] at this
      rw [this] at hz1; linarith
    have hup : pullback zU x = toBranchedFrame y c3 (planeComplexCoord x) := hext.2 _ hu0
    have hkU : branchedFrameChange y (planeComplexCoord x) ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 _ _ (MomentMapSlice.torusExp_mem_unitary hA _ _)
    refine ⟨?_, ?_⟩
    · set w := (c₀ (threeHalvesPow (planeComplexCoord x))).snd - basePointSpinor with hw
      have hwn : ‖w‖ < η := by
        have e : (c₀ (threeHalvesPow (planeComplexCoord x)) - hyperbolicProductSeed (threeHalvesPow (planeComplexCoord x))).snd = w := by rw [hw]; rfl
        rw [← e]; exact lt_of_le_of_lt (WithLp.norm_snd_le _ _) (hRψ _ hzψ)
      obtain ⟨hslc, hbd⟩ := hZ.act_sub_mem_slice_and_norm_le w (le_of_lt (lt_of_lt_of_le hwn (min_le_left _ _)))
      refine ⟨_, hslc, ?_, ?_⟩
      · have h1 : Kz * η ≤ Kz * (δ / (Kz + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKz.le
        have h2 : Kz * (δ / (Kz + 1)) < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
        calc _ ≤ Kz * ‖w‖ := hbd
          _ ≤ Kz * η := mul_le_mul_of_nonneg_left hwn.le hKz.le
          _ < δ := lt_of_le_of_lt h1 h2
      · rw [hup, toBranchedFrame_snd, add_sub_cancel]
        congr 1
        show bifundamentalDoubletFirstRep.groupAction (k (threeHalvesPow (planeComplexCoord x))) (c₀ (threeHalvesPow (planeComplexCoord x))).snd = _
        rw [hk, cutoffGaugeTransformation_eq_of_le_norm (by linarith) c₀ hz1, show (c₀ (threeHalvesPow (planeComplexCoord x))).snd = firstRepBasePointAtOne + w by rw [hw, firstRepBasePointAtOne_eq_basePointSpinor]; abel]
        rw [firstRepBasePointAtOne_eq_basePointSpinor, add_sub_cancel_left]
    · rw [hup, toBranchedFrame_sub, (hA.1 _ _ hkU hkU).2.2.2.1]
      exact hRc _ hzc
  · intro j θ hθ
    exact exists_radius_iteratedFDerivNorm_le_and_integral_le (hc3s.sub (Fact.out : SeedReferenceProperties).1.contDiffOn) hc3F j θ hθ

instance instFactModelSolutionNormalForm
    [Fact WeightedSolutionExtendsToUPlane] [Fact RegularityTransfersToUPlane] [Fact WeightedGaugeGroupAction] [Fact AdmissiblePerturbationOperations] [Fact NormalizedOneAddIsGaugeChart] [Fact RotatingSeedSliceProperties]
    [Fact FrameChangeActionProperties] [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties] [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] [Fact DiscSupInterpolationBounds] [Fact TorusGaugeCylinderProperties]
    [Fact GaugeActionCoordFormulas] [Fact ExtensionGaugeEquivalentOfWeighted] [Fact BranchedCoverMetricProperties] [Fact InterpolatedMetricFamilyProperties] : Fact ModelSolutionsNormalizable := ⟨modelSolution_normalization⟩

end MonopoleEquations
