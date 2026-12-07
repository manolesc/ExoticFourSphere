import MonopoleEquations.ThinTubeGluing.EquivariantGaugeLimitExistence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions EquivariantGaugeLimit

theorem uniqueUpToGaugeOnTube_holds [Fact ExistsGaugeQuadraticImprovement] [Fact GaugeTransformLimitRegularity] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties]
    [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates] [Fact RotatingSeedSliceProperties] : UniqueUpToGaugeOnTube := by
  obtain ⟨δ₂, hδ₂, hS⟩ := (Fact.out : ExistsGaugeQuadraticImprovement)
  refine ⟨δ₂, hδ₂, fun δ hδ y R z N₀ hMod => ?_⟩
  obtain ⟨εS, hεS, CS, hCS, hSt⟩ := hS δ hδ y R z N₀ hMod
  obtain ⟨δ₁, -, K, -, hUni⟩ := (Fact.out : RotatingSeedSliceProperties)
  have hyY : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := (hUni y hMod.mem_positiveClassTypes).2.1
  have hR : (0:ℝ) ≤ R := by linarith [hMod.two_le_radius]
  set ε := min (min εS (1 / (4 * CS + 1))) (1 / 10) with hε
  have hε0 : 0 < ε := lt_min (lt_min hεS (by positivity)) (by norm_num)
  have hεS' : ε ≤ εS := (min_le_left _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (4 * CS + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 10 := min_le_right _ _
  have hCε : 4 * CS * ε ≤ 1 := by
    have : ε * (4 * CS + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hεC
    nlinarith
  refine ⟨ε, hε0, 0, le_rfl, fun L ρ e N c v hRef hPP hmix hjet H => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hmeas : MeasurableSet (box 1 (R + 3)) := ((hbox 1 (R + 3)).1).isClosed.measurableSet
  have hboxT : box 1 (R + 3) ⊆ tube ρ := fun x hx => show threeHalvesRadius x < ρ by linarith [hx.2.2, hRef.add_six_lt_radius]
  set Nf : (RealFourSpace → GaugeAmbientAlgebra 2 2) → ℝ := fun g => mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g (c + v) - c) with hNf
  have hN0 : Nf (fun _ => 1) ≤ mixedIntegralJetNormSq (box 1 (R + 3)) 8 v := by
    obtain ⟨-, -, -, -, -, h1⟩ := fieldGaugeTransform_sub_perturbation_properties hR hyY hRef hPP _ (isEquivariantGaugeTrivialFar_one L ρ (typeIsotropy y) (R + 2))
    exact (mixedIntegralJetNormSq_congr _ (tube ρ) 8 _ _ (hTT ρ).1 hmeas hboxT fun x hx => by simp [h1 hx]).le
  have hstep : ∀ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g → Nf g ≤ mixedIntegralJetNormSq (box 1 (R + 3)) 8 v →
      ∃ g', IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g' ∧ Nf g' ≤ Nf g / 2 := by
    intro g hg hgN
    obtain ⟨-, -, hjet', hPP', hcomp, -⟩ := fieldGaugeTransform_sub_perturbation_properties hR hyY hRef hPP g hg
    obtain ⟨ξ, hξ⟩ := H g hg hgN
    have hN0' : 0 ≤ Nf g := mixedIntegralJetNormSq_nonneg _ _ _
    have hNε : Nf g ≤ ε := hgN.trans hmix
    have hκ : ε * Nf g ≤ εS := by nlinarith
    have hjetS : JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 εS (fieldGaugeTransform e g (c + v) - c) := fun x hx j hj => by
      have hxT : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith [hx.2.2.2, hRef.add_six_lt_radius]
      rw [hjet' x hxT hx.2.2.1 j]
      exact (hjet x hx j hj).trans hεS'
    obtain ⟨g', hg', hN'⟩ := hSt L ρ e N c (fieldGaugeTransform e g (c + v) - c) (isExactZeroNearModel_mono hRef hεS') hPP'
      (hNε.trans hεS') hjetS (ε * Nf g) ξ hκ hξ
    refine ⟨fun x => g' x * g x, isEquivariantGaugeTrivialFar_mul hg hg', ?_⟩
    have heq : Nf (fun x => g' x * g x) =
        mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g' (c + (fieldGaugeTransform e g (c + v) - c)) - c) := by
      refine mixedIntegralJetNormSq_congr _ (tube ρ) 8 _ _ (hTT ρ).1 hmeas hboxT fun x hx => ?_
      have hcv' : c + (fieldGaugeTransform e g (c + v) - c) = fieldGaugeTransform e g (c + v) := by funext w; simp
      simp only [Pi.sub_apply, hcv']
      rw [hcomp g' hg'.isSmoothUnitaryOn hx]
    rw [heq]
    refine hN'.trans ?_
    have a1 : Nf g ^ 2 ≤ ε * Nf g := by nlinarith
    have a2 : CS * (ε * Nf g + Nf g ^ 2) ≤ CS * (2 * ε * Nf g) :=
      mul_le_mul_of_nonneg_left (by linarith) hCS
    nlinarith [mul_le_mul_of_nonneg_right hCε hN0']
  obtain ⟨G, hG⟩ := exists_seq_le_mul_half_pow Nf (IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2)) (mixedIntegralJetNormSq (box 1 (R + 3)) 8 v) (fun _ => 1)
    (isEquivariantGaugeTrivialFar_one L ρ (typeIsotropy y) (R + 2)) hN0 (fun g => mixedIntegralJetNormSq_nonneg _ _ _) hstep
  have hGt : Tendsto (fun n => Nf (G n)) atTop (𝓝 0) := by
    have : Tendsto (fun n => mixedIntegralJetNormSq (box 1 (R + 3)) 8 v * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (mixedIntegralJetNormSq (box 1 (R + 3)) 8 v)
    exact squeeze_zero (fun n => mixedIntegralJetNormSq_nonneg _ _ _) (fun n => (hG n).2) this
  exact exists_gauge_eq_of_tendsto_mixedIntegralJetNormSq_zero hR hε1 hyY hRef hPP G (fun n => (hG n).1) hGt

instance instFactUniqueUpToGaugeOnTube
    [Fact ExistsGaugeQuadraticImprovement] [Fact GaugeTransformLimitRegularity] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties]
    [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates] [Fact RotatingSeedSliceProperties] : Fact UniqueUpToGaugeOnTube := ⟨uniqueUpToGaugeOnTube_holds⟩

end MonopoleEquations
