import MonopoleEquations.APrioriEstimates.SeedOrbitDistanceLargeDepth
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open APrioriDepthEstimates

theorem aPrioriEstimates_holds [Fact APrioriIntegralEstimates] [Fact SmallDefectNearSeed] [Fact NearSeedMeanValueInequality] [Fact NormSqDivCovariantDerivLowerBound] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible]
    [Fact GlobalUnitaryGaugePatching] [Fact ScalarsCurrentsChartIndependent] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact DoubletFirstMomentNormSqDecomp] : APrioriEstimates := by
  intro δ₀ n ht C
  obtain ⟨δ₁A, hδ₁A, jA, K₁A, KA, hj, hKA, hA⟩ := (@Fact.out APrioriIntegralEstimates _) δ₀ n ht C
  obtain ⟨δ₁P, hδ₁P, mP, hmP, KP, hKP, hPin⟩ := (@Fact.out NormSqDivCovariantDerivLowerBound _)
  obtain ⟨δ₁M, hδ₁M, hMV⟩ := (@Fact.out NearSeedMeanValueInequality _)
  refine ⟨min δ₁A (min δ₁P δ₁M), lt_min hδ₁A (lt_min hδ₁P hδ₁M), jA, max K₁A (KP / mP + 1), KA, hj,
    hKA, fun δ hδ hδ₁ hδ₀ => ?_⟩
  have hδA : δ ≤ δ₁A := hδ₁.trans (min_le_left _ _)
  have hδP : δ ≤ δ₁P := hδ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ δ₁M := hδ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ηE, hηE, hE⟩ := (@Fact.out SmallDefectNearSeed _) δ₀ n ht (max C KA) (δ / 2) (half_pos hδ)
  obtain ⟨ηM, hηM, hM⟩ := hMV δ₀ n ht C δ hδ hδM hδ₀
  have hm0 : 0 < min δ₁A (min ηE ηM) := lt_min hδ₁A (lt_min hηE hηM)
  refine ⟨min δ₁A (min ηE ηM) / (KA + 1), div_pos hm0 (by linarith), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ lam Xp R W ε v c hP hc hsol
  have hle : min δ₁A (min ηE ηM) / (KA + 1) ≤ min δ₁A (min ηE ηM) :=
    div_le_self hm0.le (by linarith)
  have hKη : KA * (min δ₁A (min ηE ηM) / (KA + 1)) ≤ min δ₁A (min ηE ηM) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hPA := aPrioriHypotheses_mono hP (hle.trans (min_le_left _ _)) (le_max_left _ _)
  obtain ⟨hC0, hDef, hI3⟩ := hA X 𝒜 B S Ω Y ζ lam Xp R W ε v c δ hPA hδA hδ₀ hc hsol
  refine ⟨hC0, hDef, hI3, ?_⟩
  have hII := distSeedOrbit_le_half_of_depth_le_bound ht S hP hj hc.1 hsol hKA hc.2 hI3 hM
    (hKη.trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro a x hx
  have hxa : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
  have hφ : 𝒜.chart a ((𝒜.chart a).symm x) = x := (𝒜.chart a).right_inv hx.1
  have hτ : -1 ≤ S.depth ((𝒜.chart a).symm x) := hx.2
  rw [← hφ]
  rcases le_or_gt (S.depth ((𝒜.chart a).symm x)) (3 / 2) with h1 | h1
  · exact le_of_lt (distSeedOrbit_lt_half_of_depth_le_three_halves ht S hP hj hc.1 hsol hKA hC0 hDef
      (fun D f hDU hpin => hE D f 1 zero_le_one le_rfl hDU hpin)
      (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hKη.trans ((min_le_right _ _).trans (min_le_left _ _))) _ hτ h1 a hxa)
  rcases le_or_gt (S.depth ((𝒜.chart a).symm x)) R with h2 | h2
  · exact hII _ h1.le h2 a hxa
  · exact distSeedOrbit_le_half_of_bound_lt_depth ht S hP hj hc.1 hsol hδ hδ₀ hδP hmP hKP.le (le_max_right _ _) hPin hc.2 hII _ h2 a hxa

instance instFactAPrioriEstimates
    [Fact APrioriIntegralEstimates] [Fact SmallDefectNearSeed] [Fact NearSeedMeanValueInequality] [Fact NormSqDivCovariantDerivLowerBound] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible]
    [Fact GlobalUnitaryGaugePatching] [Fact ScalarsCurrentsChartIndependent] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact DoubletFirstMomentNormSqDecomp] : Fact APrioriEstimates :=
  ⟨aPrioriEstimates_holds⟩

end MonopoleEquations
