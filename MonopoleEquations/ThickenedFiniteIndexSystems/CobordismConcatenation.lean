import MonopoleEquations.ThickenedFiniteIndexSystems.ConcatenatedSystemCompactness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem SystemConcatenation

theorem cobordismConcatenation_holds [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] : CobordismConcatenation := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hG 𝒢₂ R₂ hG₂ hM hc1 hc2
  have hS := (Fact.out : OperationsPreserveAdmissibility)
  have hC := (Fact.out : OrbitZeroSetCompactIffCompactLift)
  obtain ⟨O, hO⟩ := hM.exists_isOpen_invariant_germ_eq
  have hO' : AgreeNearJunction 𝒢 𝒢₂ O := hO
  have r1 := (hS X Y L L' G 𝒢 hG.isAdmissible).2.2.2.1 timeReparamOntoReal contDiff_timeReparamOntoReal
  have r2 := (hS X Y L L' G 𝒢₂ hG₂.isAdmissible).2.2.2.1 timeReparamLateRise contDiff_timeReparamLateRise
  have hv3 := concatSystem_isAdmissible hG.isAdmissible hG₂.isAdmissible hM hO' r1.1 r2.1
  refine ⟨concatSystem 𝒢 𝒢₂ O, concatOrientation R R₂, ⟨hv3, concatSystem_admitsCutoffPerturbation hM hO' hG.cutoffPerturbable (r1.2.1 hG.cutoffPerturbable) (r2.2.1 hG₂.cutoffPerturbable),
    concatSystem_invariantOrientation hM hO' hG.invariantOrientation hG₂.invariantOrientation r1.1 r2.1 (r1.2.2.1 0 R hG.invariantOrientation) (r2.2.2.1 0 R₂ hG₂.invariantOrientation)⟩,
    hasSameGermAlongZeros_concatSystem_zero hG.isAdmissible hM hO', hasSameGermAlongZeros_concatSystem_one hG₂.isAdmissible hM hO', ?_⟩
  have w1 := (hS X Y L L' G 𝒢 hG.isAdmissible).1
  have w2 := (hS X Y L L' G 𝒢₂ hG₂.isAdmissible).1
  have w3 := (hS X Y L L' G (concatSystem 𝒢 𝒢₂ O) hv3).1
  obtain ⟨K1, hK1, hK1s, hK1c⟩ := (hC X Y L L' G 𝒢 w1 (Icc 0 1) isCompact_Icc).1.1 hc1
  obtain ⟨K2, hK2, hK2s, hK2c⟩ := (hC X Y L L' G 𝒢₂ w2 (Icc 0 1) isCompact_Icc).1.1 hc2
  exact (hC X Y L L' G (concatSystem 𝒢 𝒢₂ O) w3 (Icc 0 1) isCompact_Icc).1.2
    (exists_isCompact_meets_orbits_concatSystem_zeroSetOn hO' K1 K2 hK1 hK1s hK1c hK2 hK2s hK2c)

instance instFactConcatenation [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] : Fact CobordismConcatenation :=
  ⟨cobordismConcatenation_holds⟩

end MonopoleEquations
