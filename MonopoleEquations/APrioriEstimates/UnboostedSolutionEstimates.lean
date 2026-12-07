import MonopoleEquations.APrioriEstimates.OrbitDefectDistance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open OrbitDefectEstimate

theorem unboostedSolutionEstimates_holds [Fact UniformBoundOfPerturbedSolution] [Fact DefectBoundOfSeedOutsideCutoff] [Fact SmallDefectNearSeed] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent]
    [Fact SeedAndUnitaryGaugeReduction] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SeedOrbitPolynomialBound] : UnboostedSolutionEstimates := by
  intro δ₀ n hT C
  obtain ⟨K0, hK0, hC0⟩ := (Fact.out : UniformBoundOfPerturbedSolution) δ₀ n hT C
  obtain ⟨K2, hK2, hKey⟩ := (Fact.out : DefectBoundOfSeedOutsideCutoff) δ₀ n hT C K0
  set Kr : ℝ := ((∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * K0) ^ 2 + 4 with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  set KD : ℝ := K2 * (1 + Kr * |C|) with hKD
  have hKD0 : 0 < KD := by positivity
  set Kf : ℝ := max K0 KD with hKf
  have hKf0 : 0 < Kf := lt_max_of_lt_left hK0
  refine ⟨Kf, hKf0, fun δ hδ => ?_⟩
  obtain ⟨ηE, hηE, hE⟩ := (Fact.out : SmallDefectNearSeed) δ₀ n hT (max C K0) δ hδ
  refine ⟨min 1 (ηE / (Kf + 1)), lt_min one_pos (by positivity), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω ζ R W ε v σ c hA hR hW0 hW1 hε hεv hσ0 hσ1 hsol
  set η := min 1 (ηE / (Kf + 1)) with hη
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ηE / (Kf + 1) := min_le_right _ _
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg.trans hA.volume_cutoff_ne_one_le
  have hC0' : 0 ≤ C := ENNReal.toReal_nonneg.trans hA.volume_le
  have hηW : η * W ≤ η := by nlinarith
  have hε1 : ε ≤ 1 := by linarith
  have hc : S.metric.IsSmoothConfiguration c := hsol.1
  have hsol' := isPinnedSolutionOn_univ_of_isPerturbedSolution hT S hA.qualitative σ c hsol
  have hG : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  have hextra : S.IsInteriorPerturbation ζ (0 : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) C ε :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simpa using hC0',
      ⟨fun _ => 0, continuous_const, by simpa using hε, fun _ _ _ _ _ => by simp [FiniteAtlas.localize]⟩⟩
  have hbd := hC0 X 𝒜 B S Ω univ ζ R W ε v hA hε σ (fun _ => 1) 0 c ∅ hσ0 hσ1 contMDiff_const
    (fun _ h => absurd rfl h) hextra (by rwa [add_zero]) (fun _ _ hx => (hx.2 : _ ∈ (∅ : Set X)).elim)
    (fun _ _ => ⟨trivial, Eventually.of_forall fun _ => rfl⟩)
  have hΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K0 := fun a x hx => (hbd a x hx).1
  have hkey := hKey X 𝒜 B S Ω univ ζ R W ε v hA hε c (fun _ => 1) ∅ hε1 hc contMDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (subset_univ _) isOpen_empty
    (by rw [show (fun p : X => (1 : ℝ) - (fun _ => (1 : ℝ)) p) = 0 from funext fun _ => sub_self 1,
      tsupport_zero])
    (fun p hp => (hp : p ∈ (∅ : Set X)).elim)
    (fun a y hy => (hy.2 : _ ∈ (∅ : Set X)).elim)
    (fun a x hx => ⟨hΦ a x hx, fun _ => (hbd a x hx).2 trivial rfl⟩)
  have hres := weightedIntegral_sqResidual_le hT S hA (by positivity : 0 ≤ Kr * ε ^ 2) c hc
    (localize_cutoff_sq_mul_sqResidual_le S hA hK0.le hσ0 hσ1 hT.norm_le_two c hsol' hΦ)
  have hdefD : S.cutoffDefectEnergy ζ (fun _ => 1) c ≤ KD * (v + ε) := by
    have hε2 : ε ^ 2 ≤ v + ε := by nlinarith
    have h3 : Kr * ε ^ 2 * |C| ≤ Kr * |C| * (v + ε) := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hε2 (by positivity)
    calc S.cutoffDefectEnergy ζ (fun _ => 1) c ≤ K2 * (v + ε + S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.sqResidual c)) := hkey
      _ ≤ K2 * (v + ε + Kr * |C| * (v + ε)) := by gcongr; exact hres.trans h3
      _ = KD * (v + ε) := by rw [hKD]; ring
  have hdef : S.cutoffDefectEnergy ζ (fun _ => 1) c ≤ Kf * (v + ε) :=
    hdefD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  refine ⟨fun a x hx => (hΦ a x hx).trans (le_max_left _ _), hdef, ?_⟩
  · have hKη : Kf * η ≤ ηE := by
      calc Kf * η ≤ Kf * (ηE / (Kf + 1)) := by gcongr
        _ ≤ ηE := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have hεE : ε ≤ ηE := by
      have : η ≤ ηE := hη2.trans (div_le_self hηE.le (by linarith))
      linarith
    have hfm : 0 ≤ S.weightedIntegral (fun _ => 1) (S.antiSelfDualFieldStrengthSq c) :=
      hG.integral_nonneg fun a x _ => by simp only [ConformalStructureData.antiSelfDualFieldStrengthSq, FiniteAtlas.localize, Function.comp_apply]; positivity
    have hI : S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.localDefectDensity c) ≤ ηE * W := by
      have h1 : S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.localDefectDensity c) ≤ S.cutoffDefectEnergy ζ (fun _ => 1) c := by
        show _ ≤ _ + _; linarith
      calc _ ≤ Kf * (v + ε) := h1.trans hdef
        _ ≤ Kf * (η * W) := by gcongr; linarith
        _ = (Kf * η) * W := by ring
        _ ≤ ηE * W := by gcongr
    exact orbitDist_lt_of_weightedIntegral_localDefectDensity_le hT S hA hR hW0 hσ0 hσ1 c hc hsol' hΦ hεE hI hE

instance instFactInitialConfiguration
    [Fact UniformBoundOfPerturbedSolution] [Fact DefectBoundOfSeedOutsideCutoff] [Fact SmallDefectNearSeed] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent]
    [Fact SeedAndUnitaryGaugeReduction] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SeedOrbitPolynomialBound] : Fact UnboostedSolutionEstimates := ⟨unboostedSolutionEstimates_holds⟩

end MonopoleEquations
