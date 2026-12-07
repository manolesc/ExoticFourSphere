import MonopoleEquations.APrioriEstimates.PinnedSolutionLocalConvergence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PinnedSolutionLocalEstimates

theorem compactness_pinned_solutions [Fact APrioriEstimates] [Fact CompactnessOfSmallAntiSelfDualEnergy] [Fact AntiSelfDualEnergySmallNearSeed] [Fact LocalUnitaryGaugeExistsUnique] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible]
    [Fact ScalarsCurrentsChartIndependent] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SeedAndUnitaryGaugeReduction] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] [Fact TendstoSmoothLocallyProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedOrbitPolynomialBound] : CompactModuliAlongPinnedPath := by
  intro δ₀ n hT C
  obtain ⟨ε₀, hε₀, hCG⟩ := (Fact.out : CompactnessOfSmallAntiSelfDualEnergy) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨δH, hδH, hHE⟩ := (Fact.out : AntiSelfDualEnergySmallNearSeed) ε₀ hε₀
  obtain ⟨δA, hδA, j, K₁, K, hj, hK, hApr⟩ := (Fact.out : APrioriEstimates) δ₀ n hT C
  refine ⟨min δA δH, lt_min hδA hδH, j, K₁, hj, fun δ hδ hδ1 hδ0 => ?_⟩
  obtain ⟨ηA, hηA, hA⟩ := hApr δ hδ (hδ1.trans (min_le_left _ _)) hδ0
  refine ⟨min ηA (ε₀ / K), lt_min hηA (div_pos hε₀ hK), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B hX S Ω lam Xp hSP hSadm hlsm hlΩ hXp hpin
  have hAtl : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hAs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, c ∈ (S s).nearSeedDomain δ →
      (S s).metric.IsPerturbedSolution firstRepCouplings 0 ((S s).pinnedPerturbation n 1 (lam s) + Xp s) c →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧
      (S s).weightedIntegral (fun p => stepCutoff j ((S s).depth p)) ((S s).antiSelfDualFieldStrengthSq c) ≤ ε₀ ∧
      (∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ (S s).depth p} a, distSeedOrbit (c.matterField a x) ≤ δ / 2) := by
    intro s hs c hc hsol
    obtain ⟨_, Y, ζ, R, W, ε, v, hP⟩ := hpin s hs
    have hP' : (S s).APrioriHypotheses Ω Y ζ (lam s) (Xp s) C j R K₁ W ε v ηA :=
      { hP with nonneg_and_add_le_mul := ⟨hP.nonneg_and_add_le_mul.1, hP.nonneg_and_add_le_mul.2.trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.pos_and_le_one.1.le)⟩ }
    obtain ⟨h1, h2, _, h4⟩ := hA X 𝒜 B (S s) Ω Y ζ (lam s) (Xp s) R W ε v c hP' hc hsol
    refine ⟨h1, ?_, h4⟩
    have hv : v + ε ≤ ε₀ / K := by
      have h := hP.nonneg_and_add_le_mul.2
      have hW := hP.pos_and_le_one
      have : min ηA (ε₀ / K) * W ≤ ε₀ / K := by
        calc min ηA (ε₀ / K) * W ≤ (ε₀ / K) * 1 :=
              mul_le_mul (min_le_right _ _) hW.2 hW.1.le (div_pos hε₀ hK).le
          _ = ε₀ / K := mul_one _
      linarith
    calc _ ≤ (S s).cutoffDefectEnergy ζ (fun p => stepCutoff j ((S s).depth p)) c :=
          weightedIntegral_le_defect _ _ _ (fun p => Real.smoothTransition.nonneg _) c
      _ ≤ K * (v + ε) := h2
      _ ≤ K * (ε₀ / K) := mul_le_mul_of_nonneg_left hv hK.le
      _ = ε₀ := by field_simp
  have hPt := (Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B S Ω (fun _ => 1) lam hSP hSadm contDiff_const hlsm hlΩ
  have hSolOn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, (S s).metric.IsPerturbedSolution firstRepCouplings 0 ((S s).pinnedPerturbation n 1 (lam s) + Xp s) c →
      (S s).IsPinnedSolutionOn n 1 (lam s) {p | 0 < (S s).depth p} c := by
    intro s hs c hsol
    obtain ⟨_, Y, ζ, R, W, ε, v, hP⟩ := hpin s hs
    refine hPt.2.2.2.2 s (Xp s) c _ (isOpen_lt continuous_const (hSadm s).contMDiff_depth.continuous)
      (fun a x hx => ?_) hsol
    have hU := hAtl.isOpen_chartTarget a
    have hτc : ContinuousOn (𝒜.localize (S s).depth a) (𝒜.chartTarget a) :=
      (hAtl.continuous_localize (hSadm s).contMDiff_depth.continuous).2 a
    have hx0 : (-3 : ℝ) < 𝒜.localize (S s).depth a x := by
      have : 0 < (S s).depth ((𝒜.chart a).symm x) := hx.2
      show (-3 : ℝ) < (S s).depth ((𝒜.chart a).symm x)
      linarith
    have hev : ∀ᶠ y in 𝓝 x, y ∈ 𝒜.chartTarget a ∧ -3 < 𝒜.localize (S s).depth a y :=
      Filter.Eventually.and (hU.mem_nhds hx.1) ((hτc.continuousAt (hU.mem_nhds hx.1)).eventually (lt_mem_nhds hx0))
    filter_upwards [hev] with y hy
    exact hP.isInteriorPerturbation.eq_zero_of_far a y hy.1 _ (Or.inr hy.2.le)
  refine ⟨fun z hz hzs _ => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨p, hp⟩, _⟩ := hpin z.1 hzs
    obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
    have hρ := (hSadm z.1).cutoff_eq_one_of_neg_one_le_depth p (by linarith)
    have hpΩ : p ∈ Ω := (hSadm z.1).tsupport_cutoff_subset (subset_tsupport _ (Function.mem_support.2 (by rw [hρ]; exact one_ne_zero)))
    have hmem : 𝒜.chart a p ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source ha
    refine (Fact.out : IrreducibleNearSeed) δ₀ n hT X 𝒜 B (S z.1) Ω (hSadm z.1) hX z.2 hz.1
      ⟨a, 𝒜.chart a p, ⟨hmem, ?_⟩, ?_⟩
    · show (𝒜.chart a).symm (𝒜.chart a p) ∈ Ω
      rwa [(𝒜.chart a).left_inv ha]
    · have := hz.2 a (𝒜.chart a p) ⟨hmem, by
        show 0 ≤ (S z.1).depth ((𝒜.chart a).symm (𝒜.chart a p))
        rwa [(𝒜.chart a).left_inv ha]⟩
      exact this.trans_le hδ0
  · obtain ⟨t₀, ht₀, φ₁, hφ₁, ht⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k => (z k).1) (fun k => (hz k).2.1)
    set w : ℕ → ℝ × Configuration 𝒜 2 2 RepresentationSpace := fun k => z (φ₁ k) with hw
    have hws : ∀ k, (w k).1 ∈ Icc (0 : ℝ) 1 := fun k => (hz _).2.1
    have hAw := fun k => hAs (w k).1 (hws k) (w k).2 (hz _).1 (hz _).2.2
    have hl1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 1 ≤ lam s p := fun s hs p => by
      obtain ⟨_, Y, ζ, R, W, ε, v, hP⟩ := hpin s hs
      exact hP.isCouplingBoost.one_le p
    obtain ⟨φ₂, g, c₀, hφ₂, hg, hsol₀, hconv⟩ := hCG X 𝒜 B (fun s => (S s).metric)
      (fun s => (S s).pinnedPerturbation n 1 (lam s) + Xp s) w t₀ K hSP.1 (isEquivariantPointwisePerturbation_add hPt.1 hXp) ht
      (fun k => ⟨(hz _).2.2, (hAw k).1⟩)
      (eventually_integral_antiSelfDualFieldStrength_ball_le hT (by linarith) hHE (hδ1.trans (min_le_right _ _)) hδ0 hSP hSadm hlsm hl1 hws ht
        (fun k => (hz _).1) (fun k => hSolOn _ (hws k) _ (hz _).2.2) (fun k => (hAw k).2.1))
    refine ⟨φ₁ ∘ φ₂, g, (t₀, c₀), hφ₁.comp hφ₂, hg, ⟨hsol₀.1, ?_⟩, ht₀, hsol₀,
      ht.comp hφ₂.tendsto_atTop, fun a => hconv a⟩
    exact near_of_tendstoSmoothLocally hT hSP hδ (ht.comp hφ₂.tendsto_atTop) hg (fun a => (hconv a).2)
      (fun k => (hAw (φ₂ k)).2.2)

instance instFactPinnedCompactness
    [Fact APrioriEstimates] [Fact CompactnessOfSmallAntiSelfDualEnergy] [Fact AntiSelfDualEnergySmallNearSeed] [Fact LocalUnitaryGaugeExistsUnique] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible]
    [Fact ScalarsCurrentsChartIndependent] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SeedAndUnitaryGaugeReduction] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] [Fact TendstoSmoothLocallyProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedOrbitPolynomialBound] : Fact CompactModuliAlongPinnedPath := ⟨compactness_pinned_solutions⟩

end MonopoleEquations
