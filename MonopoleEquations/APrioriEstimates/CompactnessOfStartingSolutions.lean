import MonopoleEquations.APrioriEstimates.PinnedSolutionWeightedIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open PinnedSolutionLocalEstimates

theorem compactness_initial_solutions [Fact UnboostedSolutionEstimates] [Fact CompactnessOfSmallAntiSelfDualEnergy] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent]
    [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedOrbitPolynomialBound] : CompactModuliUnboosted := by
  intro δ₀ n hT C
  obtain ⟨ε₀, hε₀, hCG⟩ := (Fact.out : CompactnessOfSmallAntiSelfDualEnergy) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨K, hK, hSt⟩ := (Fact.out : UnboostedSolutionEstimates) δ₀ n hT C
  obtain ⟨ηS, hηS, hS⟩ := hSt δ₀ hT.radius_pos_and_le.1
  refine ⟨min ηS (ε₀ / K), lt_min hηS (div_pos hε₀ hK), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B hX S Ω ζ R W ε v hAdm hR hW0 hW1 hε hεv hne
  obtain ⟨p, hp⟩ := hne
  have hAtl : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hεv' : ε + v ≤ ηS * W := hεv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hW0.le)
  have hAs : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ c, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n σ fun _ => 1) c →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧ S.weightedIntegral (fun _ => 1) (S.antiSelfDualFieldStrengthSq c) ≤ ε₀ ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ S.depth p} a, distSeedOrbit (c.matterField a x) < δ₀ := by
    intro σ hσ c hc
    obtain ⟨h1, h2, h3⟩ := hS X 𝒜 B S Ω ζ R W ε v σ c hAdm hR hW0 hW1 hε hεv' hσ.1 hσ.2 hc
    refine ⟨h1, ?_, h3⟩
    have hv : v + ε ≤ ε₀ / K := by
      have : min ηS (ε₀ / K) * W ≤ ε₀ / K := by
        calc min ηS (ε₀ / K) * W ≤ (ε₀ / K) * 1 :=
              mul_le_mul (min_le_right _ _) hW1 hW0.le (div_pos hε₀ hK).le
          _ = ε₀ / K := mul_one _
      linarith
    calc _ ≤ S.cutoffDefectEnergy ζ (fun _ => 1) c := weightedIntegral_le_defect _ _ _ (fun _ => zero_le_one) c
      _ ≤ K * (v + ε) := h2
      _ ≤ K * (ε₀ / K) := mul_le_mul_of_nonneg_left hv hK.le
      _ = ε₀ := by field_simp
  have hSP : IsSmoothStructureFamily (fun _ : ℝ => S) :=
    ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiffOn_snd (fun z hz => hz.2),
      hAdm.qualitative.contMDiff_conformalFactor.comp contMDiff_snd, hAdm.qualitative.contMDiff_cutoff.comp contMDiff_snd, hAdm.qualitative.contMDiff_depth.comp contMDiff_snd⟩
  have hPt := (Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω id (fun _ _ => 1) hSP (fun _ => hAdm.qualitative)
    contDiff_id contMDiff_const (fun s p h => absurd rfl h)
  refine ⟨fun z hz hzs hsol => ?_, fun z hz => ?_⟩
  · obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
    have hρ := hAdm.qualitative.cutoff_eq_one_of_neg_one_le_depth p (by linarith)
    have hpΩ : p ∈ Ω :=
      hAdm.qualitative.tsupport_cutoff_subset (subset_tsupport _ (Function.mem_support.2 (by rw [hρ]; exact one_ne_zero)))
    have hmem : 𝒜.chart a p ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source ha
    refine (Fact.out : IrreducibleNearSeed) δ₀ n hT X 𝒜 B S Ω hAdm.qualitative hX z.2 hz ⟨a, 𝒜.chart a p, ⟨hmem, ?_⟩, ?_⟩
    · show (𝒜.chart a).symm (𝒜.chart a p) ∈ Ω
      rwa [(𝒜.chart a).left_inv ha]
    · exact (hAs z.1 hzs z.2 hsol).2.2 a (𝒜.chart a p) ⟨hmem, by
        show -1 ≤ S.depth ((𝒜.chart a).symm (𝒜.chart a p))
        rw [(𝒜.chart a).left_inv ha]; linarith⟩
  · obtain ⟨t₀, ht₀, φ₁, hφ₁, ht⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k => (z k).1) (fun k => (hz k).2.1)
    set w : ℕ → ℝ × Configuration 𝒜 2 2 RepresentationSpace := fun k => z (φ₁ k) with hw
    have hAw := fun k => hAs (w k).1 (hz _).2.1 (w k).2 (hz _).2.2
    obtain ⟨φ₂, g, c₀, hφ₂, hg, hsol₀, hconv⟩ := hCG X 𝒜 B (fun _ => S.metric)
      (fun s => S.pinnedPerturbation n s fun _ => 1) w t₀ K hSP.1 hPt.1 ht (fun k => ⟨(hz _).2.2, (hAw k).1⟩)
      (fun a x hx => by
        obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (hAtl.isOpen_chartTarget a) x hx
        refine ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hρU,
          Filter.Eventually.of_forall fun k => ?_⟩
        exact (integral_ball_le_weightedIntegral hT S hAdm.qualitative (hz _).1 continuous_const (fun _ => zero_le_one)
          ((ball_subset_ball (half_le_self hρ.le)).trans hρU) (fun _ _ => rfl)).trans (hAw k).2.1)
    exact ⟨φ₁ ∘ φ₂, g, (t₀, c₀), hφ₁.comp hφ₂, hg, hsol₀.1, ht₀, hsol₀,
      ht.comp hφ₂.tendsto_atTop, fun a => hconv a⟩

instance instFactCompactStartingSolutions
    [Fact UnboostedSolutionEstimates] [Fact CompactnessOfSmallAntiSelfDualEnergy] [Fact IrreducibleNearSeed] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent]
    [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact SeedOrbitPolynomialBound] : Fact CompactModuliUnboosted := ⟨compactness_initial_solutions⟩

end MonopoleEquations
