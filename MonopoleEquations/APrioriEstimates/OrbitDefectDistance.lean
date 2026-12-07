import MonopoleEquations.APrioriEstimates.WeightedResidualIntegral
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace OrbitDefectEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isApproxParallelComplexStructureAt_mono {e : Frame} {f : RealFourSpace → ℝ} {ε ε' : ℝ} {x : RealFourSpace} (h : e.IsApproxParallelComplexStructureAt f ε x) (hε : ε ≤ ε') :
    e.IsApproxParallelComplexStructureAt f ε' x := ⟨h.1.trans hε, h.2.1.trans hε, h.2.2.trans hε⟩

theorem localDefectDensity_nonneg [Fact SeedOrbitPolynomialBound] (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    0 ≤ S.localDefectDensity c a x := by
  have h := (Fact.out : SeedOrbitPolynomialBound).2.2.1 (c.matterField a x)
  unfold ConformalStructureData.localDefectDensity defectDensity; positivity

theorem orbitDist_lt_of_weightedIntegral_localDefectDensity_le [Fact QuasiChartPullbackExists] [Fact AtlasPropertiesHold] [Fact ScalarsCurrentsChartIndependent] [Fact SeedOrbitPolynomialBound] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X} {ζ : X → ℝ} {C R W ε v σ K0 ηE δ : ℝ}
    (hA : S.QuantitativeControl Ω univ ζ C R W ε v) (hR : 10 ≤ R) (hW : 0 < W) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c) (hsol : S.IsPinnedSolutionOn n σ (fun _ => 1) univ c)
    (hΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K0) (hεE : ε ≤ ηE)
    (hdef : S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.localDefectDensity c) ≤ ηE * W)
    (hE : ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f (σ : ℝ), 0 ≤ σ → σ ≤ 1 → D.domain = ball 0 1 →
      D.IsPinnedSolution n f (fun _ => σ) (fun _ => 1) → FrameBoundedOn D.frame D.domain 12 (max C K0) →
      IteratedFDerivBoundedOn f D.domain 12 (max C K0) → (∀ y ∈ D.domain, ‖D.spinor y‖ ≤ max C K0 ∧ D.frame.IsApproxParallelComplexStructureAt f ηE y) →
      (∀ ρ < 1, (∫ y in ball 0 ρ, defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y) ≤ ηE) → distSeedOrbit (D.spinor 0) < δ) :
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ S.depth p} a, distSeedOrbit (c.matterField a x) < δ := by
  intro a x hx
  set p := (𝒜.chart a).symm x with hp
  have hτ : -1 ≤ S.depth p := hx.2
  obtain ⟨Q, hQB, hQ⟩ := hA.exists_boundedChart p trivial
  obtain ⟨hmult, hball⟩ := hQ (by linarith)
  have hτψ : ∀ y ∈ ball (0 : RealFourSpace) 1, -2 ≤ S.depth (Q.map y) := by
    intro y hy
    have h0 := hball y hy
    have h1 : -1 ≤ min (S.depth p) R := le_min hτ (by linarith)
    have h2 := (abs_le.1 h0).1
    linarith [min_le_left (S.depth (Q.map y)) R]
  have hζ1 : ∀ y ∈ ball (0 : RealFourSpace) 1, ζ (Q.map y) = 1 := fun y hy => hA.cutoff_eq_one_of_depth_ge _ (hτψ y hy)
  have hζs : ∀ y ∈ ball (0 : RealFourSpace) 1, Q.map y ∈ tsupport ζ := fun y hy =>
    subset_tsupport _ (by rw [Function.mem_support, hζ1 y hy]; exact one_ne_zero)
  have hρ1 : ∀ y ∈ ball (0 : RealFourSpace) 1, S.cutoff (Q.map y) = 1 := fun y hy => (hA.seedCutoff_eventuallyEq_one _ (hζs y hy)).self_of_nhds
  have hΩ : ∀ y ∈ ball (0 : RealFourSpace) 1, Q.map y ∈ Ω := fun y hy =>
    hA.qualitative.tsupport_cutoff_subset (subset_tsupport _ (by rw [Function.mem_support, hρ1 y hy]; exact one_ne_zero))
  obtain ⟨D, hDU, hframe, hDok, -, hpin, hdic⟩ := (Fact.out (p := QuasiChartPullbackExists)) δ₀ n hT X 𝒜 B S Ω hA.qualitative p Q c hc
  have hpin' := hpin σ (fun _ => 1) univ (ball 0 1) isOpen_ball (fun y hy => ⟨hy, trivial⟩)
    contMDiff_const (fun _ h => absurd rfl h) hsol
  have hpin2 : (D.restrict (ball 0 1)).IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun _ => σ) (fun _ => 1) :=
    isPinnedSolution_congr_cutoff hpin' (fun y hy => by simp only [hρ1 y hy, mul_one]) contDiffOn_const
  have hK : C ≤ max C K0 := le_max_left _ _
  have hmem : ∀ y, Q.map y ∈ (𝒜.chart (𝒜.chartIndex (Q.map y))).source := fun y => (𝒜.exists_mem_chart_source _).choose_spec
  set F : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize (fun p => 1 * ζ p ^ 2) a x * S.localDefectDensity c a x with hF
  have hFc : 𝒜.IsContinuous F := (((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hA.qualitative).1 c hc).2.2 (fun p => 1 * ζ p ^ 2)
    (continuous_const.mul (hA.contMDiff_cutoff.continuous.pow 2)) (tsupport_one_mul_sq_subset.trans (tsupport_subset_of_quantitativeControl S hA)) |>.1
  have hAtl : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have huc : Continuous (𝒜.globalize F) := hAtl.continuous_globalize hFc
  have hu0 : ∀ q, 0 ≤ 𝒜.globalize F q := by
    intro q
    show 0 ≤ F _ _
    simp only [hF, FiniteAtlas.localize, Function.comp_apply]
    have := localDefectDensity_nonneg S c (𝒜.chartIndex q) (𝒜.chart (𝒜.chartIndex q) q)
    positivity
  have hdefU : ∀ y ∈ ball (0 : RealFourSpace) 1, defectDensity D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor y = 𝒜.globalize F (Q.map y) := by
    intro y hy
    have h := hdic y hy _ (hmem y)
    dsimp only at h
    obtain ⟨-, hfm, -, hO⟩ := h
    obtain ⟨-, hpol, hcov, -⟩ := hO (hΩ y hy)
    show _ = F _ _
    simp only [hF, FiniteAtlas.localize, Function.comp_apply, (𝒜.chart _).left_inv (hmem y), hζ1 y hy, ConformalStructureData.localDefectDensity, defectDensity]
    rw [hfm, hpol, hcov]; simp only [FiniteAtlas.localize]; ring
  obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn huc.continuousOn
  obtain ⟨Mv, hMv⟩ := exists_volumeDensity_le_of_norm_coframe_le C
  have hg_cont : ContinuousOn (fun y => 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y) (ball 0 1) :=
    (huc.comp_continuousOn Q.continuousOn_map).mul (continuousOn_volumeDensity Q.frame_isSmoothOn)
  have hg_bd : ∃ M, ∀ y ∈ ball (0 : RealFourSpace) 1, ‖𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y‖ ≤ M := by
    refine ⟨Mu * Mv, fun y hy => ?_⟩
    rw [norm_mul, Real.norm_eq_abs (Q.frame.volumeDensity y), abs_of_nonneg (volumeDensity_nonneg _ _)]
    have h1 := hMu (Q.map y) (mem_univ _)
    have h2 := hMv Q.frame y (Q.frame_isSmoothOn.isInvertible y hy) (hQB.1 y hy).1
    exact mul_le_mul h1 h2 (volumeDensity_nonneg _ _) ((norm_nonneg _).trans h1)
  have hg0 : ∀ y ∈ ball (0 : RealFourSpace) 1, 0 ≤ 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y := fun y _ =>
    mul_nonneg (hu0 _) (volumeDensity_nonneg _ _)
  have hwt := hmult (𝒜.globalize F) huc hu0
  have hI : ∫ y in ball (0 : RealFourSpace) 1, 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y ≤ ηE := by
    have h : W * ∫ y in ball (0 : RealFourSpace) 1, 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y ≤ W * ηE := by
      calc _ ≤ ∫ q, 𝒜.globalize F q ∂S.metric.frameGeometry.frameVolumeMeasure := hwt
        _ = S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.localDefectDensity c) := rfl
        _ ≤ ηE * W := hdef
        _ = W * ηE := mul_comm _ _
    exact le_of_mul_le_mul_left h hW
  have key := hE (D.restrict (ball 0 1)) (S.conformalFactor ∘ Q.map) σ hσ0 hσ1 rfl hpin2
    (by show FrameBoundedOn D.frame (ball 0 1) 12 (max C K0); rw [hframe]; exact frameBoundedOn_mono hQB.1 le_rfl hK)
    (functionBoundedOn_mono hQB.2.1 le_rfl hK) ?_ ?_
  · have hψ0 : Q.map 0 ∈ (𝒜.chart a).source := by rw [Q.map_zero]; exact (𝒜.chart a).map_target hx.1
    have h := hdic 0 (mem_ball_self one_pos) a hψ0
    dsimp only at h
    have h' := (h.2.2.2 (hΩ 0 (mem_ball_self one_pos))).1
    rw [Q.map_zero, hp, (𝒜.chart a).right_inv hx.1] at h'
    rw [← h']; exact key
  · intro y hy
    have h := hdic y hy _ (hmem y)
    dsimp only at h
    obtain ⟨hn1, -, -, hO⟩ := h
    refine ⟨?_, ?_⟩
    · show ‖D.spinor y‖ ≤ _
      rw [hn1]; exact (hΦ _ _ ((𝒜.chart _).map_source (hmem y))).trans (le_max_right _ _)
    · refine (hO (hΩ y hy)).2.2.2.2.2 ηE (isApproxParallelComplexStructureAt_mono (hA.approx_logPotential_on_support _ _ ⟨(𝒜.chart _).map_source (hmem y), ?_, trivial⟩) hεE)
      show (𝒜.chart _).symm (𝒜.chart _ (Q.map y)) ∈ tsupport ζ
      rw [(𝒜.chart _).left_inv (hmem y)]; exact hζs y hy
  · intro ρ hρ
    calc (∫ y in ball (0 : RealFourSpace) ρ, defectDensity (D.restrict (ball 0 1)).frame (S.conformalFactor ∘ Q.map) (D.restrict (ball 0 1)).potential
          (D.restrict (ball 0 1)).spinor y * (D.restrict (ball 0 1)).frame.volumeDensity y)
        = ∫ y in ball (0 : RealFourSpace) ρ, 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y := by
          refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
          have hy1 : y ∈ ball (0 : RealFourSpace) 1 := ball_subset_ball hρ.le hy
          show defectDensity D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor y * D.frame.volumeDensity y = _
          rw [hdefU y hy1, hframe]
      _ ≤ ∫ y in ball (0 : RealFourSpace) 1, 𝒜.globalize F (Q.map y) * Q.frame.volumeDensity y := integral_ball_le_integral_unitBall hρ.le hg_cont hg_bd hg0
      _ ≤ ηE := hI

end OrbitDefectEstimate
end MonopoleEquations
