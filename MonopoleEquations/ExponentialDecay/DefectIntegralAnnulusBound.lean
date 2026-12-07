import MonopoleEquations.ExponentialDecay.CoshWeightedDefectIntegral
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimate
open PlanarFieldEquations

theorem defectIntegralLeAnnulusDeviation_of_estimates (hP : PointwiseSumOfSquaresIdentity) (hQ : CutoffSeedEquationEstimate) (hS : SeedReferenceProperties) (hM : InterpolatedMetricFamilyProperties) (hD : DbarIntegralIdentities) : DefectIntegralLeAnnulusDeviation := by
  intro t₀ t' h0 h1 M
  obtain ⟨K, hK0, hK⟩ := exists_setIntegral_defectDensity_mul_coshWeight_le hP hQ hS hM hD h0 h1 M
  obtain ⟨-, -, hsm, -⟩ := hM
  obtain ⟨C0, -, -, hdfc, -⟩ := hQ t₀ t' h0 h1
  refine ⟨K, fun R' R c hR' hRR hc hsol hbound hint => ?_⟩
  set g : ℂ → ℝ := fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z with hg
  set I1 := ∫ z in closedExterior R \ closedExterior (R + 1), g z with hI1
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (sq_nonneg _) (coshWeight_pos z).le
  have hsub : ∀ n : ℕ, closedExterior (R + 1 + n) ⊆ closedExterior R := fun n z hz => by
    have : R + 1 + (n : ℝ) ≤ ‖z‖ := hz
    show R ≤ ‖z‖
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hTl : Tendsto (fun n : ℕ => ∫ z in closedExterior (R + 1 + n), g z) atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ => closedExterior (R + 1 + n) := fun m n hmn z hz => by
      have : R + 1 + (n : ℝ) ≤ ‖z‖ := hz
      show R + 1 + (m : ℝ) ≤ ‖z‖
      have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      linarith
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
      (s := fun n : ℕ => closedExterior (R + 1 + n)) (fun n => measurableSet_closedExterior _) hanti ⟨0, hint.mono_set (hsub 0)⟩
    have he : ⋂ n : ℕ, closedExterior (R + 1 + n) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ - R - 1)
      refine ⟨n, fun h => ?_⟩
      have : R + 1 + (n : ℝ) ≤ ‖z‖ := h
      linarith
    rw [he, Measure.restrict_empty, integral_zero_measure] at h
    exact h
  have hbd : ∀ n : ℕ, ∫ z in closedExterior (R + 1 + n), g z ≤ ∫ z in closedExterior R, g z := fun n =>
    setIntegral_mono_set hint (ae_restrict_of_forall_mem (measurableSet_closedExterior R) fun z _ => hg0 z)
      (Eventually.of_forall (hsub n))
  have hsmE : hyperbolicPlaneProductMetric.IsSmoothPositiveOn (openExterior R') := ⟨isOpen_openExterior R', hsm.contDiffOn_logConformalFactor.mono (Set.subset_univ _),
    hsm.contDiffOn_firstFiberWarp.mono (Set.subset_univ _), hsm.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => hsm.fiberWarps_pos z trivial⟩
  have hFc : ContinuousOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) (openExterior R') :=
    (hP hyperbolicPlaneProductMetric (openExterior R') hsmE t₀ t' c (by linarith) (by linarith) hc).2.2.1.continuousOn
  have hExs : closedExterior (R + 1) ⊆ openExterior R' := fun z hz => by
    have : R + 1 ≤ ‖z‖ := hz
    show R' < ‖z‖
    linarith
  refine integrableOn_and_setIntegral_le_of_iUnion_monotone (fun n : ℕ => closedExterior (R + 1) ∩ closedBall (0 : ℂ) (R + 1 + n))
    (fun n : ℕ => K * (I1 + ∫ z in closedExterior (R + 1 + n), g z)) (K * I1) (K * (I1 + ∫ z in closedExterior R, g z))
    (fun n => (measurableSet_closedExterior _).inter measurableSet_closedBall) ?_ ?_
    (((hFc.mono hExs).mul continuous_coshWeight.continuousOn).aestronglyMeasurable (measurableSet_closedExterior _))
    (fun z _ => mul_nonneg (hdfc _ _ _) (coshWeight_pos z).le)
    (fun n => (hK R' R (R + 1 + n) c hR' hRR (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      hc hsol hbound hint).1)
    (fun n => (hK R' R (R + 1 + n) c hR' hRR (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      hc hsol hbound hint).2)
    (fun n => mul_le_mul_of_nonneg_left (by linarith [hbd n]) hK0) ?_
  · intro m n hmn
    refine Set.inter_subset_inter_right _ (closedBall_subset_closedBall ?_)
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  · ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨n, h, -⟩; exact h
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ - R - 1)
      exact ⟨n, h, by linarith⟩
  · have := (tendsto_const_nhds (x := I1)).add hTl
    rw [add_zero] at this
    exact this.const_mul K

end AnnularCutoffEstimate

theorem defectIntegralLeAnnulusDeviation_holds [Fact PointwiseSumOfSquaresIdentity] [Fact CutoffSeedEquationEstimate] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] : DefectIntegralLeAnnulusDeviation :=
  AnnularCutoffEstimate.defectIntegralLeAnnulusDeviation_of_estimates Fact.out Fact.out Fact.out Fact.out Fact.out

instance instFactDefectIntegralLeAnnulusDeviation
    [Fact PointwiseSumOfSquaresIdentity] [Fact CutoffSeedEquationEstimate] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] : Fact DefectIntegralLeAnnulusDeviation :=
  ⟨defectIntegralLeAnnulusDeviation_holds⟩

end MonopoleEquations
