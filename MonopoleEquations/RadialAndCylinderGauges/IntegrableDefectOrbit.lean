import MonopoleEquations.RadialAndCylinderGauges.FarFieldGroupAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem exists_integral_compl_ball_abs_lt (g : ℂ → ℝ) (hg : Integrable g) (b : ℝ) (hb : 0 < b) :
    ∃ R₀ : ℝ, ∫ z in (ball (0 : ℂ) R₀)ᶜ, |g z| < b := by
  have hanti : Antitone (fun n : ℕ => (ball (0 : ℂ) n)ᶜ) := fun m n hmn =>
    Set.compl_subset_compl.2 (ball_subset_ball (by exact_mod_cast hmn))
  have hint : ⋂ n : ℕ, (ball (0 : ℂ) n)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt,
      Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, not_le.2 hn⟩
  have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z => |g z|)
    (fun n => measurableSet_ball.compl) hanti ⟨0, hg.abs.integrableOn⟩
  rw [hint, Measure.restrict_empty, integral_zero_measure] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hb)).exists
  exact ⟨n, hn⟩

theorem zero_isEquivariant : (0 : BoundedPolynomialMap).IsEquivariant := by
  intro g _
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

theorem zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by
  simp [BoundedPolynomialMap.eval]

theorem exists_nearBasePointOrbit_of_integrable_defect [Fact NearSeedOrbitOfSmallDefectOnDisc] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact PointwiseSumOfSquaresIdentity] (t₀ t' : ℝ) (ht₀ : 1 ≤ t₀)
    (ht' : 2 < t') (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (he : ∀ z : ℂ, R₂ ≤ ‖z‖ → e z = 0) (c : ℂ → FieldSpace)
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hsol : ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e c z = 0)
    (hbd : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖spinorField c z‖ ≤ 2)
    (hint : IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z) puncturedPlane) :
    ∀ δ > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → NearBasePointOrbit δ (spinorField c z) := by
  intro δ hδ
  obtain ⟨b, hb, hL⟩ := (Fact.out : NearSeedOrbitOfSmallDefectOnDisc) t₀ t' ht₀ ht' δ hδ 2
  have hG : Integrable (fun z => planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z) := by
    rwa [IntegrableOn, puncturedPlane, restrict_compl_singleton] at hint
  obtain ⟨R₀, hR₀⟩ := exists_integral_compl_ball_abs_lt _ hG b hb
  obtain ⟨hsmH, hMZ⟩ : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      (warpedMetric 0).logConformalFactor z = 0 ∧ (warpedMetric 0).firstFiberWarp z = Real.cosh z.re ∧ (warpedMetric 0).secondFiberWarp z = Real.cosh z.im := by
    obtain ⟨-, -, h3, -, -, h6, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
    exact ⟨h3, fun z hz => ((h6 0 ⟨le_refl _, zero_le_one⟩).2.2.2.2 z).1 hz⟩
  have hloc : ∀ z : ℂ, 1 < ‖z‖ → (∀ t, fieldEquations t (warpedMetric 0) c z = fieldEquations t hyperbolicPlaneProductMetric c z) ∧
      planarDefectDensity t₀ t' (warpedMetric 0) c z = planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := by
    intro z hz
    obtain ⟨-, -, -, -, -, -, hl⟩ := (Fact.out : SeedReferenceProperties)
    have hev : ∀ᶠ x in 𝓝 z, (warpedMetric 0).logConformalFactor x = hyperbolicPlaneProductMetric.logConformalFactor x ∧ (warpedMetric 0).firstFiberWarp x = hyperbolicPlaneProductMetric.firstFiberWarp x ∧ (warpedMetric 0).secondFiberWarp x = hyperbolicPlaneProductMetric.secondFiberWarp x ∧
        c x = c x := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
      obtain ⟨a1, a2, a3⟩ := hMZ x (le_of_lt hx)
      exact ⟨a1, a2, a3, rfl⟩
    obtain ⟨h1, h2, -⟩ := hl (warpedMetric 0) hyperbolicPlaneProductMetric c c z hev
    exact ⟨fun t => (h1 t).1, h2 t₀ t'⟩
  have hvol : ∀ z : ℂ, 1 ≤ ‖z‖ → (warpedMetric 0).volumeDensity z = coshWeight z := by
    intro z hz
    obtain ⟨a1, a2, a3⟩ := hMZ z hz
    simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, coshWeight, a1, a2, a3]
  have hW1 : ∀ z, 1 ≤ coshWeight z := fun z =>
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  set M := max (max R₁ R₂) (max R₀ 0) with hM
  have hM1 : R₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂le : R₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hR₀le : R₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMnonneg : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M + 7, fun z₀ hz₀ => ?_⟩
  have hfar : ∀ z ∈ closedBall z₀ 5, M + 2 ≤ ‖z‖ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_norm_le z₀ z
    rw [norm_sub_rev] at this
    linarith
  have hcl : closedBall z₀ 5 ⊆ puncturedPlane := fun z hz h0 => by
    have := hfar z hz
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at this; linarith
  have hbl : ball z₀ 5 ⊆ puncturedPlane := ball_subset_closedBall.trans hcl
  have hsmO : hyperbolicPlaneProductMetric.IsSmoothPositiveOn puncturedPlane := ⟨isOpen_compl_singleton, hsmH.contDiffOn_logConformalFactor.mono (Set.subset_univ _),
    hsmH.contDiffOn_firstFiberWarp.mono (Set.subset_univ _), hsmH.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => hsmH.fiberWarps_pos z trivial⟩
  have hdc : ContinuousOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) puncturedPlane :=
    ((Fact.out : PointwiseSumOfSquaresIdentity) hyperbolicPlaneProductMetric puncturedPlane hsmO t₀ t' c (by linarith) (by linarith) hc).2.2.1.continuousOn
  have hIball : IntegrableOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) (ball z₀ 5) :=
    ((hdc.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpt : ∀ z ∈ ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ |planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z| := by
    intro z hz
    have hz' := hfar z (ball_subset_closedBall hz)
    rw [← (hloc z (by linarith)).2, hvol z (by linarith), abs_mul, abs_of_pos (show (0:ℝ) < coshWeight z by linarith [hW1 z])]
    nlinarith [le_abs_self (planarDefectDensity t₀ t' (warpedMetric 0) c z), mul_nonneg (abs_nonneg (planarDefectDensity t₀ t' (warpedMetric 0) c z)) (sub_nonneg.2 (hW1 z))]
  have hsub : ball z₀ 5 ⊆ (ball (0 : ℂ) R₀)ᶜ := fun z hz h0 => by
    have := hfar z (ball_subset_closedBall hz)
    rw [mem_ball, dist_zero_right] at h0; linarith
  have hle : ∫ z in ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ b := by
    refine (setIntegral_mono_on hIball hG.abs.integrableOn measurableSet_ball hpt).trans ?_
    refine (setIntegral_mono_set hG.abs.integrableOn ?_ hsub.eventuallyLE).trans hR₀.le
    exact Eventually.of_forall fun z => abs_nonneg _
  refine hL z₀ c 0 (hc.mono hbl) contDiffOn_const (fun _ _ => zero_isEquivariant) ?_ (fun z hz => ⟨?_, ?_⟩)
    hIball hle
  · intro i _ x _
    simp; exact hb.le
  · have hz' := hfar z (ball_subset_closedBall hz)
    have h1 := hsol z (hbl hz)
    simp only [perturbedEquations, he z (by linarith), zero_eval, sub_zero] at h1
    simp only [perturbedEquations, Pi.zero_apply, zero_eval, sub_zero]
    rw [← (hloc z (by linarith)).1]; exact h1
  · exact hbd z (by linarith [hfar z (ball_subset_closedBall hz)])

end CylinderFarField
end MonopoleEquations
