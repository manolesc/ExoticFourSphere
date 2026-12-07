import MonopoleEquations.ExponentialDecay.WeightedGluedGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeGluing
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
lemma expBoundedOnLeftHalfPlane_mono {a s₀ : ℝ} {C C' : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (hC : ∀ j, C j ≤ C' j) :
    ExpBoundedOnLeftHalfPlane a s₀ C' f :=
  fun j w hw => (h j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)
lemma iteratedFDerivBoundedOn_mono {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : ℕ} {C C' : ℝ} {f : X → A}
    {S : Set X} (h : IteratedFDerivBoundedOn j C f S) (hC : C ≤ C') : IteratedFDerivBoundedOn j C' f S :=
  fun i hi x hx => (h i hi x hx).trans hC
lemma weightedL2BoundAwayFromOrigin_mono {d : ℝ} {j : ℕ} {C C' : ℝ} {f : ℂ → A} (h : WeightedL2BoundAwayFromOrigin d j C f) (hC : C ≤ C') : WeightedL2BoundAwayFromOrigin d j C' f :=
  ⟨h.1, h.2.trans hC⟩
end

lemma norm_exponentsAt_le (p : PlanarFieldEquations.ParameterPath) (x : ℝ) : ‖p.exponentsAt x‖ ≤ ‖p.exponentsStart‖ + ‖p.exponentsEnd - p.exponentsStart‖ := by
  simp only [ParameterPath.exponentsAt]
  have h0 := Real.smoothTransition.nonneg x
  have h1 := Real.smoothTransition.le_one x
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have := norm_nonneg (p.exponentsEnd - p.exponentsStart)
  nlinarith

end GaugeGluing
open PlanarFieldEquations GaugeGluing

theorem compactnessAlongPaths_holds [Fact UniformAPrioriBounds] [Fact ExistsInnerOuterGaugesWithBounds] [Fact ExistsUniformTransitionGaugeExtension] [Fact PuncturedDiscBoundsOfCylinderBounds] [Fact PerturbationCombinationSmallness]
    [Fact AdmissiblePerturbationOperations] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] : CompactnessAlongPaths := by
  intro t₀ t' ht₀ ht'
  obtain ⟨δ, hδ, hTG⟩ := (Fact.out : ExistsInnerOuterGaugesWithBounds) t₀ t' ht₀ ht'
  obtain ⟨M, hM⟩ := (Fact.out : UniformAPrioriBounds) t₀ t' ht₀ ht'
  obtain ⟨R₀, hR₀8, hR₀⟩ := hM δ hδ
  obtain ⟨d, hd, hTGd⟩ := hTG M
  refine ⟨R₀, by linarith, ?_⟩
  intro R₁ hR₁ R₂ N e he
  obtain ⟨ε, hε, hε1, hA⟩ := hR₀ R₁ hR₁ R₂ N e he
  refine ⟨ε, hε, ?_⟩
  intro p hp s l c hl hc
  have hR2 : 2 ≤ R₀ - 6 := by linarith
  obtain ⟨-, hK1, -⟩ := (Fact.out : PerturbationCombinationSmallness) R₁ R₂ (-Real.pi) N e he
  choose K hK using hK1
  obtain ⟨C, hC⟩ := hTGd (R₀ - 6) R₁ R₂ (‖p.exponentsStart‖ + ‖p.exponentsEnd - p.exponentsStart‖) K hR2 (by linarith)
  have hex := fun n => hC (p.tauAt (s n)) (p.exponentsAt (s n)) (linearCombination (l n) e) (c n) (hp.admissibleAt (s n))
    (norm_exponentsAt_le p _) ((Fact.out : AdmissiblePerturbationOperations).1 _ _ _ _ e (l n) he)
    (fun j => hK j (l n) (le_of_lt (lt_of_lt_of_le (hl n) hε1))) (hc n).1
    (hA _ _ _ _ (hp.admissibleAt (s n)) (hl n) (hc n)).1
    (fun z hz => (hA _ _ _ _ (hp.admissibleAt (s n)) (hl n) (hc n)).2 z (by
      simp only [openExterior, Set.mem_setOf_eq] at hz; linarith))
  choose gi go hgio using hex
  have hsub3 : puncturedPlane ∩ ball (0 : ℂ) (R₀ - 6 + 2) ⊆ puncturedPlane ∩ ball 0 (R₀ - 6 + 3) :=
    Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))
  obtain ⟨φ, k, ρ, Ck, hφ, hρ, hk⟩ := (Fact.out : ExistsUniformTransitionGaugeExtension) (R₀ - 6) gi go C (by linarith) (fun n => by
    obtain ⟨hgi, hgie, hgit, -, -, -, -, hgo, hgoe, hgot, -, hck⟩ := hgio n
    obtain ⟨C0, hC0⟩ := hgit 0
    exact ⟨isSmoothUnitaryGauge_mono hgi hsub3, isNegationEquivariant_mono hgie hsub3, tendsto_one_of_scaledDerivBoundNearOrigin hC0, hgo, hgoe, hgot, hck⟩)
  obtain ⟨Cin, hIn⟩ := (Fact.out : PuncturedDiscBoundsOfCylinderBounds) (‖p.exponentsStart‖ + ‖p.exponentsEnd - p.exponentsStart‖) (Real.log (R₀ - 6 + 2)) ρ
    (fun j => max (C j) (Ck j)) hρ (Real.log_pos (by linarith))
  refine ⟨φ, fun n => gluedGauge (R₀ - 6) (k n) (gi (φ n)) (go (φ n)), min (1 / 10) d,
    fun j => max (Cin j) (compactAnnulusIntegralConst (R₀ - 6 + 1) (min (1 / 10) d) (Cin j) + C j), hφ,
    lt_min (by norm_num) hd, fun n => ?_⟩
  obtain ⟨hgi, hgie, hgit, hAt, hcA, hcb, hcp, hgo, hgoe, hgot, hfar, hck⟩ := hgio (φ n)
  obtain ⟨hkG, hke, hk1, hkg, hkC⟩ := hk n
  refine ⟨weightedGauge_gluedGauge _ hR2 hρ hgi hgie hgit hgo hgoe (fun j => (hfar j).2) hkG hke hk1 hkg, fun j => ?_⟩
  have hgood := hp.admissibleAt (s (φ n))
  set τ := p.tauAt (s (φ n)) with hτdef
  set y := p.exponentsAt (s (φ n)) with hydef
  set c0 := c (φ n) with hc0def
  set R := R₀ - 6 with hRdef
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := hgood.mem_unitInterval
  obtain ⟨-, -, -, -, -, hτall, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨hsmZ, -, -, -, hmz1⟩ := hτall τ hτ
  obtain ⟨-, -, -, -, -, hcrefA, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨hcref, hcref1, -⟩ := hcrefA τ hτ y
  have hGF := (Fact.out : GaugeActionCoordFormulas)
  have hc0 : ContDiffOn ℝ ∞ c0 puncturedPlane := by
    have h1 := (hc (φ n)).1.weightedConfiguration.contDiffOn
    have h2 := h1.add hcref
    convert h2 using 1
    funext x; simp [hτdef, hydef, hc0def]
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hG := isSmoothUnitaryGauge_gluedGauge hR0 hgi hgo hkG hkg
  set U1 := puncturedPlane ∩ ball (0 : ℂ) (R + 3)
  set U2 := puncturedPlane ∩ ball (0 : ℂ) (R + 3 / 2)
  have hU1 : IsOpen U1 := isOpen_puncturedPlane.inter isOpen_ball
  have hU2 : IsOpen U2 := isOpen_puncturedPlane.inter isOpen_ball
  have hU21 : U2 ⊆ U1 := Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have sm1 : (warpedMetric τ).IsSmoothPositiveOn U1 := warpedMetric_isSmoothPositiveOn_mono hsmZ hU1 Set.inter_subset_left
  have hsmU₂ : (warpedMetric τ).IsSmoothPositiveOn U2 := warpedMetric_isSmoothPositiveOn_mono hsmZ hU2 Set.inter_subset_left
  have hcgi : ContDiffOn ℝ ∞ (planarGaugeAction (warpedMetric τ) (gi (φ n)) c0) U1 :=
    (hGF _ _ sm1 _ hgi c0 (hc0.mono Set.inter_subset_left)).1
  have hcomp : ∀ z ∈ U2, planarGaugeAction (warpedMetric τ) (k n * gi (φ n)) c0 z =
      planarGaugeAction (warpedMetric τ) (k n) (planarGaugeAction (warpedMetric τ) (gi (φ n)) c0) z :=
    (hGF _ _ hsmU₂ _ (isSmoothUnitaryGauge_mono hkG Set.inter_subset_right) c0 (hc0.mono Set.inter_subset_left)).2.1 _
      (isSmoothUnitaryGauge_mono hgi hU21)
  have hev : ∀ z ∈ U2, (planarGaugeAction (warpedMetric τ) (gluedGauge R (k n) (gi (φ n)) (go (φ n))) c0 - referenceConfiguration τ y) =ᶠ[𝓝 z]
      (planarGaugeAction (warpedMetric τ) (k n) (planarGaugeAction (warpedMetric τ) (gi (φ n)) c0) - referenceConfiguration τ y) := by
    intro z hz
    filter_upwards [hU2.mem_nhds hz] with x hx
    have hx2 : ‖x‖ < R + 3 / 2 := by
      have := hx.2; rw [mem_ball, dist_zero_right] at this; exact this
    simp only [Pi.sub_apply]
    rw [gaugeAction_congr_of_eventuallyEq _ _ (gluedGauge_eventuallyEq_of_norm_lt hx2), hcomp x hx]
  have hB := hIn τ hτ y (planarGaugeAction (warpedMetric τ) (gi (φ n)) c0) (k n) (R + 3 / 2) (norm_exponentsAt_le p _) (by linarith)
    (by rw [Real.exp_log (by linarith)]; linarith) (hcgi.mono hU21) hkG hk1
    (fun j => iteratedFDerivBoundedOn_mono (hkC j) (le_max_right _ _))
    (fun w hw => hAt w (by
      simp only [leftHalfPlane, Set.mem_setOf_eq] at hw ⊢
      exact lt_of_lt_of_le hw (Real.log_le_log (by linarith) (by linarith))))
    (expBoundedOnLeftHalfPlane_mono hcA fun j => le_max_left _ _) (expBoundedOnLeftHalfPlane_mono hcb fun j => le_max_left _ _)
    (expBoundedOnLeftHalfPlane_mono hcp fun j => le_max_left _ _) j
  obtain ⟨hB1, hB2, hB3, hB4, -⟩ := hB
  have hev' : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → (planarGaugeAction (warpedMetric τ) (k n) (planarGaugeAction (warpedMetric τ) (gi (φ n)) c0) - referenceConfiguration τ y)
      =ᶠ[𝓝 z] (planarGaugeAction (warpedMetric τ) (gluedGauge R (k n) (gi (φ n)) (go (φ n))) c0 - referenceConfiguration τ y) := fun z hz hz1 =>
    (hev z ⟨mem_puncturedPlane_iff.2 hz, by rw [mem_ball, dist_zero_right]; linarith⟩).symm
  have hd' : min (1 / 10) d ≤ 1 / 10 := min_le_left _ _
  have hkap : 2 / 3 ≤ coneExponent τ := by simp only [coneExponent]; linarith [hτ.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine scaledDerivBoundNearOrigin_mono (scaledDerivBoundNearOrigin_congr hB1 fun z hz hz1 => (hev' z hz hz1).mono fun x hx => by simp only [hx])
      (by linarith) (le_max_left _ _)
  · refine scaledDerivBoundNearOrigin_mono (scaledDerivBoundNearOrigin_congr hB2 fun z hz hz1 => (hev' z hz hz1).mono fun x hx => by simp only [hx])
      (by linarith) (le_max_left _ _)
  · refine scaledDerivBoundNearOrigin_mono (scaledDerivBoundNearOrigin_congr hB3 fun z hz hz1 => (hev' z hz hz1).mono fun x hx => by simp only [hx])
      (by linarith) (le_max_left _ _)
  · have hvv : ContDiffOn ℝ ∞ (planarGaugeAction (warpedMetric τ) (gluedGauge R (k n) (gi (φ n)) (go (φ n))) c0 - referenceConfiguration τ y) puncturedPlane :=
      (hGF _ _ hsmZ _ hG c0 hc0).1.sub hcref
    refine weightedL2BoundAwayFromOrigin_mono (weightedL2BoundAwayFromOrigin_of_eq_outside_ball hvv (R' := R + 1) (d' := d) (by linarith) (min_le_right _ _) ?_ ?_
      (hfar j).1) (le_max_right _ _)
    · intro z hz1 hz2
      have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz1; linarith
      have hzU : z ∈ U2 := ⟨mem_puncturedPlane_iff.2 hz0, by rw [mem_ball, dist_zero_right]; linarith⟩
      rw [iteratedFDerivNorm_congr_of_eventuallyEq (hev z hzU) j]
      exact hB4 j le_rfl z ⟨by simp only [closedExterior, Set.mem_setOf_eq]; exact hz1,
        by rw [mem_ball, dist_zero_right]; linarith⟩
    · intro z hz
      have h1 : 1 ≤ ‖z‖ := by linarith
      obtain ⟨hσ, hP, hQ⟩ := (hmz1 z).1 h1
      simp only [Pi.sub_apply]
      rw [gaugeAction_congr_of_eventuallyEq _ _ (gluedGauge_eventuallyEq_of_lt_norm hR0 hgi hkg hz),
        gaugeAction_congr_metric (m' := hyperbolicPlaneProductMetric) _ _ (by rw [hσ]; rfl) (by rw [hP]; rfl) (by rw [hQ]; rfl), hcref1 z h1]

instance instFactPerturbedSolutionCompact
    [Fact UniformAPrioriBounds] [Fact ExistsInnerOuterGaugesWithBounds] [Fact ExistsUniformTransitionGaugeExtension] [Fact PuncturedDiscBoundsOfCylinderBounds] [Fact PerturbationCombinationSmallness]
    [Fact AdmissiblePerturbationOperations] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderChartProperties] : Fact CompactnessAlongPaths :=
  ⟨compactnessAlongPaths_holds⟩

end MonopoleEquations
