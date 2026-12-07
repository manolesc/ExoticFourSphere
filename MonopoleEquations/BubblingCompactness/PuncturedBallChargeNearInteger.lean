import MonopoleEquations.BubblingCompactness.AnnulusStepFunction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open PiecewisePotentialGluing

theorem puncturedBallCharacteristicIntegralNearInteger_of_cutoff [Fact AnnulusCutoffToPureGauge] [Fact FlatChargeIntegrality] : PuncturedBallCharacteristicIntegralNearInteger := by
  intro r s
  obtain ⟨C0, ε0, hC0, hε0, hcut⟩ := (Fact.out : AnnulusCutoffToPureGauge) r s
  set vol := volume.real (ball (0 : RealFourSpace) 1) with hvol
  set N := (Fintype.card (GaugeAlgebraBasisIndex r s) : ℝ) with hN
  have hvol₀ : 0 ≤ vol := measureReal_nonneg
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set K0 := 24 * N * C0 ^ 2 * (81 / 16) * vol with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨K0 + 1, ε0, by positivity, hε0, ?_⟩
  intro J _ A x₀ ρ δ p σ δ' hρ hδ hj hsub hdisj hA hFo hFj f
  have hσ : ∀ j, 0 < σ j := fun j => (hj j).1
  set D := ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2) with hD
  obtain ⟨go, Ao, hgo, hAo, hbo, hEo⟩ := hcut A x₀ ρ δ true hρ hδ
    (hA.mono (outer_annulus_subset_ball_diff_iUnion hρ hσ hsub)) hFo
  simp only [if_true] at hEo
  obtain ⟨hEo1, hEo2⟩ := hEo
  have hin : ∀ j, ∃ (g : RealFourSpace → GaugeAmbientAlgebra r s) (A' : GaugePotential r s), IsSmoothUnitaryOn g (annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) ∧
      ContDiffOn ℝ ∞ A' (annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) ∧
      (∀ x ∈ annulus (p j) (2 * σ j / 3) (3 * σ j / 2), ∀ a b,
        ‖fieldStrength Frame.flat A' x a b‖ ≤ C0 * δ' j / σ j ^ 2) ∧
      EqOn A' A (annulus (p j) (9 * σ j / 10) (3 * σ j / 2)) ∧
      EqOn A' (gaugeTransform Frame.flat g 0) (annulus (p j) (2 * σ j / 3) (4 * σ j / 5)) := by
    intro j
    obtain ⟨g, A', h1, h2, h3, h4⟩ := hcut A (p j) (σ j) (δ' j) false (hσ j) (hj j).2
      (hA.mono (inner_annulus_subset_ball_diff_iUnion hρ hσ hsub hdisj j)) (hFj j)
    simp only [Bool.false_eq_true, if_false] at h4
    exact ⟨g, A', h1, h2, fun x hx => (h3 x hx).1, h4.1, h4.2⟩
  choose gj Aj hgj hAj hbj hEj1 hEj2 using hin
  set Ag : GaugePotential r s := piecewiseOnBalls x₀ ρ p σ Ao Aj A with hAg
  set gg : RealFourSpace → GaugeAmbientAlgebra r s := piecewiseOnBalls x₀ ρ p σ go gj (fun _ => 1) with hgg
  set Ω := ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3) with hΩdef
  set K := closedBall x₀ (5 * ρ / 4) \ ⋃ j, ball (p j) (4 * σ j / 5) with hKdef
  set Z := ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j) with hZdef
  have hΩ : IsOpen Ω := isOpen_ball_diff_iUnion_closedBall _ _ _ _
  have hZo : IsOpen Z := isOpen_ball_diff_iUnion_closedBall _ _ _ _
  have hKc : IsCompact K := isCompact_closedBall_diff_iUnion_ball _ _ _ _
  have hKΩ : K ⊆ Ω := closedBall_diff_iUnion_ball_subset_widened hρ hσ
  have hZΩ : Z ⊆ Ω := ball_diff_iUnion_closedBall_subset_widened hρ hσ
  have eOut : EqOn Ag Ao (annulus x₀ (2 * ρ / 3) (3 * ρ / 2)) := piecewiseOnBalls_eqOn_outer_annulus_of_eqOn hρ hσ hsub Ao Aj A hEo1
  have eIn : ∀ j, EqOn Ag (Aj j) (annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) := fun j =>
    piecewiseOnBalls_eqOn_inner_annulus_of_eqOn hρ hσ hsub hdisj Ao Aj A j (hEj1 j)
  have eZ : EqOn Ag A Z := piecewiseOnBalls_eqOn_ball_diff_iUnion Ao Aj A
  have hAgsm : ContDiffOn ℝ ∞ Ag Ω := by
    refine contDiffOn_of_locally_eqOn fun x hx => ?_
    rcases mem_annuli_or_mem_base_of_mem hρ hσ hx with h | ⟨j, h⟩ | h
    · exact ⟨_, Ao, isOpen_annulus _ _ _, h, hAo, eOut⟩
    · exact ⟨_, Aj j, isOpen_annulus _ _ _, h, hAj j, eIn j⟩
    · exact ⟨Z, A, hZo, h, hA.mono (ball_diff_iUnion_closedBall_subset_closedBall_diff.trans (closedBall_diff_iUnion_ball_subset_double hρ hσ)), eZ⟩
  have gFar : EqOn gg go {x | ρ ≤ dist x x₀} := piecewiseOnBalls_eqOn_of_le_dist go gj (fun _ => 1)
  have gBall : ∀ j, EqOn gg (gj j) (ball (p j) (σ j)) := fun j =>
    piecewiseOnBalls_eqOn_ball hρ hσ hsub hdisj go gj (fun _ => 1) j
  have annF_sub : annulus x₀ (5 * ρ / 4) (3 * ρ / 2) ⊆ {x | ρ ≤ dist x x₀} := fun x hx => by
    rw [mem_annulus] at hx; show ρ ≤ dist x x₀; linarith
  have annF_sub' : annulus x₀ (5 * ρ / 4) (3 * ρ / 2) ⊆ annulus x₀ (2 * ρ / 3) (3 * ρ / 2) := fun x hx => by
    rw [mem_annulus] at hx ⊢; constructor <;> linarith
  have annJ_sub : ∀ j, annulus (p j) (2 * σ j / 3) (4 * σ j / 5) ⊆ ball (p j) (σ j) := fun j x hx => by
    rw [mem_annulus] at hx; rw [mem_ball]; linarith [hσ j]
  have annJ_sub' : ∀ j, annulus (p j) (2 * σ j / 3) (4 * σ j / 5) ⊆ annulus (p j) (2 * σ j / 3) (3 * σ j / 2) :=
    fun j x hx => by rw [mem_annulus] at hx ⊢; constructor <;> linarith [hσ j]
  have hgu : IsSmoothUnitaryOn gg (Ω \ K) := by
    refine ⟨contDiffOn_of_locally_eqOn fun x hx => ?_, fun x hx => ?_⟩
    · rcases mem_annuli_of_mem_diff_closedBall_diff hx with h | ⟨j, h⟩
      · exact ⟨_, go, isOpen_annulus _ _ _, h, hgo.contDiffOn.mono annF_sub', gFar.mono annF_sub⟩
      · exact ⟨_, gj j, isOpen_annulus _ _ _, h, (hgj j).contDiffOn.mono (annJ_sub' j),
          (gBall j).mono (annJ_sub j)⟩
    · rcases mem_annuli_of_mem_diff_closedBall_diff hx with h | ⟨j, h⟩
      · rw [gFar (annF_sub h)]; exact hgo.mem_unitary x (annF_sub' h)
      · rw [gBall j (annJ_sub j h)]; exact (hgj j).mem_unitary x (annJ_sub' j h)
  have heq : EqOn Ag (gaugeTransform Frame.flat gg 0) (Ω \ K) := by
    intro x hx
    rcases mem_annuli_of_mem_diff_closedBall_diff hx with h | ⟨j, h⟩
    · have hev : gg =ᶠ[𝓝 x] go :=
        eventuallyEq_of_mem ((isOpen_annulus _ _ _).mem_nhds h) (gFar.mono annF_sub)
      rw [gaugeTransform_eq_of_eventuallyEq Frame.flat 0 hev, eOut (annF_sub' h)]
      exact hEo2 h
    · have hev : gg =ᶠ[𝓝 x] gj j :=
        eventuallyEq_of_mem ((isOpen_annulus _ _ _).mem_nhds h) ((gBall j).mono (annJ_sub j))
      rw [gaugeTransform_eq_of_eventuallyEq Frame.flat 0 hev, eIn j (annJ_sub' j h)]
      exact hEj2 j h
  obtain ⟨n, hnR, hn⟩ := (Fact.out : FlatChargeIntegrality) r s Ω K Ag gg f hΩ hKc hKΩ hAgsm hgu heq
  refine ⟨n, hnR, ?_⟩
  rw [← hn]
  have hcw : EqOn (flatTopologicalChargeDensity f A) (flatTopologicalChargeDensity f Ag) Z := fun x hx => by
    have hev : Ag =ᶠ[𝓝 x] A := eventuallyEq_of_mem (hZo.mem_nhds hx) eZ
    unfold flatTopologicalChargeDensity; rw [fieldStrength_eq_of_eventuallyEq Frame.flat hev]
  rw [setIntegral_congr_fun hZo.measurableSet hcw]
  set c0 : ℝ := 24 * N * (C0 * δ / ρ ^ 2) ^ 2 with hc0def
  set c : J → ℝ := fun j => 24 * N * (C0 * δ' j / σ j ^ 2) ^ 2 with hcdef
  have hc0 : 0 ≤ c0 := by positivity
  have hcj : ∀ j, 0 ≤ c j := fun j => by positivity
  have hcont : ContinuousOn (flatTopologicalChargeDensity f Ag) Ω := continuousOn_flatTopologicalChargeDensity hΩ hAgsm f
  have hiZ : IntegrableOn (flatTopologicalChargeDensity f Ag) Z := by
    have h1 : IntegrableOn (flatTopologicalChargeDensity f A) (closedBall x₀ ρ \ ⋃ j, ball (p j) (σ j)) :=
      ((continuousOn_flatTopologicalChargeDensity (isOpen_ball_diff_iUnion_closedBall _ _ _ _) hA f).mono (closedBall_diff_iUnion_ball_subset_double hρ hσ)).integrableOn_compact
        (isCompact_closedBall_diff_iUnion_ball _ _ _ _)
    exact (h1.mono_set ball_diff_iUnion_closedBall_subset_closedBall_diff).congr_fun hcw hZo.measurableSet
  have hb : ∀ x ∈ Ω \ Z, |flatTopologicalChargeDensity f Ag x| ≤
      annulusStepFunction x₀ (2 * ρ / 3) (3 * ρ / 2) p (fun j => 2 * σ j / 3) (fun j => 3 * σ j / 2) c0 c x := by
    intro x hx
    rcases mem_annuli_of_mem_diff_ball_diff hρ hσ hx with h | ⟨j, h⟩
    · have hev : Ag =ᶠ[𝓝 x] Ao := eventuallyEq_of_mem ((isOpen_annulus _ _ _).mem_nhds h) eOut
      unfold flatTopologicalChargeDensity; rw [fieldStrength_eq_of_eventuallyEq Frame.flat hev]
      exact (abs_topologicalChargeDensity_le f _ _ (hbo x h).1).trans (le_annulusStepFunction_of_mem_outer hc0 hcj h)
    · have hev : Ag =ᶠ[𝓝 x] Aj j := eventuallyEq_of_mem ((isOpen_annulus _ _ _).mem_nhds h) (eIn j)
      unfold flatTopologicalChargeDensity; rw [fieldStrength_eq_of_eventuallyEq Frame.flat hev]
      exact (abs_topologicalChargeDensity_le f _ _ (hbj j x h)).trans (le_annulusStepFunction_of_mem_inner (j := j) hc0 hcj h)
  obtain ⟨_, hest⟩ := integrableOn_and_abs_setIntegral_sub_le hΩ.measurableSet hZo.measurableSet hZΩ hcont hiZ (integrable_annulusStepFunction _ _ _ _ _ _ _ _)
    (annulusStepFunction_nonneg hc0 hcj) hb
  refine hest.trans ?_
  rw [integral_annulusStepFunction]
  have h1 : volume.real (annulus x₀ (2 * ρ / 3) (3 * ρ / 2)) * c0 ≤ K0 * δ ^ 2 := by
    calc _ ≤ (3 * ρ / 2) ^ 4 * vol * c0 :=
          mul_le_mul_of_nonneg_right (measureReal_annulus_le _ _ (by positivity)) hc0
      _ = K0 * δ ^ 2 := by
          rw [hc0def, hK0]; field_simp; ring
  have h2 : ∀ j, volume.real (annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) * c j ≤ K0 * δ' j ^ 2 := by
    intro j
    have hs := (hσ j).ne'
    calc _ ≤ (3 * σ j / 2) ^ 4 * vol * c j :=
          mul_le_mul_of_nonneg_right (measureReal_annulus_le _ _ (by linarith [hσ j])) (hcj j)
      _ = K0 * δ' j ^ 2 := by
          rw [hcdef, hK0]; field_simp; ring
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  rw [← Finset.mul_sum] at h3
  have hs0 : 0 ≤ δ ^ 2 + ∑ j, δ' j ^ 2 := by positivity
  nlinarith

instance instFactPuncturedBallCharacteristicIntegralNearInteger [Fact AnnulusCutoffToPureGauge] [Fact FlatChargeIntegrality] : Fact PuncturedBallCharacteristicIntegralNearInteger :=
  ⟨puncturedBallCharacteristicIntegralNearInteger_of_cutoff⟩

end MonopoleEquations
