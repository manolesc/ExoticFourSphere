import MonopoleEquations.ExponentialDecay.GaugePatchingExteriorGauge
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

variable {R ρ : ℝ} {K : ℕ → ℝ} {hs : ℕ → ℂ → GaugeAmbientAlgebra 2 2} {H0 kN : ℂ → GaugeAmbientAlgebra 2 2}

theorem closedAnnulus_subset_exteriorAnnulus (_hR : 0 ≤ R) : closedAnnulus R ⊆ exteriorAnnulus R := fun z hz => by
  have h1 : R + 1 / 2 ≤ ‖z‖ := hz.1
  have h2 : ‖z‖ ≤ R + 3 / 2 := hz.2
  exact ⟨show R < ‖z‖ by linarith, by simp; linarith⟩

theorem exists_bound_iteratedFDeriv_on_closedBall (H : GaugePatchingHypotheses R ρ K hs H0 kN) (i : ℕ) :
    ∃ C, ∀ z ∈ closedBall (0 : ℂ) (R + 3 / 2), ‖iteratedFDeriv ℝ i kN z‖ ≤ C := by
  have hc := H.isSmoothUnitaryGauge_interpolant.contDiffOn.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
    isOpen_ball.uniqueDiffOn
  have hsub : closedBall (0 : ℂ) (R + 3 / 2) ⊆ ball 0 (R + 2) := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R + 3 / 2)).exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨C, fun z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i isOpen_ball (hsub hz)]
  exact hC z hz

def compactPairNeighborhood (R : ℝ) (H0 : ℂ → GaugeAmbientAlgebra 2 2) : Set (ℂ × GaugeAmbientAlgebra 2 2) :=
  (fun q : ℂ × GaugeAmbientAlgebra 2 2 => (q.1, q.2 + H0 q.1)) '' (closedAnnulus R ×ˢ closedBall 0 (1 / 4))

variable [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem isCompact_compactPairNeighborhood_subset_and_mem (H : GaugePatchingHypotheses R ρ K hs H0 kN) :
    IsCompact (compactPairNeighborhood R H0) ∧ compactPairNeighborhood R H0 ⊆ interpolationDomain R H0 ∧ ∀ n, ∀ z ∈ overlapAnnulus R, (z, hs n z) ∈ compactPairNeighborhood R H0 := by
  have hR : 0 ≤ R := by linarith [H.one_le_radius]
  have hHc : ContinuousOn H0 (closedAnnulus R) := H.isSmoothUnitaryGauge_reference.contDiffOn.continuousOn.mono (closedAnnulus_subset_exteriorAnnulus hR)
  refine ⟨?_, ?_, ?_⟩
  · refine ((isCompact_closedAnnulus R).prod (isCompact_closedBall 0 _)).image_of_continuousOn ?_
    exact continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add
      (hHc.comp continuous_fst.continuousOn fun q hq => hq.1))
  · rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩
    have hA := closedAnnulus_subset_exteriorAnnulus hR hz
    refine ⟨hA, interpolatedTransition_mem_unitaryThickening R H0 (H.isSmoothUnitaryGauge_reference.mem_unitary z hA) ?_⟩
    simpa using hb
  · intro n z hz
    refine ⟨(z, hs n z - H0 z), ⟨(mem_inter_of_mem_overlapAnnulus hz).2, ?_⟩, by simp⟩
    simpa using (H.norm_sub_reference_lt_on_closedAnnulus n z (mem_inter_of_mem_overlapAnnulus hz).2).le

theorem exists_bound_iteratedFDerivWithin_normalizedInterpolatedGauge (H : GaugePatchingHypotheses R ρ K hs H0 kN) (i : ℕ) :
    ∃ C, ∀ p ∈ compactPairNeighborhood R H0, ‖iteratedFDerivWithin ℝ i (normalizedInterpolatedGauge R kN H0) (interpolationDomain R H0) p‖ ≤ C := by
  obtain ⟨hSc, hSO, -⟩ := isCompact_compactPairNeighborhood_subset_and_mem H
  have hc := (contDiffOn_normalizedInterpolatedGauge H.isSmoothUnitaryGauge_reference H.isSmoothUnitaryGauge_interpolant).continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
    (isOpen_interpolationDomain H.isSmoothUnitaryGauge_reference).uniqueDiffOn
  exact hSc.exists_bound_of_continuousOn (hc.mono hSO)

theorem exists_uniform_bound_iteratedFDerivWithin_comp_graph (H : GaugePatchingHypotheses R ρ K hs H0 kN) (i : ℕ) : ∃ C, ∀ n, ∀ z ∈ overlapAnnulus R,
    ‖iteratedFDerivWithin ℝ i (normalizedInterpolatedGauge R kN H0 ∘ fun z => (z, hs n z)) (overlapAnnulus R) z‖ ≤ C := by
  obtain ⟨CΨ, hCΨ⟩ := exists_bound_forall_le_of_monotone (fun i C => ∀ p ∈ compactPairNeighborhood R H0,
    ‖iteratedFDerivWithin ℝ i (normalizedInterpolatedGauge R kN H0) (interpolationDomain R H0) p‖ ≤ C)
    (fun i C C' hle h p hp => (h p hp).trans hle) i (fun i' _ => exists_bound_iteratedFDerivWithin_normalizedInterpolatedGauge H i')
  obtain ⟨-, -, hSp⟩ := isCompact_compactPairNeighborhood_subset_and_mem H
  set D := max 1 (K i)
  refine ⟨(Nat.factorial i : ℝ) * CΨ * D ^ i, fun n z hz => ?_⟩
  refine norm_iteratedFDerivWithin_comp_le (contDiffOn_normalizedInterpolatedGauge H.isSmoothUnitaryGauge_reference H.isSmoothUnitaryGauge_interpolant) (contDiffOn_prodMk_overlapAnnulus H n)
    (by exact_mod_cast le_top) (isOpen_interpolationDomain H.isSmoothUnitaryGauge_reference).uniqueDiffOn (isOpen_overlapAnnulus R).uniqueDiffOn
    (fun w hw => mk_mem_interpolationDomain H n hw) hz (fun i' hi' => hCΨ i' hi' _ (hSp n z hz)) ?_
  intro i' h1 hi'
  have hsm : ContDiffOn ℝ ∞ (hs n) (overlapAnnulus R) := (H.isSmoothUnitaryGauge_seq n).contDiffOn.mono fun _ hw => (mem_inter_of_mem_overlapAnnulus hw).1
  refine (norm_iteratedFDerivWithin_graph_le_max (isOpen_overlapAnnulus R) hsm hz i' h1).trans ?_
  have hzK : z ∈ closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4) := by
    have a1 : R + 1 / 2 < ‖z‖ := hz.1
    have a2 : ‖z‖ < R + 3 / 2 := by simpa using hz.2
    exact ⟨show R + 1 / 4 ≤ ‖z‖ by linarith, by simp; linarith⟩
  have hb := H.iteratedFDerivBoundedOn_seq n i i' hi' z hzK
  calc max 1 ‖iteratedFDeriv ℝ i' (hs n) z‖ ≤ D := max_le_max le_rfl hb
    _ ≤ D ^ i' := le_self_pow₀ (le_max_left _ _) (by omega)

theorem norm_iteratedFDeriv_interpolatedGaugeOnExterior_le (H : GaugePatchingHypotheses R ρ K hs H0 kN) (i : ℕ) : ∃ C, ∀ n, ∀ z ∈ ball (0 : ℂ) (R + 3 / 2),
    ‖iteratedFDeriv ℝ i (interpolatedGaugeOnExterior R kN H0 (hs n)) z‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := exists_bound_iteratedFDeriv_on_closedBall H i
  obtain ⟨C₂, h₂⟩ := exists_uniform_bound_iteratedFDerivWithin_comp_graph H i
  refine ⟨max C₁ C₂, fun n z hz => ?_⟩
  by_cases hzr : ‖z‖ < R + 5 / 8
  · have he : interpolatedGaugeOnExterior R kN H0 (hs n) =ᶠ[𝓝 z] kN :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (R + 5 / 8) by simpa using hzr))
        fun w hw => interpolatedGaugeOnExterior_eq_of_norm_lt H n (by simpa using hw)
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (h₁ z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  · have hAP : z ∈ overlapAnnulus R := ⟨show R + 1 / 2 < ‖z‖ by linarith, hz⟩
    have he : interpolatedGaugeOnExterior R kN H0 (hs n) =ᶠ[𝓝 z] (normalizedInterpolatedGauge R kN H0 ∘ fun z => (z, hs n z)) :=
      Filter.eventually_of_mem ((isOpen_overlapAnnulus R).mem_nhds hAP) fun w hw => interpolatedGaugeOnExterior_eq_of_mem_overlapAnnulus n hw
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen i (isOpen_overlapAnnulus R) hAP]
    exact (h₂ n z hAP).trans (le_max_right _ _)

theorem iteratedFDerivBoundedOn_interpolatedGaugeOnExterior (H : GaugePatchingHypotheses R ρ K hs H0 kN) : ∃ C : ℕ → ℝ, ∀ n j,
    IteratedFDerivBoundedOn j (C j) (interpolatedGaugeOnExterior R kN H0 (hs n)) (ball 0 (R + 3 / 2)) := by
  have h : ∀ j, ∃ C, ∀ i ≤ j, ∀ n, ∀ z ∈ ball (0 : ℂ) (R + 3 / 2),
      ‖iteratedFDeriv ℝ i (interpolatedGaugeOnExterior R kN H0 (hs n)) z‖ ≤ C := fun j =>
    exists_bound_forall_le_of_monotone (fun i C => ∀ n, ∀ z ∈ ball (0 : ℂ) (R + 3 / 2), ‖iteratedFDeriv ℝ i (interpolatedGaugeOnExterior R kN H0 (hs n)) z‖ ≤ C)
      (fun i C C' hle h n z hz => (h n z hz).trans hle) j (fun i _ => norm_iteratedFDeriv_interpolatedGaugeOnExterior_le H i)
  choose C hC using h
  exact ⟨C, fun n j i hi z hz => hC j i hi n z hz⟩

end AnnulusGaugePatching
end MonopoleEquations
