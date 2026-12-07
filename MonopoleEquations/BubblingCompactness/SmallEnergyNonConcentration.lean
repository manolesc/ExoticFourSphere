import MonopoleEquations.BubblingCompactness.ControlledBalls
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConcentrationSmallEnergy

theorem exists_bound_ball_quarter_of_integral_le [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] (C : ℕ → ℝ → ℝ) (K : ℝ) :
    ∃ ε₀ > 0, ∀ (ι : Type) (l : Filter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ) (U : Set RealFourSpace)
      (x : RealFourSpace) (R ρ : ℝ), IsControlledBall C l e j U x R K → 0 < ρ → ρ ≤ R →
      (∀ᶠ n in l, (∫ y in ball x ρ, j n 0 y) ≤ ε₀) →
      ∀ k, ∃ M, ∀ᶠ n in l, ∀ y ∈ ball x (ρ / 4), j n k y ≤ M := by
  obtain ⟨ε₀, C', hε₀, hC', hER⟩ := (Fact.out : SmallEnergyRegularity) K C
  refine ⟨ε₀, hε₀, ?_⟩
  intro ι l e j U x R ρ hG hρ hρR hsm k
  obtain ⟨κ0, hκ0⟩ := hG.eventually_jetDensityInequalities 0
  obtain ⟨κk, hκk⟩ := hG.eventually_jetDensityInequalities k
  obtain ⟨E, hE⟩ := hG.exists_eventually_integral_le
  obtain ⟨C'', hC'', hHR⟩ := (Fact.out : HigherJetRegularity) K C k
  set T := C' * (κ0 ^ 6 * (ρ / 2) ^ 2 + ε₀ / (ρ / 2) ^ 4) with hT
  set t := max κk (max 1 T) with ht
  refine ⟨C'' * t ^ 4 * (t + 1 / (ρ / 4)) ^ (2 * k), ?_⟩
  filter_upwards [hκ0, hκk, hG.eventually_frameBoundedOn, hE, hsm] with n h0 hk hfr hint hs
  have hsubR : ball x ρ ⊆ ball x R := ball_subset_ball hρR
  have hρ1 : ρ ≤ 1 := hρR.trans hG.radius_le_one
  have hTb : ∀ y ∈ ball x (ρ / 2), j n 0 y ≤ T := by
    intro y hy
    have hsub : ball y (ρ / 2) ⊆ ball x ρ :=
      ball_subset_ball' (by have := mem_ball.1 hy; linarith)
    have hB := jetDensityInequalities_mono h0 (hsub.trans hsubR) isOpen_ball le_rfl le_rfl
    have hI : IntegrableOn (j n 0) (ball y (ρ / 2)) := hint.1.mono_set (hsub.trans hsubR)
    have hle : (∫ z in ball y (ρ / 2), j n 0 z) ≤ ∫ z in ball x ρ, j n 0 z :=
      setIntegral_mono_set_of_nonneg hsub measurableSet_ball (hint.1.mono_set hsubR)
        (fun z hz => h0.nonneg 0 z (hsubR hz))
    have hmain := hER (e n) (j n) y (ρ / 2) κ0 (half_pos hρ) (by linarith)
      (frameBoundedOn_mono hfr (hsub.trans hsubR) le_rfl le_rfl) hB hI (hle.trans hs)
    refine hmain.trans ?_
    have hC0 : 0 ≤ C' := hC'.le
    have hd : (∫ z in ball y (ρ / 2), j n 0 z) / (ρ / 2) ^ 4 ≤ ε₀ / (ρ / 2) ^ 4 :=
      div_le_div_of_nonneg_right (hle.trans hs) (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hC0
  intro y hy
  have hsub : ball y (ρ / 4) ⊆ ball x (ρ / 2) :=
    ball_subset_ball' (by have := mem_ball.1 hy; linarith)
  have hsub2 : ball x (ρ / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hB : JetDensityInequalities C k (e n) (ball y (ρ / 4)) t (j n) :=
    jetDensityInequalities_mono hk (hsub.trans hsub2) isOpen_ball le_rfl (le_max_left _ _)
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hTt : T ≤ t ^ 4 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_self_pow₀ ht1 (by norm_num))
  exact hHR (e n) (j n) y (ρ / 4) t (by positivity) (by linarith)
    (frameBoundedOn_mono hfr (hsub.trans hsub2) (by norm_num) le_rfl) hB
    (fun z hz => (hTb z (hsub hz)).trans hTt)

theorem not_mem_concentrationSet_and_bounded_of_frequently_small [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] (C : ℕ → ℝ → ℝ) (K : ℝ) :
    ∃ ε₀ > 0, ∀ (ι : Type) (l : Ultrafilter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ)
      (U : Set RealFourSpace) (x : RealFourSpace) (R : ℝ), IsControlledBall C (l : Filter ι) e j U x R K →
      (∃ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), (∫ y in ball x ρ, j n 0 y) ≤ ε₀) →
      x ∉ concentrationSet (l : Filter ι) (fun n => j n 0) U ∧
        ∃ ρ > 0, ∀ k, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x ρ, j n k y ≤ M := by
  obtain ⟨ε₀, hε₀, hb⟩ := exists_bound_ball_quarter_of_integral_le C K
  refine ⟨ε₀, hε₀, ?_⟩
  intro ι l e j U x R hG hfr
  have hR : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 R := Ioo_mem_nhdsGT hG.radius_pos
  obtain ⟨ρ, hsm, hρ0, hρR⟩ := (hfr.and_eventually hR).exists
  have hk := hb ι l e j U x R ρ hG hρ0 hρR.le hsm
  refine ⟨?_, ρ / 4, by positivity, hk⟩
  obtain ⟨M, hM⟩ := hk 0
  obtain ⟨κ0, hκ0⟩ := hG.eventually_jetDensityInequalities 0
  have hsub : ball x (ρ / 4) ⊆ ball x R := ball_subset_ball (by linarith)
  exact not_mem_concentrationSet_of_bounded (ρ := ρ / 4) (M := M) (by positivity) (by
    filter_upwards [hM, hκ0] with n hn h0
    exact fun y hy => ⟨h0.nonneg 0 y (hsub hy), hn y hy⟩)

end ConcentrationSmallEnergy
end MonopoleEquations
