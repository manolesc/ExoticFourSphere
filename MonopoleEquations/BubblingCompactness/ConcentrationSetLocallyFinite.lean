import MonopoleEquations.BubblingCompactness.SmallEnergyNonConcentration
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConcentrationSmallEnergy

theorem frequently_integral_ball_le_of_not_eventually_lt {ι : Type} {l : Ultrafilter ι} {j : ι → ℕ → RealFourSpace → ℝ} {x : RealFourSpace} {ε : ℝ}
    (h : ¬ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ, j n 0 y) :
    ∃ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), (∫ y in ball x ρ, j n 0 y) ≤ ε :=
  (Filter.not_eventually.1 h).mono fun _ hρ =>
    (Ultrafilter.eventually_not.2 hρ).mono fun _ hn => not_lt.1 hn

end ConcentrationSmallEnergy

open ConcentrationSmallEnergy in
theorem concentrationSetLocallyFinite_of_regularity [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] [Fact ConcentrationSetFinite] : ConcentrationSetLocallyFinite := by
  intro ι l C e j U e' hb
  refine ⟨fun x hx => ?_, fun Q hQU hQ => ?_, fun x hx => ?_⟩
  · obtain ⟨R, K, hG⟩ := exists_isControlledBall_of_mem hb hx
    obtain ⟨ε₀, hε₀, hesc⟩ := not_mem_concentrationSet_and_bounded_of_frequently_small C K
    obtain ⟨E, hE⟩ := hG.exists_eventually_integral_le
    obtain ⟨κ0, hκ0⟩ := hG.eventually_jetDensityInequalities 0
    have hfin := (Fact.out : ConcentrationSetFinite) ι l (fun n => j n 0) (fun _ => ball x R) E ε₀ hε₀ (by
      filter_upwards [hE, hκ0] with n hn h0
      exact ⟨measurableSet_ball, hn.1, fun y hy => h0.nonneg 0 y hy, hn.2⟩)
    set F := {y | ∀ ρ > 0, ∀ᶠ n in (l : Filter ι), ε₀ < ∫ z in ball y ρ ∩ ball x R, j n 0 z}
    have hin : ball x (R / 2) ∩ concentrationSet (l : Filter ι) (fun n => j n 0) U ⊆ F := by
      rintro y ⟨hy, hyc⟩ ρ hρ
      by_contra hne
      have hsm : ∀ᶠ n in (l : Filter ι), (∫ z in ball y ρ ∩ ball x R, j n 0 z) ≤ ε₀ :=
        (Ultrafilter.eventually_not.2 hne).mono fun _ hn => not_lt.1 hn
      have hyx : dist y x < R / 2 := mem_ball.1 hy
      have hsub : ball y (R / 2) ⊆ ball x R := ball_subset_ball' (by linarith)
      have hGy : IsControlledBall C (l : Filter ι) e j U y (R / 2) K :=
        isControlledBall_mono hG (half_pos hG.radius_pos) (by linarith [hG.radius_pos]) hsub le_rfl
      have hev : ∀ᶠ ρ' in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι),
          (∫ z in ball y ρ', j n 0 z) ≤ ε₀ := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (half_pos hG.radius_pos))] with ρ' hρ'
        filter_upwards [hsm, hE, hκ0] with n hn hn' h0
        have hs1 : ball y ρ' ⊆ ball y ρ ∩ ball x R :=
          fun z hz => ⟨ball_subset_ball (hρ'.2.le.trans (min_le_left _ _)) hz,
            hsub (ball_subset_ball (hρ'.2.le.trans (min_le_right _ _)) hz)⟩
        exact (setIntegral_mono_set_of_nonneg hs1 (measurableSet_ball.inter measurableSet_ball)
          (hn'.1.mono_set inter_subset_right)
          (fun z hz => h0.nonneg 0 z hz.2)).trans hn
      exact (hesc ι l e j U y (R / 2) hGy hev.frequently).1 hyc
    have hcl : IsClosed (F \ {x}) := (hfin.subset sdiff_subset).isClosed
    have hxn : x ∈ (F \ {x})ᶜ := fun h => h.2 rfl
    obtain ⟨ρ1, hρ1, hρ1s⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hxn
    refine ⟨min ρ1 (R / 2), lt_min hρ1 (half_pos hG.radius_pos),
      (ball_subset_ball ((min_le_right _ _).trans (by linarith [hG.radius_pos]))).trans hG.ball_subset, ?_⟩
    rintro y ⟨hy, hyc⟩
    have hyF : y ∈ F := hin ⟨ball_subset_ball (min_le_right _ _) hy, hyc⟩
    have hy1 : y ∈ (F \ {x})ᶜ := hρ1s (ball_subset_ball (min_le_left _ _) hy)
    by_contra hne
    exact hy1 ⟨hyF, hne⟩
  · obtain ⟨K, hK⟩ := exists_isControlledBall_uniform_of_isCompact hb hQU hQ
    obtain ⟨ε₀, hε₀, hesc⟩ := not_mem_concentrationSet_and_bounded_of_frequently_small C K
    refine ⟨ε₀, hε₀, fun x ⟨hxQ, hxc⟩ => ?_⟩
    by_contra hne
    obtain ⟨R, hG⟩ := hK x hxQ
    exact (hesc ι l e j U x R hG (frequently_integral_ball_le_of_not_eventually_lt hne)).1 hxc
  · obtain ⟨R, K, hG⟩ := exists_isControlledBall_of_mem hb hx.1
    obtain ⟨ε₀, hε₀, hesc⟩ := not_mem_concentrationSet_and_bounded_of_frequently_small C K
    have hne : ¬ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), ε₀ < ∫ y in ball x ρ, j n 0 y :=
      fun h => hx.2 ⟨hx.1, ε₀, hε₀, h⟩
    exact (hesc ι l e j U x R hG (frequently_integral_ball_le_of_not_eventually_lt hne)).2

instance instFactConcentrationSetLocallyFinite
    [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] [Fact ConcentrationSetFinite] : Fact ConcentrationSetLocallyFinite :=
  ⟨concentrationSetLocallyFinite_of_regularity⟩

end MonopoleEquations
