import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
import MonopoleEquations.BubblingCompactness.ControlledBalls
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConcentrationFiniteness
open ConcentrationSmallEnergy

theorem exists_bound_ball_half_of_integral_le [Fact SmallEnergyRegularity] [Fact JetInequalitiesRestrictLocalLimit] (C : ℕ → ℝ → ℝ) (K : ℝ) :
    ∃ ε₀ > 0, ∀ (ι : Type) (l : Filter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ) (U : Set RealFourSpace)
      (x : RealFourSpace) (R ρ : ℝ), IsControlledBall C l e j U x R K → 0 < ρ → ρ ≤ R →
      (∀ᶠ n in l, (∫ y in ball x ρ, j n 0 y) ≤ ε₀) →
      ∃ M, ∀ᶠ n in l, ∀ y ∈ ball x (ρ / 2), j n 0 y ≤ M := by
  obtain ⟨ε₀, C', hε₀, hC', hER⟩ := (Fact.out : SmallEnergyRegularity) K C
  refine ⟨ε₀, hε₀, ?_⟩
  intro ι l e j U x R ρ hG hρ hρR hsm
  obtain ⟨κ0, hκ0⟩ := hG.eventually_jetDensityInequalities 0
  obtain ⟨E, hE⟩ := hG.exists_eventually_integral_le
  refine ⟨C' * (κ0 ^ 6 * (ρ / 2) ^ 2 + ε₀ / (ρ / 2) ^ 4), ?_⟩
  filter_upwards [hκ0, hG.eventually_frameBoundedOn, hE, hsm] with n h0 hfr hint hs
  have hsubR : ball x ρ ⊆ ball x R := ball_subset_ball hρR
  have hρ1 : ρ ≤ 1 := hρR.trans hG.radius_le_one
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
  have hd : (∫ z in ball y (ρ / 2), j n 0 z) / (ρ / 2) ^ 4 ≤ ε₀ / (ρ / 2) ^ 4 :=
    div_le_div_of_nonneg_right (hle.trans hs) (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hC'.le

theorem not_mem_concentrationSet_of_frequently_integral_le [Fact SmallEnergyRegularity] [Fact JetInequalitiesRestrictLocalLimit] (C : ℕ → ℝ → ℝ) (K : ℝ) :
    ∃ ε₀ > 0, ∀ (ι : Type) (l : Ultrafilter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ)
      (U : Set RealFourSpace) (x : RealFourSpace) (R : ℝ), IsControlledBall C (l : Filter ι) e j U x R K →
      (∃ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), (∫ y in ball x ρ, j n 0 y) ≤ ε₀) →
      x ∉ concentrationSet (l : Filter ι) (fun n => j n 0) U := by
  obtain ⟨ε₀, hε₀, hb⟩ := exists_bound_ball_half_of_integral_le C K
  refine ⟨ε₀, hε₀, ?_⟩
  intro ι l e j U x R hG hfr
  have hR : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 R := Ioo_mem_nhdsGT hG.radius_pos
  obtain ⟨ρ, hsm, hρ0, hρR⟩ := (hfr.and_eventually hR).exists
  obtain ⟨M, hM⟩ := hb ι l e j U x R ρ hG hρ0 hρR.le hsm
  obtain ⟨κ0, hκ0⟩ := hG.eventually_jetDensityInequalities 0
  have hsub : ball x (ρ / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  exact not_mem_concentrationSet_of_bounded (ρ := ρ / 2) (M := M) (by positivity) (by
    filter_upwards [hM, hκ0] with n hn h0
    exact fun y hy => ⟨h0.nonneg 0 y (hsub hy), hn y hy⟩)

theorem exists_isControlledBall_of_frameBound [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {C : ℕ → ℝ → ℝ} {l : Filter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {e' : Frame} {K : ℝ} (hb : JetDensityFamily C l e j U e')
    (hK : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, FrameBoundedOn (e n) (ball x ρ) 2 K) {x : RealFourSpace} (hx : x ∈ U) :
    ∃ R, IsControlledBall C l e j U x R K := by
  obtain ⟨R, K', hG⟩ := exists_isControlledBall_of_mem hb hx
  obtain ⟨ρ, hρ, hfr⟩ := hK x hx
  have hG' : IsControlledBall C l e j U x (min R ρ) K' :=
    isControlledBall_mono hG (lt_min hG.radius_pos hρ) (min_le_left _ _)
      (ball_subset_ball (min_le_left _ _)) le_rfl
  exact ⟨min R ρ, hG'.radius_pos, hG'.radius_le_one, hG'.ball_subset, hG'.eventually_jetDensityInequalities,
    hfr.mono fun n hn => frameBoundedOn_mono hn (ball_subset_ball (min_le_right _ _)) le_rfl le_rfl, hG'.exists_eventually_integral_le⟩

theorem eventually_integrableOn_and_nonneg {ι : Type} {C : ℕ → ℝ → ℝ} {l : Filter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {x : RealFourSpace} {R K : ℝ} (hG : IsControlledBall C l e j U x R K) :
    ∀ᶠ n in l, IntegrableOn (j n 0) (ball x R) ∧ ∀ y ∈ ball x R, 0 ≤ j n 0 y := by
  obtain ⟨κ, hκ⟩ := hG.eventually_jetDensityInequalities 0
  obtain ⟨E, hE⟩ := hG.exists_eventually_integral_le
  filter_upwards [hκ, hE] with n h0 hn
  exact ⟨hn.1, fun y hy => h0.nonneg 0 y hy⟩

theorem sum_integral_ball_le_integral_iUnion_closedBall {f : RealFourSpace → ℝ} {t : Finset RealFourSpace} {ρ : ℝ} {R : RealFourSpace → ℝ}
    (hρ : ∀ x ∈ t, ρ < R x) (hd : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * ρ < dist x y)
    (hf : ∀ x ∈ t, IntegrableOn f (ball x (R x)) ∧ ∀ y ∈ ball x (R x), 0 ≤ f y) :
    ∑ x ∈ t, (∫ y in ball x ρ, f y) ≤ ∫ y in ⋃ x ∈ t, closedBall x ρ, f y := by
  have hsub : ∀ x ∈ t, closedBall x ρ ⊆ ball x (R x) := fun x hx =>
    closedBall_subset_ball (hρ x hx)
  rw [integral_biUnion_finset t (fun x _ => measurableSet_closedBall) ?_
    (fun x hx => (hf x hx).1.mono_set (hsub x hx))]
  · refine Finset.sum_le_sum fun x hx => ?_
    exact setIntegral_mono_set_of_nonneg ball_subset_closedBall measurableSet_closedBall
      ((hf x hx).1.mono_set (hsub x hx)) (fun z hz => (hf x hx).2 z (hsub x hx hz))
  · intro x hx y hy hxy
    exact closedBall_disjoint_closedBall (by have := hd x hx y hy hxy; linarith)

theorem concentrationSet_finite {ι : Type} {C : ℕ → ℝ → ℝ} {l : Ultrafilter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {K ε : ℝ} (hε : 0 < ε)
    (hG : ∀ x ∈ U, ∃ R, IsControlledBall C (l : Filter ι) e j U x R K)
    (hl : ∀ x ∈ concentrationSet (l : Filter ι) (fun n => j n 0) U, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ, j n 0 y)
    (hE : ∃ E : ℝ, ∀ Q ⊆ U, IsCompact Q → ∀ᶠ n in (l : Filter ι), (∫ y in Q, j n 0 y) ≤ E) :
    (concentrationSet (l : Filter ι) (fun n => j n 0) U).Finite := by
  obtain ⟨E, hE⟩ := hE
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_ge (E / ε)
  obtain ⟨t, htS, htN⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hU : ∀ x ∈ t, x ∈ U := fun x hx => (htS hx).1
  have hG' : ∀ x, ∃ R, x ∈ t → IsControlledBall C (l : Filter ι) e j U x R K := fun x => by
    by_cases hx : x ∈ t
    · obtain ⟨R, h⟩ := hG x (hU x hx)
      exact ⟨R, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose R hR using hG'
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ t, (0 < ρ ∧ ρ < R x ∧
      ∀ y ∈ t, x ≠ y → 2 * ρ < dist x y) ∧
      ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ, j n 0 y := by
    rw [Filter.eventually_all_finset]
    intro x hx
    refine Filter.Eventually.and ?_ (hl x (htS hx))
    have a1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
    have a2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < R x :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hR x hx).radius_pos)
    have a3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ t, x ≠ y → 2 * ρ < dist x y := by
      rw [Filter.eventually_all_finset]
      intro y _
      by_cases hxy : x = y
      · exact Eventually.of_forall fun _ h => absurd hxy h
      · have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
        have a4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < dist x y / 2 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
        exact a4.mono fun ρ hρ _ => by linarith
    exact a1.and (a2.and a3)
  obtain ⟨ρ, hρ⟩ := h1.exists
  have hsubU : (⋃ x ∈ t, closedBall x ρ) ⊆ U := iUnion₂_subset fun x hx =>
    (closedBall_subset_ball (hρ x hx).1.2.1).trans (hR x hx).ball_subset
  have hcomp : IsCompact (⋃ x ∈ t, closedBall x ρ) :=
    t.isCompact_biUnion fun x _ => isCompact_closedBall x ρ
  have e1 : ∀ᶠ n in (l : Filter ι), ∀ x ∈ t, ε < ∫ y in ball x ρ, j n 0 y :=
    (Filter.eventually_all_finset t).2 fun x hx => (hρ x hx).2
  have e2 : ∀ᶠ n in (l : Filter ι), ∀ x ∈ t, IntegrableOn (j n 0) (ball x (R x)) ∧
      ∀ y ∈ ball x (R x), 0 ≤ j n 0 y :=
    (Filter.eventually_all_finset t).2 fun x hx => eventually_integrableOn_and_nonneg (hR x hx)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and (hE _ hsubU hcomp)).exists
  have hs := sum_integral_ball_le_integral_iUnion_closedBall (fun x hx => (hρ x hx).1.2.1) (fun x hx => (hρ x hx).1.2.2) hn2
  have hEN : E ≤ ((N + 1 : ℕ) : ℝ) * ε := by
    have h0 : E ≤ N * ε := (div_le_iff₀ hε).1 hN
    push_cast
    nlinarith
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have hsum : ((N + 1 : ℕ) : ℝ) * ε < ∑ x ∈ t, ∫ y in ball x ρ, j n 0 y := by
    have := Finset.sum_lt_sum_of_nonempty hne hn1
    simpa [htN, nsmul_eq_mul] using this
  linarith

end ConcentrationFiniteness

theorem concentrationEnergyLowerBound_holds [Fact SmallEnergyRegularity] [Fact JetInequalitiesRestrictLocalLimit] : ConcentrationEnergyLowerBound := by
  intro K C
  obtain ⟨ε, hε, hesc⟩ := ConcentrationFiniteness.not_mem_concentrationSet_of_frequently_integral_le C K
  refine ⟨ε, hε, ?_⟩
  intro ι l e j U e' hb hK
  have hG : ∀ x ∈ U, ∃ R, ConcentrationSmallEnergy.IsControlledBall C (l : Filter ι) e j U x R K := fun x hx =>
    ConcentrationFiniteness.exists_isControlledBall_of_frameBound hb hK hx
  have hl : ∀ x ∈ concentrationSet (l : Filter ι) (fun n => j n 0) U, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ, j n 0 y := by
    intro x hx
    by_contra h
    obtain ⟨R, hR⟩ := hG x hx.1
    refine hesc ι l e j U x R hR ?_ hx
    refine (Filter.not_eventually.1 h).mono fun ρ hρ => ?_
    exact (Ultrafilter.eventually_not.2 hρ).mono fun n hn => not_lt.1 hn
  exact ⟨hl, ConcentrationFiniteness.concentrationSet_finite hε hG hl⟩

instance instFactConcentrationEnergyLowerBound [Fact SmallEnergyRegularity] [Fact JetInequalitiesRestrictLocalLimit] :
    Fact ConcentrationEnergyLowerBound := ⟨concentrationEnergyLowerBound_holds⟩

end MonopoleEquations
