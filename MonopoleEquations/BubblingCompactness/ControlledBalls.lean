import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConcentrationSmallEnergy

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) (hK : K ≤ K') : FrameBoundedOn e S' k' K' := fun y hy =>
  ⟨(h y (hS hy)).1.trans hK, fun i hi => ((h y (hS hy)).2 i (hi.trans hk)).trans hK⟩

theorem jetDensityInequalities_mono [Fact JetInequalitiesRestrictLocalLimit] {C : ℕ → ℝ → ℝ} {N : ℕ} {κ : ℝ} {e : Frame}
    {j : ℕ → RealFourSpace → ℝ} {S : Set RealFourSpace} (h : JetDensityInequalities C N e S κ j) {S' : Set RealFourSpace} (hS : S' ⊆ S)
    (ho : IsOpen S') {N' : ℕ} (hN : N' ≤ N) {κ' : ℝ} (hκ : κ ≤ κ') : JetDensityInequalities C N' e S' κ' j :=
  ((Fact.out : JetInequalitiesRestrictLocalLimit) C N κ e j S).1 h S' hS ho N' hN κ' hκ

theorem setIntegral_mono_set_of_nonneg {f : RealFourSpace → ℝ} {s t : Set RealFourSpace} (hst : s ⊆ t) (ht : MeasurableSet t)
    (hi : IntegrableOn f t) (h0 : ∀ y ∈ t, 0 ≤ f y) :
    (∫ y in s, f y) ≤ ∫ y in t, f y :=
  setIntegral_mono_set hi (ae_restrict_of_forall_mem ht h0) hst.eventuallyLE

theorem exists_frameBoundedOn_ball_of_tendstoSmoothLocally {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (he : e'.IsSmoothOn U) (hc : TendstoSmoothLocally l U e e') {x : RealFourSpace} (hx : x ∈ U) :
    ∃ R > 0, ∃ K : ℝ, ∀ᶠ n in l, FrameBoundedOn (e n) (ball x R) 2 K := by
  obtain ⟨ρ1, hρ1, C1, hC1⟩ := hc.locallyUniformContDiffBounded x hx 2
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e' x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 h2 1 one_pos
  have h1 : ContinuousAt e' x := he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx)
  obtain ⟨ρ2, hρ2, hρ2'⟩ := Metric.continuousAt_iff.1 h1 (δ / 2) (half_pos hδ)
  obtain ⟨ρ3, hρ3, hconv⟩ := hc.tendsto_iteratedFDeriv x hx 0
  refine ⟨min ρ1 (min ρ2 ρ3), lt_min hρ1 (lt_min hρ2 hρ3),
    max C1 (‖(e' x).inverse‖ + 1), ?_⟩
  filter_upwards [hC1, hconv (δ / 4) (by positivity)] with n hn hn'
  intro y hy
  have hy1 : y ∈ ball x ρ1 := ball_subset_ball (min_le_left _ _) hy
  have hy2 : dist y x < ρ2 :=
    lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_left _ _))
  have hy3 : y ∈ ball x ρ3 := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
  refine ⟨?_, fun i hi => (hn.2.2 i hi y hy1).trans (le_max_left _ _)⟩
  have a1 := hn'.2 0 le_rfl y hy3
  rw [IteratedFDerivLocalBounds.norm_iteratedFDeriv_zero_sub] at a1
  have a2 := hρ2' hy2
  rw [dist_eq_norm] at a2
  have a3 : dist (e n y) (e' x) < δ := by
    rw [dist_eq_norm]
    calc ‖e n y - e' x‖ ≤ ‖e n y - e' y‖ + ‖e' y - e' x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ := by linarith
  have a4 := hδ' a3
  rw [dist_eq_norm] at a4
  show ‖(e n y).inverse‖ ≤ _
  have a5 := norm_sub_norm_le ((e n y).inverse) ((e' x).inverse)
  refine le_trans ?_ (le_max_right _ _)
  linarith

structure IsControlledBall {ι : Type} (C : ℕ → ℝ → ℝ) (l : Filter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ)
    (U : Set RealFourSpace) (x : RealFourSpace) (R K : ℝ) : Prop where
  radius_pos : 0 < R
  radius_le_one : R ≤ 1
  ball_subset : ball x R ⊆ U
  eventually_jetDensityInequalities : ∀ N, ∃ κ, ∀ᶠ n in l, JetDensityInequalities C N (e n) (ball x R) κ (j n)
  eventually_frameBoundedOn : ∀ᶠ n in l, FrameBoundedOn (e n) (ball x R) 2 K
  exists_eventually_integral_le : ∃ E : ℝ, ∀ᶠ n in l, IntegrableOn (j n 0) (ball x R) ∧ (∫ y in ball x R, j n 0 y) ≤ E

theorem isControlledBall_mono [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {C : ℕ → ℝ → ℝ} {l : Filter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {x y : RealFourSpace} {R R' K K' : ℝ}
    (h : IsControlledBall C l e j U x R K) (hR' : 0 < R') (hRR : R' ≤ R) (hsub : ball y R' ⊆ ball x R)
    (hK : K ≤ K') : IsControlledBall C l e j U y R' K' := by
  refine ⟨hR', hRR.trans h.radius_le_one, hsub.trans h.ball_subset, fun N => ?_, ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := h.eventually_jetDensityInequalities N
    exact ⟨κ, hκ.mono fun n hn => jetDensityInequalities_mono hn hsub isOpen_ball le_rfl le_rfl⟩
  · exact h.eventually_frameBoundedOn.mono fun n hn => frameBoundedOn_mono hn hsub le_rfl hK
  · obtain ⟨E, hE⟩ := h.exists_eventually_integral_le
    obtain ⟨κ, hκ⟩ := h.eventually_jetDensityInequalities 0
    refine ⟨E, ?_⟩
    filter_upwards [hE, hκ] with n hn hb
    exact ⟨hn.1.mono_set hsub, (setIntegral_mono_set_of_nonneg hsub measurableSet_ball hn.1
      (fun z hz => hb.nonneg 0 z hz)).trans hn.2⟩

theorem exists_isControlledBall_of_mem [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {C : ℕ → ℝ → ℝ} {l : Filter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {e' : Frame} (hb : JetDensityFamily C l e j U e') {x : RealFourSpace}
    (hx : x ∈ U) : ∃ R K, IsControlledBall C l e j U x R K := by
  obtain ⟨ρ, hρ, hN, E, hE⟩ := hb.locally_jetDensityInequalities_energy_bounded x hx
  obtain ⟨R1, hR1, K, hK⟩ := exists_frameBoundedOn_ball_of_tendstoSmoothLocally hb.limitFrame_isSmoothOn hb.frame_tendstoSmoothLocally hx
  obtain ⟨ρ0, hρ0, hρ0U⟩ := Metric.isOpen_iff.1 hb.limitFrame_isSmoothOn.isOpen x hx
  set R := min (min ρ R1) (min ρ0 1) with hRdef
  have hRpos : 0 < R := lt_min (lt_min hρ hR1) (lt_min hρ0 one_pos)
  have s1 : ball x R ⊆ ball x ρ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : ball x R ⊆ ball x R1 := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : ball x R ⊆ ball x ρ0 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨R, K, hRpos, (min_le_right _ _).trans (min_le_right _ _), s3.trans hρ0U,
    fun N => ?_, hK.mono fun n hn => frameBoundedOn_mono hn s2 le_rfl le_rfl, ?_⟩
  · obtain ⟨κ, hκ⟩ := hN N
    exact ⟨κ, hκ.mono fun n hn => jetDensityInequalities_mono hn s1 isOpen_ball le_rfl le_rfl⟩
  · obtain ⟨κ, hκ⟩ := hN 0
    refine ⟨E, ?_⟩
    filter_upwards [hE, hκ] with n hn hb
    exact ⟨hn.1.mono_set s1, (setIntegral_mono_set_of_nonneg s1 measurableSet_ball hn.1
      (fun z hz => hb.nonneg 0 z hz)).trans hn.2⟩

theorem exists_isControlledBall_uniform_of_isCompact [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {C : ℕ → ℝ → ℝ} {l : Filter ι} {e : ι → Frame}
    {j : ι → ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace} {e' : Frame} (hb : JetDensityFamily C l e j U e') {Q : Set RealFourSpace}
    (hQU : Q ⊆ U) (hQ : IsCompact Q) : ∃ K, ∀ x ∈ Q, ∃ R, IsControlledBall C l e j U x R K := by
  obtain ⟨t, ρ, ht, hQt⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hQ (fun x ρ => ∃ K, IsControlledBall C l e j U x ρ K)
    (fun x hx => by
      obtain ⟨R, K, hG⟩ := exists_isControlledBall_of_mem hb (hQU hx)
      exact ⟨R, hG.radius_pos, K, hG⟩)
  have hK0 : ∀ x ∈ t, ∃ K, IsControlledBall C l e j U x (ρ x) K := fun x hx => (ht x hx).2
  choose! Kx hKx using hK0
  refine ⟨∑ x ∈ t, |Kx x|, fun z hz => ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hQt hz)
  have hd : dist z x < ρ x := mem_ball.1 hzx
  refine ⟨ρ x - dist z x, isControlledBall_mono (hKx x hx) (by linarith) (by linarith [dist_nonneg (x := z) (y := x)])
    (ball_subset_ball' (by linarith)) ?_⟩
  calc Kx x ≤ |Kx x| := le_abs_self _
    _ ≤ ∑ x ∈ t, |Kx x| := Finset.single_le_sum (f := fun x => |Kx x|) (fun _ _ => abs_nonneg _) hx

theorem volume_real_ball_eq_pow_four_mul {x : RealFourSpace} {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem not_mem_concentrationSet_of_bounded {ι : Type} {l : Ultrafilter ι} {u : ι → RealFourSpace → ℝ} {U : Set RealFourSpace} {x : RealFourSpace} {ρ M : ℝ}
    (hρ : 0 < ρ) (h : ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x ρ, 0 ≤ u n y ∧ u n y ≤ M) :
    x ∉ concentrationSet (l : Filter ι) u U := by
  rintro ⟨-, ε, hε, hev⟩
  set c := volume.real (ball (0 : RealFourSpace) 1)
  have ht : Tendsto (fun r : ℝ => |M| * (r ^ 4 * c)) (𝓝 0) (𝓝 (|M| * ((0 : ℝ) ^ 4 * c))) :=
    ((continuous_pow 4).mul continuous_const).const_mul _ |>.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at ht
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), |M| * (r ^ 4 * c) < ε := ht (Iio_mem_nhds hε)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), r < ρ := Iio_mem_nhds hρ
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h1' : ∀ᶠ r in 𝓝[>] (0 : ℝ), |M| * (r ^ 4 * c) < ε := mem_nhdsWithin_of_mem_nhds h1
  have h2' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ := mem_nhdsWithin_of_mem_nhds h2
  obtain ⟨r, ⟨hr1, hr2⟩, hr3, hr4⟩ := ((h1'.and h2').and (h3.and hev)).exists
  obtain ⟨n, hn1, hn2⟩ := (hr4.and h).exists
  have hb : ∀ y ∈ ball x r, ‖u n y‖ ≤ |M| := fun y hy => by
    have := hn2 y (ball_subset_ball hr2.le hy)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2.trans (le_abs_self _)
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_ball_lt_top hb
  rw [volume_real_ball_eq_pow_four_mul hr3] at h5
  have h6 := le_abs_self (∫ y in ball x r, u n y)
  rw [← Real.norm_eq_abs] at h6
  linarith

end ConcentrationSmallEnergy
end MonopoleEquations
