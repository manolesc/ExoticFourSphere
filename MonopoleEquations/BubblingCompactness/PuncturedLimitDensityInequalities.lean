import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedLimitDecay

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : U' ⊆ U)
    (ho : IsOpen U') : e.IsSmoothOn U' :=
  ⟨ho, h.contDiffOn.mono hU', fun x hx => h.isInvertible x (hU' hx)⟩

theorem exists_eventually_frameBoundedOn_ball {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (he' : e'.IsSmoothOn U) (hcv : TendstoSmoothLocally l U e e') {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ρ > 0, ∃ K : ℝ, closedBall x ρ ⊆ U ∧ ∀ᶠ n in l, FrameBoundedOn (e n) (ball x ρ) 2 K := by
  have hU : IsOpen U := he'.isOpen
  obtain ⟨ρ4, h4, hsub4⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨E, hE⟩ := he'.isInvertible x hx
  have hc : ContinuousAt ContinuousLinearMap.inverse (e' x) := by
    have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
    rwa [hE] at h0
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  have hce : ContinuousAt e' x := he'.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨ρ5, h5, hc5⟩ := Metric.continuousAt_iff.1 hce (δ / 2) (by positivity)
  obtain ⟨ρ6, h6, hcv6⟩ := hcv.tendsto_iteratedFDeriv x hx 0
  obtain ⟨ρ7, h7, C, hC⟩ := hcv.locallyUniformContDiffBounded x hx 2
  have hm : 0 < min (min ρ4 ρ5) (min ρ6 ρ7) := by positivity
  have a4 : min (min ρ4 ρ5) (min ρ6 ρ7) ≤ ρ4 := (min_le_left _ _).trans (min_le_left _ _)
  have a5 : min (min ρ4 ρ5) (min ρ6 ρ7) ≤ ρ5 := (min_le_left _ _).trans (min_le_right _ _)
  have a6 : min (min ρ4 ρ5) (min ρ6 ρ7) ≤ ρ6 := (min_le_right _ _).trans (min_le_left _ _)
  have a7 : min (min ρ4 ρ5) (min ρ6 ρ7) ≤ ρ7 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min ρ4 ρ5) (min ρ6 ρ7) / 2, by positivity, max C (‖(e' x).inverse‖ + 1),
    (closedBall_subset_ball (by linarith)).trans hsub4, ?_⟩
  filter_upwards [hcv6 (δ / 4) (by positivity), hC] with n hn hCn
  intro y hy
  have hy' : dist y x < min (min ρ4 ρ5) (min ρ6 ρ7) / 2 := hy
  constructor
  · have d1 : dist (e n y) (e' y) ≤ δ / 4 := by
      have := hn.2 0 le_rfl y (mem_ball.2 (by linarith))
      rwa [IteratedFDerivLocalBounds.norm_iteratedFDeriv_zero_sub, ← dist_eq_norm] at this
    have d2 : dist (e' y) (e' x) < δ / 2 := hc5 (by linarith)
    have d3 : dist (e n y) (e' x) < δ := by linarith [dist_triangle (e n y) (e' y) (e' x)]
    have d4 := hδc d3
    have : ‖(e n y).inverse‖ ≤ ‖(e' x).inverse‖ + 1 := by
      have := norm_sub_norm_le ((e n y).inverse) ((e' x).inverse)
      rw [dist_eq_norm] at d4; linarith
    exact this.trans (le_max_right _ _)
  · intro i hi
    exact (hCn.2.2 i hi y (mem_ball.2 (by linarith))).trans (le_max_left _ _)

theorem jetDensityInequalities_limit_punctured [Fact JetInequalitiesRestrictLocalLimit] {ι : Type} {l : Ultrafilter ι} {C : ℕ → ℝ → ℝ}
    {e : ι → Frame} {j : ι → ℕ → RealFourSpace → ℝ} {j' : ℕ → RealFourSpace → ℝ} {z : RealFourSpace} {R ρ0 : ℝ} {e' : Frame}
    {N : ℕ} {κ : ℝ} (hρ0 : ρ0 ≤ R) (he' : e'.IsSmoothOn (ball z R))
    (hcv : TendstoSmoothLocally (l : Filter ι) (ball z R) e e')
    (hj : ∀ k, TendstoSmoothLocally (l : Filter ι) (ball z R \ {z}) (fun n => j n k) (j' k))
    (hB : ∀ᶠ n in (l : Filter ι), JetDensityInequalities C N (e n) (ball z ρ0) κ (j n)) :
    JetDensityInequalities C N e' (ball z ρ0 \ {z}) κ j' := by
  have hsub : ball z ρ0 \ {z} ⊆ ball z R \ {z} := sdiff_subset_sdiff_left (ball_subset_ball hρ0)
  have ho : IsOpen (ball z ρ0 \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hκ : 0 ≤ κ := by obtain ⟨n, hn⟩ := hB.exists; exact hn.scale_nonneg
  refine ((Fact.out : JetInequalitiesRestrictLocalLimit) C N κ e' j' (ball z ρ0 \ {z})).2.2 ι l e j hκ
    (isSmoothOn_mono he' (hsub.trans sdiff_subset) ho) (hcv.mono (hsub.trans sdiff_subset) ho)
    (fun k => (hj k).mono hsub ho) ?_
  intro x hx
  have hx1 : dist x z < ρ0 := hx.1
  refine ⟨ρ0 - dist x z, by linarith, ?_⟩
  filter_upwards [hB] with n hn
  have hsb : ball x (ρ0 - dist x z) ⊆ ball z ρ0 := by
    intro y hy; rw [mem_ball] at hy ⊢; linarith [dist_triangle y x z]
  exact ((Fact.out : JetInequalitiesRestrictLocalLimit) C N κ (e n) (j n) (ball z ρ0)).1 hn _ hsb isOpen_ball N le_rfl
    κ le_rfl

end PuncturedLimitDecay
end MonopoleEquations
