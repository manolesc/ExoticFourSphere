import MonopoleEquations.NeckSplicingLimits.ConnectionTensorConvergence
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConnectionConvergence
open SmoothLocalConvergenceGaugeFields

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem eventually_isInvertible_of_tendstoSmoothLocally {e : ι → Frame} {e' : Frame} (he' : e'.IsSmoothOn U) (he : TendstoSmoothLocally (l : Filter ι) U e e')
    {K : Set RealFourSpace} (hKU : K ⊆ U) (hKc : IsCompact K) :
    ∀ᶠ n in (l : Filter ι), ∀ y ∈ K, (e n y).IsInvertible := by
  have hc : IsCompact (e' '' K) := hKc.image_of_continuousOn (he'.contDiffOn.continuousOn.mono hKU)
  obtain ⟨δ, hδ, hth⟩ := hc.exists_thickening_subset_open isOpen_setOf_isInvertible
    (by rintro _ ⟨y, hy, rfl⟩; exact he'.isInvertible y (hKU hy))
  have hu : TendstoUniformlyOn e e' (l : Filter ι) K :=
    ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U e e').1 l he).2.2.2.1 K hKU hKc).1
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with n hn y hy
  have : e n y ∈ thickening δ (e' '' K) :=
    Metric.mem_thickening_iff.2 ⟨e' y, mem_image_of_mem _ hy, by rw [dist_comm]; exact hn y hy⟩
  exact hth this

theorem exists_ball_uniformlyBoundedFrames {e : ι → Frame} {e' : Frame} (he' : e'.IsSmoothOn U) (he : TendstoSmoothLocally (l : Filter ι) U e e') :
    ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) e := by
  intro x hx
  obtain ⟨ρ0, hρ0, hb⟩ := Metric.isOpen_iff.1 he.isOpen x hx
  have hKU : closedBall x (ρ0 / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hb
  have hKc : IsCompact (closedBall x (ρ0 / 2)) := isCompact_closedBall x _
  refine ⟨ρ0 / 2, by linarith, ball_subset_closedBall.trans hKU, fun k => ?_⟩
  obtain ⟨O1, -, hKO1, C1, u1⟩ := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U e e').2.1 l
    (locallyUniformContDiffBounded_of_tendstoSmoothLocally he) _ hKU hKc k
  obtain ⟨O2, -, hKO2, C2, u2⟩ := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U
    (fun n => (e n).coframe) e'.coframe).2.1 l (locallyUniformContDiffBounded_of_tendstoSmoothLocally (tendstoSmoothLocally_coframe he he')) _ hKU hKc 0
  refine ⟨max C1 C2, (u1.and (u2.and (eventually_isInvertible_of_tendstoSmoothLocally he' he hKU hKc))).mono fun n hn => ?_⟩
  obtain ⟨⟨-, hs1, hb1⟩, ⟨-, -, hb2⟩, hi⟩ := hn
  refine ⟨⟨isOpen_ball, hs1.mono (ball_subset_closedBall.trans hKO1),
    fun y hy => hi y (ball_subset_closedBall hy)⟩, fun y hy => ⟨?_, fun j hj => ?_⟩⟩
  · have := hb2 0 le_rfl y (hKO2 (ball_subset_closedBall hy))
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  · exact (hb1 j hj y (hKO1 (ball_subset_closedBall hy))).trans (le_max_left _ _)

end ConnectionConvergence
end MonopoleEquations
