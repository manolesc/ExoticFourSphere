import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeEquivalenceSpinDefect
open scoped ContDiff Topology Manifold
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open SmoothLocalConvergenceCalculus

theorem tendstoAfterGaugeIsomorphism_of_properties [Fact NearbyBundlesGaugeIsomorphic] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact IsoOverProperties]
    [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] : TendstoAfterGaugeIsomorphism := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 _ ι l Bn tn cn B' t' c' g _ hR
  have hunit := hR.eventuallyUnitary
  have hk := hR.tendsto_transition
  have hA := hR.tendsto_potential
  have hΦ := hR.tendsto_matterField
  simp only [chartTargetOver_compl_empty] at hunit hA hΦ
  simp only [Finset.coe_empty] at hk
  have hk' : TendstoTransitionAfterGauge (l : Filter ι) (fun n => (Bn n).1) B'.1 ∅ g := hk
  obtain ⟨u, hiso, hconv⟩ := (Fact.out : NearbyBundlesGaugeIsomorphic) X r s V P 𝒜 B ι l (𝒟.metric t') (fun n => (Bn n).1)
    (fun n => (Bn n).metric 𝒟.metric (tn n)) cn hP ∅ g B'.1 finite_empty
    (Eventually.of_forall fun n => hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite hP (Bn n).2) (hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite hP B'.2)
    (fun a => by simpa [FiniteAtlas.chartTargetOver] using hunit a) hk' univ isOpen_univ (by simp)
  simp only [chartTargetOver_univ] at hconv
  refine ⟨u, ?_, fun a => ?_⟩
  · filter_upwards [hiso] with n hn
    refine ⟨fun a => ?_, fun a b x hx => hn.intertwines_transition a b x ⟨hx, ?_⟩⟩
    · have := hn.isSmoothUnitaryOn a
      rwa [chartTargetOver_univ] at this
    · rw [chartTargetOver_univ]; exact hx.1
  have hUa : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hw := hconv a
  have he := tendstoSmoothLocally_of_tendsto_param (l := (l : Filter ι)) hUa (F := fun t => (𝒟.metric t).frame a) (𝒟.isSmoothFamily_metric a) hR.tendsto_time
  have hloc : ∀ x ∈ 𝒜.chartTarget a, ∃ ρ > 0, ball x ρ ⊆ 𝒜.chartTarget a ∧ ∀ᶠ n in (l : Filter ι),
      IsSmoothUnitaryOn (g n a) (ball x ρ) ∧ IsSmoothUnitaryOn (u n a) (ball x ρ) := by
    intro x hx
    obtain ⟨ρ, hρ, H⟩ := hunit a x hx
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUa x hx
    refine ⟨min ρ δ, lt_min hρ hδ, (ball_subset_ball (min_le_right _ _)).trans hδU, ?_⟩
    filter_upwards [H, hiso] with n hn hn'
    have hu := hn'.isSmoothUnitaryOn a
    rw [chartTargetOver_univ] at hu
    exact ⟨⟨hn.contDiffOn.mono (ball_subset_ball (min_le_left _ _)),
        fun y hy => hn.mem_unitary y (ball_subset_ball (min_le_left _ _) hy)⟩,
      ⟨hu.contDiffOn.mono ((ball_subset_ball (min_le_right _ _)).trans hδU),
        fun y hy => hu.mem_unitary y ((ball_subset_ball (min_le_right _ _)).trans hδU hy)⟩⟩
  refine ⟨?_, ?_⟩
  · have h1 := tendstoSmoothLocally_gaugeTransform he hw (hA a)
    refine tendstoSmoothLocally_of_eventually_eqOn (tendstoSmoothLocally_congr h1 (fun _ _ => rfl) (fun x => by rw [gaugeTransform_one])) fun x hx => ?_
    obtain ⟨ρ, hρ, hsub, H⟩ := hloc x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H] with n hn
    exact gaugeTransform_eqOn_mul_star isOpen_ball ⟨isOpen_ball, ((𝒟.metric (tn n)).frame_isSmoothOn a).contDiffOn.mono hsub,
      fun y hy => ((𝒟.metric (tn n)).frame_isSmoothOn a).isInvertible y (hsub hy)⟩ hn.2 hn.1 _
  · have hact := tendstoSmoothLocally_comp_contDiffOn (O := univ) isOpen_univ hP.contDiff_groupAction.contDiffOn hw (mapsTo_univ _ _)
    have h2 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hact (hΦ a)
    refine tendstoSmoothLocally_of_eventually_eqOn (tendstoSmoothLocally_congr h2 (fun _ _ => rfl) (fun x => by simp [hP.groupAction_one])) fun x hx => ?_
    obtain ⟨ρ, hρ, hsub, H⟩ := hloc x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H] with n hn
    exact groupAction_eqOn_mul_star hP hn.1.mem_unitary _

instance instFactTendstoAfterGaugeIsomorphism
    [Fact NearbyBundlesGaugeIsomorphic] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact IsoOverProperties]
    [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] : Fact TendstoAfterGaugeIsomorphism := ⟨tendstoAfterGaugeIsomorphism_of_properties⟩

end MonopoleEquations
