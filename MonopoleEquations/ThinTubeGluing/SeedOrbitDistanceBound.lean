import MonopoleEquations.ThinTubeGluing.PerturbedSolutionJetBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalJetEnergyBound

theorem hasDerivAt_groupAction_exp_smul_comp (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {Φ : RealFourSpace → RepresentationSpace} {p x : RealFourSpace} (hΦ : DifferentiableAt ℝ Φ p)
    (ξ : InfinitesimalGaugeAlgebra 2 2) :
    HasDerivAt (fun h : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (h • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (Φ (p + h • x)))
      (bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ p) + fderiv ℝ Φ p x) 0 := by
  have hγ : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 :=
    hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0
  have hA : HasDerivAt (fun u : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
      (fderiv ℝ bifundamentalDoubletFirstRep.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    ((QuaternionicActionDerivative.hasFDerivAt_groupAction hV _).comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (by simp)
  have hp : HasDerivAt (fun h : ℝ => p + h • x) x 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const x).const_add p
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ p) (p + (0:ℝ) • x) := by simpa using hΦ.hasFDerivAt
  have hc := hΦ'.comp_hasDerivAt (0:ℝ) hp
  refine (hA.clm_apply hc).congr_deriv ?_
  simp [QuaternionicRepresentation.infinitesimalAction, hV.groupAction_one]

theorem distSeedOrbit_sub_le_norm_sub (u v : RepresentationSpace) : distSeedOrbit u - distSeedOrbit v ≤ ‖u - v‖ := by
  have := infDist_le_infDist_add_dist (s := seedOrbit) (x := u) (y := v)
  rw [dist_eq_norm] at this
  unfold distSeedOrbit; linarith

theorem sub_le_distSeedOrbit_of_norm_covariantDerivAlong_le (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hinv : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g v) = distSeedOrbit v)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} (he : e.IsSmoothOn U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) {r M T : ℝ} (hr : ball (0:RealFourSpace) r ⊆ U)
    (hco : ∀ y ∈ ball (0:RealFourSpace) r, ‖e.coframe y‖ ≤ M)
    (hcov : ∀ y ∈ ball (0:RealFourSpace) r, ∀ i, ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y‖ ≤ T) :
    ∀ x ∈ ball (0:RealFourSpace) r, distSeedOrbit (Φ 0) - 4 * M * T * ‖x‖ ≤ distSeedOrbit (Φ x) := by
  intro x hx
  have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
  have hseg : ∀ s ∈ Icc (0:ℝ) 1, s • x ∈ ball (0:RealFourSpace) r := fun s hs => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < r := by linarith
  set f : ℝ → ℝ := fun s => -distSeedOrbit (Φ (s • x)) with hf
  set L := 4 * M * T * ‖x‖ with hL
  have hfc : ContinuousOn f (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => s • x) (Icc 0 1) :=
      (continuous_id.smul continuous_const).continuousOn
    have h2 : ContinuousOn (fun s : ℝ => Φ (s • x)) (Icc 0 1) :=
      (hΦ.continuousOn.mono hr).comp h1 (fun s hs => hseg s hs)
    exact (continuous_distSeedOrbit.comp_continuousOn h2).neg
  have key : ∀ s ∈ Ico (0:ℝ) 1, ∀ ρ, L < ρ → ∃ᶠ z in 𝓝[>] s, slope f s z < ρ := by
    intro s hs ρ hρ
    have hsI : s ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hs
    set p := s • x with hp
    have hpb : p ∈ ball (0:RealFourSpace) r := hseg s hsI
    have hpU : p ∈ U := hr hpb
    have hΦd : DifferentiableAt ℝ Φ p :=
      (hΦ.contDiffAt (he.isOpen.mem_nhds hpU)).differentiableAt (by simp)
    set a := e.coframe p x with ha
    set ξ : InfinitesimalGaugeAlgebra 2 2 := ∑ i, a i • A p i with hξ
    set w : ℝ → RepresentationSpace := fun h => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (h • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (Φ (p + h • x)) with hw
    have hwd : HasDerivAt w (bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ p) + fderiv ℝ Φ p x) 0 := hasDerivAt_groupAction_exp_smul_comp hV hΦd ξ
    set w' := bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ p) + fderiv ℝ Φ p x with hw'
    have hT0 : 0 ≤ T := (norm_nonneg _).trans (hcov p hpb 0)
    have hw'e : w' = ∑ i, a i • covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ p := by
      rw [hw', he.fderiv_eq_sum_directionalDeriv hpU Φ x, hξ]
      simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [covariantDerivAlong, QuaternionicRepresentation.gaugeConnection, ha]
      rw [smul_add]; abel
    have hw'b : ‖w'‖ ≤ L := by
      rw [hw'e]
      have hai : ∀ i, ‖a i‖ ≤ M * ‖x‖ := fun i =>
        calc ‖a i‖ ≤ ‖a‖ := PiLp.norm_apply_le _ _
          _ ≤ ‖e.coframe p‖ * ‖x‖ := (e.coframe p).le_opNorm x
          _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hco p hpb) (norm_nonneg _)
      calc ‖∑ i, a i • covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ p‖
          ≤ ∑ i, ‖a i • covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ p‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 4, M * ‖x‖ * T := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul (hai i) (hcov p hpb i) (norm_nonneg _)
            ((norm_nonneg _).trans (hai i))
        _ = L := by simp [hL]; ring
    have hw0 : w 0 = Φ p := by simp [hw, hV.groupAction_one]
    have hfw : ∀ z, f z = -distSeedOrbit (w (z - s)) := by
      intro z
      have e1 : p + (z - s) • x = z • x := by rw [hp, ← add_smul]; congr 1; ring
      have hu : NormedSpace.exp ((z - s) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
        rw [← map_smul]; exact exp_toGaugeAlgebra_mem_unitary _
      simp only [hf, hw, e1, hinv _ hu]
    have hfs : f s = -distSeedOrbit (w 0) := by rw [hw0]
    have hε : 0 < (ρ - L) / 2 := by linarith
    have ho := (hasDerivAt_iff_isLittleO.1 hwd).def hε
    have ht : Tendsto (fun z : ℝ => z - s) (𝓝 s) (𝓝 0) := by
      have := (continuous_sub_right s).tendsto s
      simpa using this
    have ho' : ∀ᶠ z in 𝓝[>] s, ‖w (z - s) - w 0 - (z - s - 0) • w'‖ ≤ (ρ - L) / 2 * ‖z - s - 0‖ :=
      (ht.eventually ho).filter_mono nhdsWithin_le_nhds
    refine Eventually.frequently ?_
    filter_upwards [ho', self_mem_nhdsWithin] with z hz hzs
    have hzs' : 0 < z - s := sub_pos.2 hzs
    rw [slope_def_field, hfw z, hfs, div_lt_iff₀ hzs']
    have h1 := distSeedOrbit_sub_le_norm_sub (w 0) (w (z - s))
    have h2 : ‖w 0 - w (z - s)‖ ≤ ‖w (z - s) - w 0 - (z - s) • w'‖ + (z - s) * ‖w'‖ := by
      rw [norm_sub_rev]
      have := norm_add_le (w (z - s) - w 0 - (z - s) • w') ((z - s) • w')
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hzs'] at this
      exact this
    have h3 : ‖w (z - s) - w 0 - (z - s) • w'‖ ≤ (ρ - L) / 2 * (z - s) := by
      have := hz; simp only [sub_zero] at this
      rw [Real.norm_eq_abs, abs_of_pos hzs'] at this; exact this
    nlinarith
  have hB : ContinuousOn (fun s : ℝ => f 0 + L * s) (Icc 0 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hB' : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s : ℝ => f 0 + L * s) L (Ici s) s := by
    intro s _
    have := ((hasDerivAt_id s).const_mul L).const_add (f 0)
    simpa using this.hasDerivWithinAt
  have res := image_le_of_liminf_slope_right_le_deriv_boundary hfc (B := fun s => f 0 + L * s)
    (B' := fun _ => L) (by simp) hB hB' key (right_mem_Icc.2 zero_le_one)
  simp only [hf, one_smul, zero_smul] at res
  linarith

end LocalJetEnergyBound
end MonopoleEquations
