import MonopoleEquations.GaugeRepresentations.SliceStabilizer
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.FreeOrbitSlice

theorem existsSliceOfFreeOrbit_of_localSliceCoordinates (hC : UnitaryChartSmoothLocalInverse) (hL : ExistsLocalSliceChart) : ExistsSliceOfFreeOrbit := by
  intro r s V _ _ _ P v₀ h hfree hstab
  obtain ⟨hcayS, hc0, hcU, -, -⟩ := hC r s
  obtain ⟨ε, ξ, φ, hε, hξ, hφ, hξ0, hφ0, hrep, hinj⟩ := hL r s V P v₀ h hfree
  obtain ⟨δu, hδu, hδuε, huniq⟩ := exists_pos_eq_and_groupAction_eq_one_of_mem_slice hC h v₀ hstab hε hinj
  have hξc : ContinuousAt ξ v₀ := hξ.continuousOn.continuousAt (Metric.ball_mem_nhds v₀ hε)
  have hφc : ContinuousAt φ v₀ := hφ.continuousOn.continuousAt (Metric.ball_mem_nhds v₀ hε)
  obtain ⟨a, ha, ha'⟩ := Metric.continuousAt_iff.1 hξc ε hε
  obtain ⟨b, hb, hb'⟩ := Metric.continuousAt_iff.1 hφc ε hε
  refine ⟨min (min δu a) b, lt_min (lt_min hδu ha) hb, fun δ hδ hδ1 => ?_⟩
  have hδu' : δ ≤ δu := le_trans hδ1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδa : δ ≤ a := le_trans hδ1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδb : δ ≤ b := le_trans hδ1 (min_le_right _ _)
  have hδε : δ ≤ ε := le_trans hδu' hδuε
  have uniq : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ x ∈ P.slice v₀, ∀ x' ∈ P.slice v₀, ‖x‖ < δ → ‖x'‖ < δ →
      P.groupAction g (v₀ + x) = v₀ + x' → x' = x ∧ P.groupAction g = 1 :=
    fun g hg x hx x' hx' h1 h2 he => huniq g hg x hx x' hx' (by linarith) (by linarith) he
  have key : ∀ u ∈ Metric.ball v₀ ε, P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (-ξ u)) u = v₀ + φ u := by
    intro u hu
    calc P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (-ξ u)) u = P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (-ξ u)) (P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξ u)) (v₀ + φ u)) := by
          rw [(hrep u hu).2]
      _ = v₀ + φ u := by
          rw [← (hcU (ξ u)).2]
          show (P.groupAction (star (InfinitesimalGaugeAlgebra.unitaryChart (ξ u))) * P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξ u))) (v₀ + φ u) = v₀ + φ u
          rw [h.groupAction_star_mul_self (hcU _).1, ContinuousLinearMap.one_apply]
  refine ⟨hδ, ?_, ?_, uniq⟩
  · intro x hx hxδ
    have hle : Metric.infDist (v₀ + x) (P.orbit v₀) ≤ ‖x‖ := by
      have := Metric.infDist_le_dist_of_mem (x := v₀ + x) (self_mem_orbit h v₀)
      rwa [dist_eq_norm, add_sub_cancel_left] at this
    apply le_antisymm hle
    obtain ⟨g, hg, hn, hk⟩ := exists_unitary_norm_sub_eq_infDist_orbit h v₀ (v₀ + x)
    have hs := sub_mem_slice_of_forall_norm_sub_le hC h v₀ _ hk
    have := uniq (star g) (Unitary.star_mem hg) x hx _ hs hxδ (by rw [hn]; linarith) (by abel)
    rw [← hn, this.1]
  · intro v₁ hv₁
    obtain ⟨g0, hg0, hn, hk⟩ := exists_unitary_norm_sub_eq_infDist_orbit h v₀ v₁
    have hs := sub_mem_slice_of_forall_norm_sub_le hC h v₀ _ hk
    have hu1 : ‖P.groupAction (star g0) v₁ - v₀‖ < δ := by rw [hn]; exact hv₁
    have hb1 : P.groupAction (star g0) v₁ ∈ Metric.ball v₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hxi1 : ‖ξ (P.groupAction (star g0) v₁)‖ < ε := by
      have := ha' (x := P.groupAction (star g0) v₁) (by rw [dist_eq_norm]; linarith)
      rwa [hξ0, dist_zero_right] at this
    have hphi1 : ‖φ (P.groupAction (star g0) v₁)‖ < ε := by
      have := hb' (x := P.groupAction (star g0) v₁) (by rw [dist_eq_norm]; linarith)
      rwa [hφ0, dist_zero_right] at this
    obtain ⟨hφs, hφrep⟩ := hrep _ hb1
    have heq : P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart 0) (v₀ + (P.groupAction (star g0) v₁ - v₀)) =
        P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξ (P.groupAction (star g0) v₁))) (v₀ + φ (P.groupAction (star g0) v₁)) := by
      rw [hφrep, hc0, h.groupAction_one, ContinuousLinearMap.one_apply]; abel
    obtain ⟨-, hφeq⟩ := hinj _ _ _ _ (by rw [norm_zero]; exact hε) hxi1 hs hφs (by linarith)
      hphi1 heq
    refine ⟨P.groupAction (star g0) ⁻¹' (Metric.ball v₀ ε ∩ φ ⁻¹' Metric.ball 0 δ),
      fun v => InfinitesimalGaugeAlgebra.unitaryChart (-ξ (P.groupAction (star g0) v)) * star g0,
      (hφ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball).preimage
        (P.groupAction (star g0)).continuous, ?_, ?_, fun v hv => ?_⟩
    · simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      refine ⟨by rw [dist_eq_norm]; linarith, ?_⟩
      rw [← hφeq]; exact hu1
    · have h1 : ContDiffOn ℝ ∞ (fun v => ξ (P.groupAction (star g0) v))
          (P.groupAction (star g0) ⁻¹' (Metric.ball v₀ ε ∩ φ ⁻¹' Metric.ball 0 δ)) :=
        hξ.comp (P.groupAction (star g0)).contDiff.contDiffOn (fun v hv => hv.1)
      exact (hcayS.comp_contDiffOn h1.neg).mul contDiffOn_const
    · have hv1 : P.groupAction (star g0) v ∈ Metric.ball v₀ ε := hv.1
      have hv2 : ‖φ (P.groupAction (star g0) v)‖ < δ := by simpa using hv.2
      have hact : P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (-ξ (P.groupAction (star g0) v)) * star g0) v =
          v₀ + φ (P.groupAction (star g0) v) := by
        rw [h.groupAction_mul, ContinuousLinearMap.mul_apply]; exact key _ hv1
      refine ⟨mul_mem (hcU _).1 (Unitary.star_mem hg0), ?_, ?_⟩
      · rw [hact, add_sub_cancel_left]; exact (hrep _ hv1).1
      · rw [hact, add_sub_cancel_left]; exact hv2

end MonopoleEquations.FreeOrbitSlice

namespace MonopoleEquations
theorem existsSliceOfFreeOrbit [Fact UnitaryChartSmoothLocalInverse] [Fact ExistsLocalSliceChart] : ExistsSliceOfFreeOrbit :=
  FreeOrbitSlice.existsSliceOfFreeOrbit_of_localSliceCoordinates (Fact.out : UnitaryChartSmoothLocalInverse) (Fact.out : ExistsLocalSliceChart)
instance instFactExistsSliceOfFreeOrbit [Fact UnitaryChartSmoothLocalInverse] [Fact ExistsLocalSliceChart] : Fact ExistsSliceOfFreeOrbit :=
  ⟨existsSliceOfFreeOrbit⟩
end MonopoleEquations
