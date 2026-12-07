import MonopoleEquations.ThinTubeGluing.NormalizedCocycleAverageConvergence
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions ScrewMotionCocycle

theorem gaugeIntertwining_holds [Fact StabilizerInIneffectiveKernel] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact PlaneLiftCompatibility] [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance]
    [Fact BranchedCoverMetricProperties] : GaugeEquivalentLimitIntertwiner := by
  obtain ⟨δ, hδ, hstab⟩ := exists_kernel_intertwiner_of_framedDistSeedOrbit_le
  refine ⟨δ, hδ, ?_⟩
  intro ι l F N₀ z z' h' h'' G a u₀ hadm hz hh' e3 hNF hgc ha hz' hh'' e3' hUE hd J
  obtain ⟨kg, hk, hzk⟩ := hUE
  obtain ⟨γ0, hγ0, hb⟩ := hstab z z' h' h'' kg u₀ hz' hh' hh'' e3 e3' hk hzk hd
  have hb0u : γ0 * h'' ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hγ0.1 hh''
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hρJ : ∀ᶠ n in (l : Filter ι), J + 1 ≤ F.radius n := (tendsto_atTop.1 hadm.tendsto_radius) (J + 1)
  have hρ0 : ∀ᶠ n in (l : Filter ι), 0 < F.radius n :=
    ((tendsto_atTop.1 hadm.tendsto_radius) 1).mono fun n hn => by linarith
  have hmesh : ∀ θ > 0, ∀ᶠ n in (l : Filter ι), (F.lattice n).mesh ≤ θ :=
    fun θ hθ => (hadm.eventually_isCloseToModel 0 θ 0 hθ).mono fun n hn => hn.mesh_le
  have hsmall := eventually_norm_sub_le_on_tube_of_mesh_tendsto_zero ha hmesh (by
    filter_upwards [hNF, hρ0] with n hN hr
    exact ⟨hr, hN.transition_eq_ofCoords_zero, hN.transition_periodic⟩)
  have hE : ∀ᶠ n in (l : Filter ι), IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n) ∧
      F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ 0 < F.radius n := by
    filter_upwards [hNF, hadm.eventually_isTubeBackground_and_solvesOn, hρ0] with n h1 h2 h3
    exact ⟨h1, h2.2.1, h3⟩
  have h3ev := eventually_screwCocycle_triple_mul_eq_cube hk hb0u hb hE hsmall
  have hsm1 : ∀ᶠ n in (l : Filter ι), ∀ x ∈ tube (F.radius n), ‖screwCocycle kg (a n) x - γ0 * h''‖ ≤ 1 / 4 :=
    (hsmall (1 / 4) (by norm_num)).mono fun n hn x hx => by rw [norm_screwCocycle_sub hk hb]; exact hn x hx
  refine ⟨fun n => intertwinedGauge kg (γ0 * h'') (F.lattice n) (a n) (G n), ?_, ?_⟩
  · filter_upwards [hNF, hadm.eventually_isTubeBackground_and_solvesOn, hρJ, h3ev, hsm1] with n hN hB hJn h3 hs
    exact isDeckGaugeIntertwiner_intertwinedGauge hN (by linarith) hB.2.1 hk hγ0 hh'' rfl h3 hs
  · intro m θ hθ J' hJ'
    have hTo : IsOpen (tube J) := (hTT J).1
    set sk : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun x => star (kg (planeComplexCoord x)) with hskdef
    have hskU : IsSmoothUnitaryOn sk univ :=
      ⟨(starCLM.contDiff.comp (contDiff_comp_complexCoord hk)).contDiffOn, fun x _ => Unitary.star_mem (hk.mem_unitary _ (mem_univ _))⟩
    have hskJ : IsSmoothUnitaryOn sk (tube J) := ⟨hskU.contDiffOn.mono (subset_univ _), fun x _ => hskU.mem_unitary x (mem_univ _)⟩
    have hkU : IsSmoothUnitaryOn (fun x => kg (planeComplexCoord x)) univ := ⟨(contDiff_comp_complexCoord hk).contDiffOn, fun x _ => hk.mem_unitary _ (mem_univ _)⟩
    have hup := (Fact.out : PlaneLiftCompatibility) z' hz'
    have hZc : ContDiff ℝ ∞ (pullback z') := hup.1
    have lim1 : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame sk (pullback z)) (pullback z') (tube J) := by
      intro x _
      have e1 : pullback z = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => kg (planeComplexCoord x)) (pullback z') := by rw [hzk]; exact (hup.2.2.2.1 kg hk).symm
      have hb1 := fieldGaugeTransform_smooth_affine_mul_kernel isOpen_univ hZc.contDiffOn hkU
      rw [e1, hb1.2.2.1 sk hskU (mem_univ x)]
      have : (fun y => sk y * kg (planeComplexCoord y)) = fun _ => (1 : GaugeAmbientAlgebra 2 2) := by
        funext y; exact Unitary.star_mul_self_of_mem (hk.mem_unitary _ (mem_univ _))
      rw [this]
      exact hb1.2.2.2 1 one_mem_ineffectiveKernel (mem_univ x)
    have hgcJ := tendstoSmoothLocally_mono hgc (subset_univ _) hTo
    have h1 := tendstoSmoothLocally_fieldGaugeTransform hTo (tendstoSmoothLocally_const hTo hskJ.contDiffOn) hgcJ (Eventually.of_forall fun _ => hskJ) hskJ
    have hG1 : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (F.field n) (tube J) ∧ IsSmoothUnitaryOn (G n) (tube J) ∧
        IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n) ∧ J ≤ F.radius n ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) := by
      filter_upwards [hNF, hadm.eventually_isTubeBackground_and_solvesOn, hρJ] with n hN hB hJn
      have hsub := tube_mono (ρ := F.radius n) (J := J) (by linarith)
      exact ⟨hB.2.2.2.1.mono hsub, ⟨hN.isSmoothUnitaryOn.contDiffOn.mono hsub, fun x hx => hN.isSmoothUnitaryOn.mem_unitary x (hsub hx)⟩, hN,
        by linarith, hB.2.1⟩
    have h2 : TendstoSmoothLocally (l : Filter ι) (tube J) (fun n => fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => sk x * G n x) (F.field n)) (pullback z') := by
      refine tendstoSmoothLocally_congr h1 ?_ lim1
      filter_upwards [hG1] with n hn
      exact (fieldGaugeTransform_smooth_affine_mul_kernel hTo hn.1 hn.2.1).2.2.1 sk hskJ
    have hK := tendstoSmoothLocally_normalizedCocycleAverage_one hk hb0u hb ha hmesh (hG1.mono fun n hn => ⟨hn.2.2.1, hn.2.2.2.1⟩)
    have hsK : TendstoSmoothLocally (l : Filter ι) (tube J) (fun n x => star (normalizedCocycleAverage kg (γ0 * h'') (F.lattice n) (a n) x))
        (fun _ => 1) := (hK.continuousLinearMap starCLM).congr_of_forall_eq (fun _ _ => rfl) (fun _ => by simp [starA_eq_star])
    have h1U : IsSmoothUnitaryOn (fun _ : RealFourSpace => (1 : GaugeAmbientAlgebra 2 2)) (tube J) := ⟨contDiffOn_const, fun _ _ => one_mem _⟩
    have hKU : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (fun x => star (normalizedCocycleAverage kg (γ0 * h'') (F.lattice n) (a n) x)) (tube J) := by
      filter_upwards [hG1, hsm1] with n hn hs
      exact isSmoothUnitaryOn_star_normalizedCocycleAverage hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 hk hb0u hs
    have h3 := tendstoSmoothLocally_fieldGaugeTransform hTo hsK h2 hKU h1U
    have h4 : TendstoSmoothLocally (l : Filter ι) (tube J) (F.gaugeTransformedField fun n => intertwinedGauge kg (γ0 * h'') (F.lattice n) (a n) (G n)) (pullback z') := by
      refine tendstoSmoothLocally_congr h3 ?_ ((fieldGaugeTransform_smooth_affine_mul_kernel hTo hZc.contDiffOn h1U).2.2.2 1 one_mem_ineffectiveKernel)
      filter_upwards [hG1, hKU] with n hn hKn
      have hU2 : IsSmoothUnitaryOn (fun x => sk x * G n x) (tube J) :=
        ⟨hskJ.contDiffOn.mul hn.2.1.contDiffOn, fun x hx => mul_mem (hskJ.mem_unitary x hx) (hn.2.1.mem_unitary x hx)⟩
      intro x hx
      rw [(fieldGaugeTransform_smooth_affine_mul_kernel hTo hn.1 hU2).2.2.1 _ hKn hx]
      have e : intertwinedGauge kg (γ0 * h'') (F.lattice n) (a n) (G n) =
          fun y => star (normalizedCocycleAverage kg (γ0 * h'') (F.lattice n) (a n) y) * (star (kg (planeComplexCoord y)) * G n y) := by
        funext y; simp only [intertwinedGauge, mul_assoc]
      simp only [TubeFieldFamily.gaugeTransformedField, hskdef]
      rw [e]
    exact eventually_jetLe_sub_of_tendstoSmoothLocally h4 ((hbox 4 J').1) (fun x hx => lt_of_le_of_lt hx.2.2 hJ') m hθ

instance instFactGaugeEquivalentLimitIntertwiner
    [Fact StabilizerInIneffectiveKernel] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact PlaneLiftCompatibility] [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance]
    [Fact BranchedCoverMetricProperties] : Fact GaugeEquivalentLimitIntertwiner := ⟨gaugeIntertwining_holds⟩

end MonopoleEquations
