import MonopoleEquations.NeckSplicingLimits.ChildAtomNormalization
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open ChildAtomRescaling

theorem existsNormalFormResolvingNode_of_existsResolvingNode [Fact ExistsResolvingNode] [Fact ResolvingNodeAffineInvariance] [Fact ChartLimitMassIdentity] [Fact WeakLimitAffineReparametrization] [Fact CoordinatePotentialComparison]
    [Fact EnergyDensityProperties] [Fact LeftRightMulIsDoubleCover] : ExistsNormalFormResolvingNode := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hL a ha
  obtain ⟨v, hv, hsp⟩ := (Fact.out : ExistsResolvingNode) r s V P τ hP ι l C K e A j x₀ R₀ e' hL a ha
  have hmove := (Fact.out : ResolvingNodeAffineInvariance) r s V P τ hP ι l C K e A j x₀ R₀ e' hL a v ha hv hsp
  obtain ⟨-, hsm, hnn, hfs, -, -, hint, hint1, hint2, hm0, -⟩ :=
    (Fact.out : EnergyDensityProperties) r s V P τ hP v.limitConnection hv.limit_isSmoothAntiSelfDual
  have fin : ∀ v', ResolvesAtom (l : Filter ι) e A j x₀ a v' → ∀ w ∈ v'.bubblePoints,
      IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ (v'.childAtom e w) := fun v' hv' => isConcentratingEnergyAtomAt_childAtom P τ hP l hL hv'
  have hmnn : 0 ≤ v.limitConnection.energy := integral_nonneg hnn
  rcases hmnn.lt_or_eq with hpos | hzero
  · obtain ⟨c, κ, hκ, e0, e1, e2⟩ := exists_center_scale_normalized_moments hsm.continuous hnn hint hint1 hint2 hpos
    obtain ⟨v', hv', hsp', hen, -⟩ := hmove c κ 1 hκ norm_one
    have hen'' : v'.limitConnection.energyDensity = fun y => κ ^ 4 * v.limitConnection.energyDensity (c + κ • y) := by
      funext y; rw [hen, (Fact.out : LeftRightMulIsDoubleCover).2.1]; rfl
    have hmass : v'.limitConnection.energy = v.limitConnection.energy := by
      unfold TwoChartConnection.energy; rw [hen'']; exact e0
    refine ⟨v', hv', by rw [hsp'], fun _ => ⟨?_, ?_⟩, fun h0 => absurd (hmass ▸ h0) hpos.ne',
      fin v' hv'⟩
    · rw [hen'']; exact e1
    · rw [hmass]; unfold TwoChartConnection.energy; rw [hen'']; exact e2
  · have hen0 : ∀ y, v.limitConnection.energyDensity y = 0 := fun y => by
      rw [← hfs y, (hm0.1 hzero.symm) y, norm_zero]; ring
    obtain ⟨w, hw, w', hw', hne⟩ := hv.exists_ne_mem_of_energy_eq_zero hzero.symm
    have hκ : 0 < ‖w' - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    obtain ⟨h, hh, hact⟩ := exists_norm_eq_one_leftRightMulCLM_single_eq (‖w' - w‖⁻¹ • (w' - w))
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hκ.ne'])
    obtain ⟨v', hv', hsp', hen, hK⟩ := hmove w ‖w' - w‖ h hκ hh
    have hmass' : v'.limitConnection.energy = 0 := by
      unfold TwoChartConnection.energy; simp [hen, hen0]
    refine ⟨v', hv', by rw [hsp'], fun hp => absurd hmass' hp.ne', fun _ => ⟨?_, ?_⟩, fin v' hv'⟩
    · rw [hK]; simpa using hw
    · rw [hK, hact, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul,
        show w + (w' - w) = w' by abel]
      exact hw'

instance instFactAtomResolution
    [Fact ExistsResolvingNode] [Fact ResolvingNodeAffineInvariance] [Fact ChartLimitMassIdentity] [Fact WeakLimitAffineReparametrization] [Fact CoordinatePotentialComparison] [Fact EnergyDensityProperties]
    [Fact LeftRightMulIsDoubleCover] : Fact ExistsNormalFormResolvingNode := ⟨existsNormalFormResolvingNode_of_existsResolvingNode⟩

end MonopoleEquations
