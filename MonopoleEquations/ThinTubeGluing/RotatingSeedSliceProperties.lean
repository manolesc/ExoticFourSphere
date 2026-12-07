import MonopoleEquations.ThinTubeGluing.ConjugatedUnitarizer
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions MomentMapSlice

theorem rotatingSeedSliceProperties [Fact ExistsOrbitTubularNeighborhood] [Fact FreeActionNearOrbit] [Fact FrameChangeActionProperties] [Fact NormalizedOneAddIsGaugeChart] : RotatingSeedSliceProperties := by
  have hA : FrameChangeActionProperties := Fact.out
  have hNN : NormalizedOneAddIsGaugeChart := Fact.out
  obtain ⟨δN, hδN, hNF⟩ := (Fact.out : FreeActionNearOrbit)
  have hN : ∀ v, NearBasePointOrbit δN v → ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖ := fun v hv => (hNF v hv).2
  obtain ⟨δa, hδa, Hinj⟩ := exists_pos_eq_zero_of_gaugeAction_mem_orthogonalSlice hδN hN
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  obtain ⟨δz, hδz, Kz, hKz, r, hr, hKr, Ze0, hZs, hZ⟩ := exists_contDiffOn_unitarizer_of_injective hNN hδa Hinj
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max (1 / δN) Kz := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; exact lt_max_of_lt_right hKz
  have hK1 : 1 / δN ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hKz' : Kz ≤ K := by rw [hKdef]; exact le_max_right _ _
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ₁ : ℝ, δ₁ = min (min δN δa) (min δ₀ (min δz (r / (2 * K)))) := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := by
    rw [hδ₁def]
    exact lt_min (lt_min hδN hδa) (lt_min hδ₀ (lt_min hδz (div_pos hr (by linarith))))
  have h1N : δ₁ ≤ δN := by rw [hδ₁def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have h1a : δ₁ ≤ δa := by rw [hδ₁def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have h10 : δ₁ ≤ δ₀ := by rw [hδ₁def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h1z : δ₁ ≤ δz := by
    rw [hδ₁def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h1r : δ₁ ≤ r / (2 * K) := by
    rw [hδ₁def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hKδ : K * δ₁ < r := by
    calc K * δ₁ ≤ K * (r / (2 * K)) := mul_le_mul_of_nonneg_left h1r hK.le
      _ = r / 2 := by field_simp
      _ < r := by linarith
  refine ⟨δ₁, hδ₁, K, hK, fun y hy => ?_⟩
  have hunit : ∀ x : RealFourSpace, ∀ w : MatterSpace, ‖w‖ < δ₁ → IsUnit (sliceEquationMap (rotatingSeedOfType y x) w) := fun x w hw =>
    isUnit_sliceEquationMap _ _ fun ξ hm => eq_zero_of_gaugeAction_constantFrameChange_mem_slice Hinj (norm_canonicalQuaternionFrame x) (canonicalTorusFrame_mem_unitary hA y x) w (lt_of_lt_of_le hw h1a) ξ hm
  refine ⟨contDiffOn_rotatingSeed hA y hy, typeIsotropy_mem_unitary hA y, isUnitaryGauge_iff hA y,
    fun L x hx => ⟨rotatingSeed_eq_positiveAction_screwMotion hA y hy L x hx, (rotatingSeed_translation y L x).symm⟩,
    fun x v g hg h1 h2 => mem_ineffectiveKernel_of_isUnitaryGauge hA hT y h10 x v g hg h1 h2, fun x w hw ξ => ⟨?_, ?_⟩,
    fun q => sliceSolutionMap (rotatingSeedOfType y q.1) q.2, fun q => conjugatedUnitarizer Ze0 (canonicalQuaternionFrame q.1) (canonicalTorusFrame y q.1) q.2, ?_, ?_, ?_⟩
  · have h0 : δN * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ (rotatingSeedOfType y x + w)‖ :=
      mul_norm_le_norm_gaugeAction_constantFrameChange_add hδN hN (norm_canonicalQuaternionFrame x) (canonicalTorusFrame_mem_unitary hA y x) w (lt_of_lt_of_le hw h1N) ξ
    calc ‖ξ‖ = 1 / δN * (δN * ‖ξ‖) := by field_simp
      _ ≤ 1 / δN * ‖infinitesimalRepresentation ξ (rotatingSeedOfType y x + w)‖ := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ K * ‖infinitesimalRepresentation ξ (rotatingSeedOfType y x + w)‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
  · intro hm
    exact eq_zero_of_gaugeAction_constantFrameChange_mem_slice Hinj (norm_canonicalQuaternionFrame x) (canonicalTorusFrame_mem_unitary hA y x) w (lt_of_lt_of_le hw h1a) ξ hm
  · intro q hq
    have hx : planeComplexCoord q.1 ≠ 0 := hq.1
    have hw : ‖q.2‖ < δ₁ := mem_ball_zero_iff.1 hq.2
    have hs : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => rotatingSeedOfType y q.1) q :=
      ((contDiffOn_rotatingSeed hA y hy).contDiffAt (isOpen_complexCoord_ne_zero.mem_nhds hx)).comp q contDiffAt_fst
    exact (contDiffAt_sliceSolutionMap _ _ q hs contDiffAt_snd (hunit q.1 q.2 hw)).contDiffWithinAt
  · intro q hq
    have hx : planeComplexCoord q.1 ≠ 0 := hq.1
    have hw : ‖q.2‖ < δ₁ := mem_ball_zero_iff.1 hq.2
    refine ContDiffAt.contDiffWithinAt ?_
    have hopen : IsOpen ({x : RealFourSpace | planeComplexCoord x ≠ 0} ×ˢ ball (0 : MatterSpace) δ₁) := isOpen_complexCoord_ne_zero.prod isOpen_ball
    obtain ⟨b, hb, hbS⟩ : ∃ b : RealFourSpace → ℝ, ContDiffAt ℝ ∞ b q.1 ∧
        ∀ x, planeComplexCoord x ≠ 0 → rotatingSeed y (b x) = rotatingSeed y (Complex.arg (planeComplexCoord x)) := by
      by_cases hs : planeComplexCoord q.1 ∈ Complex.slitPlane
      · exact ⟨fun x => Complex.arg (planeComplexCoord x), (contDiffAt_arg hs).comp q.1 contDiff_complexCoord.contDiffAt,
          fun x _ => rfl⟩
      · exact ⟨fun x => Complex.arg (-planeComplexCoord x) + Real.pi,
          ((contDiffAt_arg (neg_mem_slitPlane_of_not_mem hx hs)).comp q.1 contDiff_complexCoord.neg.contDiffAt).add contDiffAt_const,
          fun x hx' => (rotatingSeed_arg_eq_arg_neg_add_pi hA y hy hx').symm⟩
    have hZ1 := contDiffAt_conjugatedUnitarizer_torusFrameChange hA y hZs (b := b) q hb (lt_of_lt_of_le hw h1z)
    refine hZ1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    have hx' : planeComplexCoord q'.1 ≠ 0 := hq'.1
    have hw' : ‖q'.2‖ < δz := lt_of_lt_of_le (mem_ball_zero_iff.1 hq'.2) h1z
    have he : constantFrameChange (canonicalQuaternionFrame q'.1) (canonicalTorusFrame y q'.1) basePointSpinor = constantFrameChange (quaternionExpJ (-(b q'.1 / 2) / 2)) (torusFrameChange y (b q'.1)) basePointSpinor :=
      (hbS q'.1 hx').symm
    exact conjugatedUnitarizer_eq_of_constantFrameChange_eq hNN hZ (norm_quaternionExpJ _) (torusFrameChange_mem_unitary hA y _) hKz hKr (norm_canonicalQuaternionFrame _) (canonicalTorusFrame_mem_unitary hA y _) he q'.2 hw'
  · intro x w hx hw
    obtain ⟨a1, a2, a3, a4⟩ := conjugatedUnitarizer_spec hNN hZ (norm_canonicalQuaternionFrame x) (canonicalTorusFrame_mem_unitary hA y x) w (lt_of_lt_of_le hw h1z)
    exact ⟨fun φ => sub_gaugeAction_sliceSolutionMap_mem_orthogonalSlice _ _ (hunit x w hw) φ, a1,
      le_trans a2 (mul_le_mul_of_nonneg_right hKz' (norm_nonneg _)),
      le_trans a3 (mul_le_mul_of_nonneg_right hKz' (norm_nonneg _)),
      fun η hη hsl => a4 η (lt_of_le_of_lt hη hKδ) hsl⟩

instance instFactRotatingSeedSliceProperties [Fact ExistsOrbitTubularNeighborhood] [Fact FreeActionNearOrbit]
    [Fact FrameChangeActionProperties] [Fact NormalizedOneAddIsGaugeChart] : Fact RotatingSeedSliceProperties := ⟨rotatingSeedSliceProperties⟩

end MonopoleEquations
