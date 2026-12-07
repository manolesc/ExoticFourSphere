import MonopoleEquations.ThinTubeGluing.GluedKernelCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GluedKernelCutoff

theorem contDiff_gluedUnitarizer [Fact SmoothEquivariantSliceCorrection] [Fact RotatingSeedSliceProperties] [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] :
    ∃ θX > 0, ∀ R₁ R₂ e y δ R zU, δ ≤ θX → IsNormalizedModelSolution R₁ R₂ e y δ R zU → ContDiff ℝ ∞ (gluedUnitarizer R y zU) := by
  obtain ⟨δX, hδX, KX, hKX, OX, hOX, hXsm, hXO, -, -⟩ := (Fact.out : SmoothEquivariantSliceCorrection)
  refine ⟨δX / 2, by positivity, fun R₁ R₂ e y δ R zU hδ hM => ?_⟩
  have hCA := (Fact.out : CoverCoordinateDeckProperties)
  have hAA := (Fact.out : FrameChangeActionProperties)
  have hsR : Continuous threeHalvesRadius := hCA.2.2.2.1
  have hR : 6 ≤ R := by have := hM.radius_bounds; linarith
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : threeHalvesRadius x < R - 1 / 2
  · have h0 : gluedUnitarizer R y zU =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt hsR continuous_const).mem_nhds hx] with u hu
      simp only [gluedUnitarizer, cutoffUpToRadius_eq_zero (le_of_lt hu), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  push_neg at hx
  set V : Set RealFourSpace := {u | R - 1 < threeHalvesRadius u} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const hsR
  have hxV : x ∈ V := show R - 1 < threeHalvesRadius x by linarith
  have hpz : ∀ u ∈ V, planeComplexCoord u ≠ 0 := fun u hu h => by
    have h1 : threeHalvesRadius u = ‖planeComplexCoord u‖ ^ (3 / 2 : ℝ) := (hCA.2.2.2.2.2.1 u).1
    rw [h, norm_zero, Real.zero_rpow (by norm_num)] at h1
    have : R - 1 < threeHalvesRadius u := hu
    linarith
  have hsdY : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0} := by
    obtain ⟨δ₁, -, K₁, -, hU⟩ := (Fact.out : RotatingSeedSliceProperties)
    exact (hU y hM.type_mem_typical).1
  have hsdV : ContDiffOn ℝ ∞ (fun u => bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne) V :=
    (hsdY.mono fun u hu => hpz u hu)
  have hzU : ContDiff ℝ ∞ (fun u => (pullback zU u).snd) :=
    (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp (hM.isEquivariantFiniteDefectSolution.contDiff.comp contDiff_complexCoord)
  have hunit : ∀ u, branchedFrameChange y (planeComplexCoord u) ∈ unitary (SpinGaugeMonoid 2 2) := fun u =>
    hAA.2.2.2.2.1 _ _ (hAA.2.2.2.2.2.2.2.2.2.1 _ _)
  have hmaps : MapsTo (fun u => (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne, (pullback zU u).snd)) V OX := fun u hu => by
    have hu2 : R - 2 ≤ threeHalvesRadius u := by have : R - 1 < threeHalvesRadius u := hu; linarith
    have h1 := (hM.isUnitaryGauge_far u hu2).2
    have h2 : (toBranchedFrame y hyperbolicProductSeed (planeComplexCoord u)).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne := by
      simp only [toBranchedFrame, toBranchedFrameVariation, WithLp.add_snd, fieldSymmetryAction_snd]
      show bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) basePointSpinor + (0 : MatterSpace) = _
      rw [add_zero]; rfl
    have h3 : ‖(pullback zU u).snd - bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne‖ ≤ δX := by
      rw [← h2, ← WithLp.sub_snd]
      exact (norm_directSum_snd_le _).trans (h1.le.trans (hδ.trans (by linarith)))
    exact (hXO _ (hunit u) _ h3).1
  have hXi : ContDiffOn ℝ ∞ ((fun p : MatterSpace × MatterSpace => linearUnitarizer p.1 p.2) ∘
      (fun u => ((bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord u)) firstRepBasePointAtOne : MatterSpace), (pullback zU u).snd))) V :=
    ContDiffOn.comp (g := fun p : MatterSpace × MatterSpace => linearUnitarizer p.1 p.2) hXsm (hsdV.prodMk hzU.contDiffOn) hmaps
  have hF : ContDiffOn ℝ ∞ (fun u => cutoffUpToRadius R (threeHalvesRadius u)) V :=
    (contDiff_cutoffUpToRadius R).comp_contDiffOn (hCA.2.2.2.2.1.mono fun u hu => hpz u hu)
  have hL : ContDiffOn ℝ ∞ (gluedUnitarizer R y zU) V :=
    (hF.smul (hXi.clm_comp (contDiffOn_const (c := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)))).congr fun u _ => rfl
  exact hL.contDiffAt (hVo.mem_nhds hxV)

end GluedKernelCutoff
end MonopoleEquations
