import MonopoleEquations.ThinTubeGluing.DeckTransformJetNormInvariance
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicEquationJetBounds


theorem norm_orthogonalSumFst_le_one (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : ‖orthogonalSumFst W W'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact WithLp.norm_fst_le (x := v)

theorem norm_orthogonalSumSnd_le_one (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : ‖orthogonalSumSnd W W'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact WithLp.norm_snd_le (x := v)

theorem norm_piLpProj_le_one (a : Fin 3) : ‖piLpProj GaugeAlgebra a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact PiLp.norm_apply_le v a

theorem smoothBoundedNonlinearity_comp_of_norm_le_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Lm : EquationSpace →L[ℝ] W)
    (hL : ‖Lm‖ ≤ 1) {N : RealFourSpace → MatterSpace → EquationSpace} {U U' : Set RealFourSpace} {k : ℕ} {K : ℝ} (hU' : IsOpen U')
    (hsm : ContDiffOn ℝ ∞ (uncurriedEquation N) (U' ×ˢ univ)) (hsub : U ⊆ U')
    (hN : ∀ y ∈ U, ∀ v, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y, v)‖ ≤ K) :
    SmoothBoundedNonlinearity (fun p => Lm (uncurriedEquation N p)) U k K := by
  refine ⟨(Lm.contDiff.comp_contDiffOn hsm).mono (prod_mono hsub subset_rfl), fun j hj y hy v _ => ?_⟩
  have hat : ContDiffAt ℝ ∞ (uncurriedEquation N) (y, v) :=
    hsm.contDiffAt ((hU'.prod isOpen_univ).mem_nhds ⟨hsub hy, mem_univ _⟩)
  have h1 := Lm.norm_iteratedFDeriv_comp_left (f := uncurriedEquation N) (x := (y, v)) hat (n := j)
    (by exact_mod_cast le_top)
  have h2 := hN y hy v j hj
  have h3 : 0 ≤ ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y, v)‖ := norm_nonneg _
  calc _ = ‖iteratedFDeriv ℝ j (Lm ∘ uncurriedEquation N) (y, v)‖ := rfl
    _ ≤ ‖Lm‖ * ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y, v)‖ := h1
    _ ≤ 1 * K := mul_le_mul hL h2 h3 zero_le_one
    _ = K := one_mul K

theorem isPerturbedSolution_ballLocalConfiguration [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace} {x : RealFourSpace} {r : ℝ}
    {k : ℕ} {K : ℝ} (hB : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hS : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c) (_hr : 0 < r)
    (hsub : ball x r ⊆ tube ρ) (hfr : FrameBoundedOn branchedCoverMetric.orthonormalFrame (ball x r) k K)
    (hN : ∀ y ∈ ball x r, ∀ v, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y, v)‖ ≤ K)
    (hΦ : ∀ y ∈ ball x r, ‖(c y).snd‖ ≤ K) :
    (ballLocalConfiguration x r c).IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings (gaugeEquationComponent N) (matterEquationComponent N) k K := by
  have hV := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hTT : IsOpen (tube ρ) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
  have hsm : ContDiffOn ℝ ∞ (uncurriedEquation N) (tube ρ ×ˢ univ) := hB.contDiffOn_rhs
  have hc : ContDiffOn ℝ ∞ c (ball x r) := hS.1.mono hsub
  refine ⟨⟨branchedCoverMetric_orthonormalFrame_isSmoothOn.mono isOpen_ball (subset_univ _), ?_, ?_⟩, hfr, fun a => ?_, ?_, ?_, ?_, hΦ, ?_, ?_⟩
  · exact (orthogonalSumFst _ _).contDiff.comp_contDiffOn hc
  · exact (orthogonalSumSnd _ _).contDiff.comp_contDiffOn hc
  · exact smoothBoundedNonlinearity_comp_of_norm_le_one (piLpProj GaugeAlgebra a ∘L orthogonalSumFst _ _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul (norm_piLpProj_le_one a) (norm_orthogonalSumFst_le_one _ _) (norm_nonneg _) zero_le_one))
      hTT hsm hsub hN
  · exact smoothBoundedNonlinearity_comp_of_norm_le_one (orthogonalSumSnd _ _) (norm_orthogonalSumSnd_le_one _ _) hTT hsm hsub hN
  · intro a y hy g hg v
    have h := hB.map_groupAction y (hsub hy) g hg v
    show (N y (bifundamentalDoubletFirstRep.groupAction g v)).fst a = InfinitesimalGaugeAlgebra.adjointAction g ((N y v).fst a)
    rw [h]
    show (selfDualTensorMap (1 : ℍ) (InfinitesimalGaugeAlgebra.adjointAction g) (N y v).fst) a = _
    simp [selfDualTensorMap, conjImMatrix_one]
  · intro y hy g hg v
    have h := hB.map_groupAction y (hsub hy) g hg v
    show (N y (bifundamentalDoubletFirstRep.groupAction g v)).snd = bifundamentalDoubletFirstRep.groupAction g ((N y v).snd)
    rw [h]
    show bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), g) (N y v).snd = _
    simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one]
  · intro a y hy
    have h := hS.2 y (hsub hy)
    show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart c) (spinorPart c) y a = (N y (c y).snd).fst a
    rw [← h]; rfl
  · intro y hy
    have h := hS.2 y (hsub hy)
    show bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (potentialPart c) (spinorPart c) y = (N y (c y).snd).snd
    rw [← h]; rfl

theorem contDiffOn_fieldStrength {e : Frame} {B : GaugePotential 2 2} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fieldStrength e B) U := by
  have hc : ∀ j, ContDiffOn ℝ ∞ (fun y => B y j) U := contDiffOn_piLp_iff.1 hA
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (hc j) i).sub (he.contDiffOn_directionalDeriv (hc i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hc i)).clm_apply (hc j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (hc k))

theorem isCompact_slab [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) (a T : ℝ) :
    IsCompact {y : RealFourSpace | |y 1 - x 1| ≤ a ∧ |y 3 - x 3| ≤ a ∧ 0 ≤ threeHalvesRadius y ∧ threeHalvesRadius y ≤ T} := by
  have hsR : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  have h1 : Continuous fun y : RealFourSpace => y 1 := (EuclideanSpace.proj (1 : Fin 4)).continuous
  have h3 : Continuous fun y : RealFourSpace => y 3 := (EuclideanSpace.proj (3 : Fin 4)).continuous
  apply Metric.isCompact_of_isClosed_isBounded
  · refine ((isClosed_le ((h1.sub continuous_const).abs) continuous_const).inter
      ((isClosed_le ((h3.sub continuous_const).abs) continuous_const).inter
      ((isClosed_le continuous_const hsR).inter (isClosed_le hsR continuous_const))))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨√((max 1 T) ^ 2 + (|x 1| + a) ^ 2 + (|x 3| + a) ^ 2), fun y hy => ?_⟩
    obtain ⟨hy1, hy3, -, hyT⟩ := hy
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_eq_norm_complexCoord_sq_add_sq]
    have hp := norm_complexCoord_le_max_of_threeHalvesRadius_le hyT
    have hp2 : ‖planeComplexCoord y‖ ^ 2 ≤ (max 1 T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have e1 : |y 1| ≤ |x 1| + a := by
      have := abs_sub_abs_le_abs_sub (y 1) (x 1); linarith
    have e3 : |y 3| ≤ |x 3| + a := by
      have := abs_sub_abs_le_abs_sub (y 3) (x 3); linarith
    have f1 : y 1 ^ 2 ≤ (|x 1| + a) ^ 2 := by
      rw [← sq_abs (y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
    have f3 : y 3 ^ 2 ≤ (|x 3| + a) ^ 2 := by
      rw [← sq_abs (y 3)]; exact pow_le_pow_left₀ (abs_nonneg _) e3 2
    linarith

theorem integral_ball_norm_antiSelfDualFieldStrength_sq_le [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance] {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace}
    {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {J a K : ℝ} (hB : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hX : IsDeckEquivariantField L ρ h c) (hS : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c) (hJ : sqMaxOneAddOne J < ρ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hK : L.normalizedIntegral 0 (sqMaxOneAddOne J) (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) x‖ ^ 2) ≤ K) {x : RealFourSpace} (hx : threeHalvesRadius x < J) {r : ℝ} (hr : r ≤ a) :
    (∫ y in ball x r, ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) y‖ ^ 2 * branchedCoverMetric.orthonormalFrame.volumeDensity y) ≤ 4 * (a + L.mesh) ^ 2 * K := by
  have hvol : ∀ y, branchedCoverMetric.orthonormalFrame.volumeDensity y = branchedCoverMetric.volumeDensity (planeComplexCoord y) := fun y => ((Fact.out : CoverCoordinateDeckProperties).2.1 y).1
  have hvc : Continuous fun y => branchedCoverMetric.volumeDensity (planeComplexCoord y) := (Fact.out : CoverCoordinateDeckProperties).2.2.1
  have hTT : IsOpen (tube ρ) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
  set u : RealFourSpace → ℝ := fun y => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) y‖ ^ 2 with hu_def
  have hEq := (Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hB
  have hDI : IsDeckInvariant L ρ u := (hEq.2 h hh c hS.1 hX).2.1
  have hA : ContDiffOn ℝ ∞ (potentialPart c) (tube ρ) := by exact (orthogonalSumFst _ _).contDiff.comp_contDiffOn hS.1
  have hu : ContinuousOn u (tube ρ) :=
    ((antiSelfDualComponents GaugeAlgebra).continuous.comp_continuousOn
      (contDiffOn_fieldStrength (branchedCoverMetric_orthonormalFrame_isSmoothOn.mono hTT (subset_univ _)) hA).continuousOn).norm.pow 2
  have hPB := (Fact.out : NormalizedIntegralProperties) L ρ u hu (fun _ _ => sq_nonneg _) 0 (sqMaxOneAddOne J) hJ
  have hslab := hPB.2.2.2.2.2.2.2 hDI (x 1) (x 3) a a ha ha
  set S := {y : RealFourSpace | |y 1 - x 1| ≤ a ∧ |y 3 - x 3| ≤ a ∧ 0 ≤ threeHalvesRadius y ∧ threeHalvesRadius y ≤ sqMaxOneAddOne J} with hS_def
  have hST : S ⊆ tube ρ := fun y hy => lt_of_le_of_lt hy.2.2.2 hJ
  have hsub : ball x r ⊆ S := by
    intro y hy
    have hyx : ‖y - x‖ < r := by rwa [mem_ball, dist_eq_norm] at hy
    have h1 := abs_apply_le_norm (y - x) 1
    have h3 := abs_apply_le_norm (y - x) 3
    simp only [PiLp.sub_apply] at h1 h3
    refine ⟨by linarith, by linarith, (threeHalvesRadius_eq_rpow_and_ofCoords_complexCoord y).2.1, (threeHalvesRadius_lt_sqMaxOneAddOne_of_mem_ball hx ?_).le⟩
    rw [mem_ball, dist_eq_norm]; linarith
  have hint : IntegrableOn (fun y => u y * branchedCoverMetric.volumeDensity (planeComplexCoord y)) S :=
    ((hu.mono hST).mul hvc.continuousOn).integrableOn_compact (isCompact_slab x a (sqMaxOneAddOne J))
  have hnn : ∀ y, 0 ≤ u y * branchedCoverMetric.volumeDensity (planeComplexCoord y) := fun y =>
    mul_nonneg (sq_nonneg _) ((Fact.out : CoverCoordinateDeckProperties).2.1 y).2.le
  calc (∫ y in ball x r, ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) y‖ ^ 2 * branchedCoverMetric.orthonormalFrame.volumeDensity y)
      = ∫ y in ball x r, u y * branchedCoverMetric.volumeDensity (planeComplexCoord y) := by simp only [hvol, hu_def]
    _ ≤ ∫ y in S, u y * branchedCoverMetric.volumeDensity (planeComplexCoord y) :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall hnn) hsub.eventuallyLE
    _ ≤ 4 * (a + L.mesh) * (a + L.mesh) * L.normalizedIntegral 0 (sqMaxOneAddOne J) u := hslab
    _ ≤ 4 * (a + L.mesh) ^ 2 * K := by
        have hm0 : 0 ≤ L.mesh := le_max_of_le_left (abs_nonneg _)
        have : 0 ≤ 4 * (a + L.mesh) * (a + L.mesh) := by
          have : 0 ≤ a + L.mesh := by linarith
          positivity
        nlinarith

end PeriodicEquationJetBounds
end MonopoleEquations
