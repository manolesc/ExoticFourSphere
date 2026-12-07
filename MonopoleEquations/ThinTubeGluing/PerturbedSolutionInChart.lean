import MonopoleEquations.ThinTubeGluing.FieldEquationsInChart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {ρ R₁ R₂ K : ℝ} {Nz : ℂ → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace} {x₀ : RealFourSpace}

lemma contDiffOn_spinorInChart (hsol : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c) (hx : 3 ≤ threeHalvesRadius x₀) (hρ : threeHalvesRadius x₀ + 1 < ρ) :
    ContDiffOn ℝ ∞ (spinorInChart x₀ c) (ball 0 1) := by
  have hk := contDiffOn_spinFrameChange hx
  have hq : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.positiveAction (spinFrameChange x₀ y)) (ball 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.quaternionMul (spinFrameChange x₀ y).1) (ball 0 1) :=
      bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn ((ContinuousLinearMap.fst ℝ ℍ (ℍ × GaugeAmbientAlgebra 2 2)).contDiff.comp_contDiffOn hk)
    have h2 : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.groupAction (spinFrameChange x₀ y).2.2) (ball 0 1) :=
      bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn (((ContinuousLinearMap.snd ℝ ℍ (GaugeAmbientAlgebra 2 2)).comp
        (ContinuousLinearMap.snd ℝ ℍ (ℍ × GaugeAmbientAlgebra 2 2))).contDiff.comp_contDiffOn hk)
    exact h1.mul h2
  have hw : ContDiffOn ℝ ∞ (fun y => (c (pulledChart x₀ y)).snd) (ball 0 1) :=
    (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn (hsol.1.comp (contDiffOn_pulledChart hx) (mapsTo_pulledChart_ball_tube hx hρ))
  exact hq.clm_apply hw

theorem localDataInChart_isPerturbedSolution (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) (hB : JetBoundedBy 12 (fun _ => K) Nz) (hsol : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c)
    (hbd : ∀ x ∈ tube ρ, ‖(c x).snd‖ ≤ K) (hx : 3 ≤ threeHalvesRadius x₀) (hρ : threeHalvesRadius x₀ + 1 < ρ) :
    (localDataInChart x₀ c).IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings (gaugeRhsInChart x₀ Nz) (spinorRhsInChart x₀ Nz) 12 (max K frameBoundConst) where
  isSmooth := ⟨warpedFrame_isSmoothOn _ _ isOpen_ball, (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential (isTransition_pulledChart hx hρ) (contDiffOn_potentialPart hsol.1),
    contDiffOn_spinorInChart hsol hx hρ⟩
  frameBoundedOn := fun y hy => ⟨((warpedFrame_frameBoundedOn _ _ y hy).1).trans (le_max_right _ _),
    fun j hj => ((warpedFrame_frameBoundedOn _ _ y hy).2 j hj).trans (le_max_right _ _)⟩
  curvatureNonlinearity_bounded := fun a =>
    ⟨(((gaugeComponentProj a).contDiff.comp (hN.contDiff.comp ((contDiff_translatedCylinderPoint x₀).prodMap contDiff_id))).contDiffOn),
      fun j hj x _ v _ => (norm_iteratedFDeriv_comp_translatedCylinderPoint_le hN hB (gaugeComponentProj a) (norm_gaugeComponentProj_le_one a) x₀ hj (x, v)).trans (le_max_left _ _)⟩
  spinorNonlinearity_bounded := ⟨(((orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp (hN.contDiff.comp ((contDiff_translatedCylinderPoint x₀).prodMap contDiff_id))).contDiffOn),
      fun j hj x _ v _ => (norm_iteratedFDeriv_comp_translatedCylinderPoint_le hN hB _ norm_orthogonalSumSnd_le_one x₀ hj (x, v)).trans (le_max_left _ _)⟩
  curvatureNonlinearity_equivariant := fun a x _ g hg v => by
    simp only [gaugeRhsInChart, gaugeComponentProj, ContinuousLinearMap.comp_apply]
    rw [hN.map_groupAction _ g hg v, equationSymmetryAction_apply]
    exact selfDualTensorMap_one_apply _ _ a
  spinorNonlinearity_equivariant := fun x _ g hg v => by
    simp only [spinorRhsInChart]
    rw [hN.map_groupAction _ g hg v, equationSymmetryAction_apply]
    simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
  norm_spinor_le := fun y hy => by
    show ‖bifundamentalDoubletFirstRep.positiveAction (spinFrameChange x₀ y) _‖ ≤ _
    rw [((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary (spinFrameChange_mem_unitary x₀ y)).1]
    exact (hbd _ (mapsTo_pulledChart_ball_tube hx hρ hy)).trans (le_max_left _ _)
  curvatureResidual_eq := fun a y hy => by
    show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (complexCoordFrame x₀) (potentialInChart x₀ c) (spinorInChart x₀ c) y a = _
    rw [(curvatureResidual_and_chiralOperator_eq_rhs_in_chart hN hsol hx hρ hy).1]; rfl
  chiralOperator_eq := fun y hy => (curvatureResidual_and_chiralOperator_eq_rhs_in_chart hN hsol hx hρ hy).2
end

lemma one_add_sq_div_four_le_cosh (x : ℝ) : 1 + x ^ 2 / 4 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h2 := Real.add_one_le_exp (-|x|)
  have : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

lemma one_le_baseCosh_and_threeHalvesRadius_le_mul (x₀ : RealFourSpace) : 1 ≤ baseCoshRe x₀ ∧ 1 ≤ baseCoshIm x₀ ∧ threeHalvesRadius x₀ ≤ baseCoshRe x₀ * baseCoshIm x₀ := by
  refine ⟨Real.one_le_cosh _, Real.one_le_cosh _, ?_⟩
  show ‖baseCylinderPoint x₀‖ ≤ Real.cosh (baseCylinderPoint x₀).re * Real.cosh (baseCylinderPoint x₀).im
  set z := baseCylinderPoint x₀
  have ha := one_add_sq_div_four_le_cosh z.re
  have hb := one_add_sq_div_four_le_cosh z.im
  have hm : (1 + z.re ^ 2 / 4) * (1 + z.im ^ 2 / 4) ≤ Real.cosh z.re * Real.cosh z.im :=
    mul_le_mul ha hb (by positivity) (by linarith [Real.one_le_cosh z.re])
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_nonneg (‖z‖ / 2 - 1), mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]
end BranchedChartPullback
end MonopoleEquations
