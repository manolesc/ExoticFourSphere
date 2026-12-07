import MonopoleEquations.APrioriEstimates.GaugeInvariantsOfLocalEquivalence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

open LocalUnitaryGauge in
theorem norms_eq_of_isLocallyGaugeEquivalent [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] {D : LocalConfiguration 2 2 RepresentationSpace} (f : RealFourSpace → ℝ)
    {A' : GaugePotential 2 2} {Ψ' : RealFourSpace → RepresentationSpace} (hok : D.IsSmooth) (hl : D.IsLocallyGaugeEquivalent A' Ψ') {y : RealFourSpace} (hy : y ∈ D.domain) :
    ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv D.frame f A' Ψ' y)‖ = ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv D.frame f D.potential D.spinor y)‖ ∧
    ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame A' Ψ' y‖ = ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame D.potential D.spinor y‖ := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨r, hr, g, hb, hu, hAe, hΦe, he⟩ := exists_ball_gaugeTransform_of_isLocallyGaugeEquivalent hl hy
  have hokB : (D.restrict (ball y r)).IsSmooth :=
    ⟨isSmoothOn_mono hok.frame_isSmoothOn isOpen_ball hb, hok.potential_contDiffOn.mono hb, hok.spinor_contDiffOn.mono hb⟩
  have hyB : y ∈ ball y r := mem_ball_self hr
  have hgu := hu.mem_unitary y hyB
  obtain ⟨-, hF, hgd, -, -, hAdn, -, -⟩ := (Fact.out : CurvatureGaugeCovariant) 2 2 D.frame _ D.potential g hokB.frame_isSmoothOn hokB.potential_contDiffOn hu
  obtain ⟨-, H⟩ := (Fact.out : GaugeInvarianceProperties) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hP (D.restrict (ball y r)) g hokB hu
  obtain ⟨-, -, -, -, hη, -, -⟩ := H y hyB
  constructor
  · rw [twistedCovariantDeriv_congr D.frame f hAe hΦe]
    have hdg : DifferentiableAt ℝ g y :=
      (hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hyB)).differentiableAt (by simp)
    have hdΦ : DifferentiableAt ℝ D.spinor y :=
      (hok.spinor_contDiffOn.contDiffAt (hok.frame_isSmoothOn.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hc : twistedCovariantDeriv D.frame f (gaugeTransform D.frame g D.potential) (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) y =
        WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.groupAction (g y) (twistedCovariantDeriv D.frame f D.potential D.spinor y i) := by
      ext1 i
      exact covariantDerivAlong_groupAction (A := D.potential) hP i ((D.frame.connectionFormICoeff y i + quarterComplexGradient D.frame f y i) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0))
        (by rw [mul_smul_comm, smul_mul_assoc, hP.groupAction_commute_quaternionMul]) rfl rfl (hgd y hyB i) hdg hdΦ
    have hs : principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv D.frame f (gaugeTransform D.frame g D.potential) (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) y) =
        bifundamentalDoubletFirstRep.groupAction (g y) (principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv D.frame f D.potential D.spinor y)) := by
      rw [hc]
      simp [principalSymbol, QuaternionicRepresentation.symbol, map_sum, groupAction_quaternionMul_apply hP]
    rw [hs, hP.norm_groupAction hgu]
  · rw [weightedDensity_congr bifundamentalDoubletFirstRep firstRepCouplings D.frame hAe hΦe]
    exact norm_selfDualTensor_map_of_isometry _ (hAdn y hyB) _ _ fun a => hη a

end LocalIntegralEstimate
end MonopoleEquations
