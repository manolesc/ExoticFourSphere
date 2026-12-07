import MonopoleEquations.ExponentialDecay.SpinConnectionCoefficientBounds
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_bracketIdentities [Fact RepresentationBracketIdentities] : bifundamentalDoubletFirstRep.BracketIdentities := (Fact.out : RepresentationBracketIdentities) 2 2 MatterSpace bifundamentalDoubletFirstRep QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem isOpen_preimage_complexCoord_ball (z₀ : ℂ) : IsOpen (planeComplexCoord ⁻¹' ball z₀ 5) := isOpen_ball.preimage continuous_complexCoord

theorem inner_gaugeConnection_left_eq_neg [Fact RepresentationBracketIdentities] (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) (v w : MatterSpace) :
    ⟪bifundamentalDoubletFirstRep.gaugeConnection A x i v, w⟫ = -⟪v, bifundamentalDoubletFirstRep.gaugeConnection A x i w⟫ := bifundamentalDoubletFirstRep_bracketIdentities.inner_infinitesimalAction_eq_neg _ _ _

theorem contDiffOn_gaugeConnection {A : GaugePotential 2 2} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.gaugeConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have : ContDiffOn ℝ ∞ (fun x => piLpProj GaugeAlgebra i (A x)) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn hA
  exact bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn this

theorem contDiff_selfDualConnectionForm (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm x i) := by
  have : (fun x => (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm x i) = fun x => spinConnectionCoeffs i (planeComplexCoord x) := by
    funext x; exact selfDualConnectionForm_normalized_eq hW hLA z₀ x i
  rw [this]
  exact (contDiff_spinConnectionCoeffs i).comp contDiff_complexCoord

theorem contDiffOn_positiveSpinorConnection (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) {A : GaugePotential 2 2} {U : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => piLpProj GaugeAlgebra i (A x)) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn hA
  exact ((bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp (contDiff_selfDualConnectionForm hW hLA z₀ i)).contDiffOn).add
    (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn h1)

theorem covariantDerivAlong_positiveSpinorConnection_eq (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (j : Fin 4) :
    covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame A) j Φ =
      fun y => covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) j Φ y + bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord y)) (Φ y) := by
  funext y
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply, selfDualConnectionForm_normalized_eq hW hLA]
  abel

theorem covariantDerivAlong_gauge_positiveSpinor_eq [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) {A : GaugePotential 2 2} {Φ : RealFourSpace → MatterSpace}
    {U : Set RealFourSpace} (hU : IsOpen U) (hsm : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hcomm : CovariantDerivCommutatorIdentities) (i j : Fin 4) {x : RealFourSpace} (hx : x ∈ U) :
    covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame A) j Φ) x =
      covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) j Φ) x +
        bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord x) (frameBaseDirections i)) (Φ x) +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord x)) (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ x) := by
  have h1 := (hcomm MatterSpace (normalizedHyperbolicProductMetric z₀).orthonormalFrame U (bifundamentalDoubletFirstRep.gaugeConnection A) Φ hsm (contDiffOn_gaugeConnection hA) hΦ).1 [j]
  have hd1 : DifferentiableAt ℝ (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) j Φ) x := differentiableAt_of_contDiffOn hU h1 hx
  have hΦx : DifferentiableAt ℝ Φ x := differentiableAt_of_contDiffOn hU hΦ hx
  have hσ : DifferentiableAt ℝ (fun y => spinConnectionCoeffs j (planeComplexCoord y)) x :=
    ((contDiff_spinConnectionCoeffs j).comp contDiff_complexCoord).differentiable (by simp) x
  have hq : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord y)) (Φ y)) x :=
    ((bifundamentalDoubletFirstRep.quaternionMul.differentiableAt).comp x hσ).clm_apply hΦx
  rw [covariantDerivAlong_positiveSpinorConnection_eq hW hLA, covariantDerivAlong_add i hd1 hq, covariantDerivAlong_quaternionMul bifundamentalDoubletFirstRep_bracketIdentities _ _ i hσ hΦx,
    directionalDeriv_comp_complexCoord z₀ (spinConnectionCoeffs j) x ((contDiff_spinConnectionCoeffs j).differentiable (by simp) _)]
  abel

theorem covariantDerivAlong_gauge_twice_positiveSpinor_eq [Fact RepresentationBracketIdentities] (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) {A : GaugePotential 2 2} {Φ : RealFourSpace → MatterSpace}
    {U : Set RealFourSpace} (hU : IsOpen U) (hsm : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hcomm : CovariantDerivCommutatorIdentities) (i j : Fin 4) {x : RealFourSpace} (hx : x ∈ U) :
    covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i
        (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame A) j Φ)) x =
      covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i
          (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) j Φ)) x +
        (bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (fun z => fderiv ℝ (spinConnectionCoeffs j) z (frameBaseDirections i)) (planeComplexCoord x) (frameBaseDirections i)) (Φ x) +
          bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord x) (frameBaseDirections i)) (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ x)) +
        (bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord x) (frameBaseDirections i)) (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ x) +
          bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord x))
            (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i (covariantDerivAlong (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ) x)) := by
  set e := (normalizedHyperbolicProductMetric z₀).orthonormalFrame
  set Γ := bifundamentalDoubletFirstRep.gaugeConnection A
  have hcl := (hcomm MatterSpace e U Γ Φ hsm (contDiffOn_gaugeConnection hA) hΦ).1
  have hev : covariantDerivAlong e Γ i (covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) j Φ) =ᶠ[𝓝 x] fun y =>
      (covariantDerivAlong e Γ i (covariantDerivAlong e Γ j Φ) y + bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord y) (frameBaseDirections i)) (Φ y)) +
        bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord y)) (covariantDerivAlong e Γ i Φ y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => covariantDerivAlong_gauge_positiveSpinor_eq hW hLA z₀ hU hsm hA hΦ hcomm i j hy
  have hS1 : ContDiff ℝ ∞ (fun z => fderiv ℝ (spinConnectionCoeffs j) z (frameBaseDirections i)) :=
    ((contDiff_infty_iff_fderiv.1 (contDiff_spinConnectionCoeffs j)).2).clm_apply contDiff_const
  have hΦx : DifferentiableAt ℝ Φ x := differentiableAt_of_contDiffOn hU hΦ hx
  have ha : DifferentiableAt ℝ (covariantDerivAlong e Γ i (covariantDerivAlong e Γ j Φ)) x := differentiableAt_of_contDiffOn hU (hcl [i, j]) hx
  have hc1 : DifferentiableAt ℝ (covariantDerivAlong e Γ i Φ) x := differentiableAt_of_contDiffOn hU (hcl [i]) hx
  have hσ1 : DifferentiableAt ℝ (fun y => fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord y) (frameBaseDirections i)) x :=
    (hS1.comp contDiff_complexCoord).differentiable (by simp) x
  have hσ0 : DifferentiableAt ℝ (fun y => spinConnectionCoeffs j (planeComplexCoord y)) x :=
    ((contDiff_spinConnectionCoeffs j).comp contDiff_complexCoord).differentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord y) (frameBaseDirections i)) (Φ y)) x :=
    ((bifundamentalDoubletFirstRep.quaternionMul.differentiableAt).comp x hσ1).clm_apply hΦx
  have hc : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.quaternionMul (spinConnectionCoeffs j (planeComplexCoord y)) (covariantDerivAlong e Γ i Φ y)) x :=
    ((bifundamentalDoubletFirstRep.quaternionMul.differentiableAt).comp x hσ0).clm_apply hc1
  rw [covariantDerivAlong_congr i hev, covariantDerivAlong_add (f := fun y => covariantDerivAlong e Γ i (covariantDerivAlong e Γ j Φ) y +
      bifundamentalDoubletFirstRep.quaternionMul (fderiv ℝ (spinConnectionCoeffs j) (planeComplexCoord y) (frameBaseDirections i)) (Φ y)) i (ha.add hb) hc, covariantDerivAlong_add i ha hb,
    covariantDerivAlong_quaternionMul bifundamentalDoubletFirstRep_bracketIdentities _ _ i hσ1 hΦx, covariantDerivAlong_quaternionMul bifundamentalDoubletFirstRep_bracketIdentities _ _ i hσ0 hc1,
    directionalDeriv_comp_complexCoord z₀ (fun z => fderiv ℝ (spinConnectionCoeffs j) z (frameBaseDirections i)) x (hS1.differentiable (by simp) _),
    directionalDeriv_comp_complexCoord z₀ (spinConnectionCoeffs j) x ((contDiff_spinConnectionCoeffs j).differentiable (by simp) _)]

end SpinConnectionCoefficientBounds
end MonopoleEquations
