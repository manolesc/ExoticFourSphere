import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductSeedField
open PlanarFieldEquations
open Filter

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e e' : Frame} {x : RealFourSpace}

theorem eventually_connectionCoeff_eq (he : e =ᶠ[𝓝 x] e') : ∀ᶠ y in 𝓝 x, ∀ i j k, e.connectionCoeff i j k y = e'.connectionCoeff i j k y := by
  simp only [Filter.eventually_all]; exact fun i j k => Frame.connectionCoeff_eventuallyEq he i j k

theorem cotangentTensor_eventuallyEq {Γ Γ' : Connection W} (he : e =ᶠ[𝓝 x] e') (hΓ : Γ =ᶠ[𝓝 x] Γ') : Γ.cotangentTensor e =ᶠ[𝓝 x] Γ'.cotangentTensor e' := by
  filter_upwards [eventually_connectionCoeff_eq he, hΓ] with y hl hy
  funext i; simp only [Connection.cotangentTensor, hl, hy]

theorem covariantDeriv_eq_of_eventuallyEq {Γ Γ' : Connection W} {u u' : RealFourSpace → W} (he : e =ᶠ[𝓝 x] e') (hΓ : Γ =ᶠ[𝓝 x] Γ')
    (hu : u =ᶠ[𝓝 x] u') : covariantDeriv e Γ u x = covariantDeriv e' Γ' u' x := by
  simp only [covariantDeriv, (fun i => (CovariantDerivCongr.covariantDerivAlong_eventuallyEq_of_frame_connection he hΓ hu i).eq_of_nhds)]

theorem firstOrderOperator_eq_of_eventuallyEq {Γ Γ' : Connection W} {u u' : RealFourSpace → W} (γ : Fin 4 → (W →L[ℝ] W')) (he : e =ᶠ[𝓝 x] e')
    (hΓ : Γ =ᶠ[𝓝 x] Γ') (hu : u =ᶠ[𝓝 x] u') : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e' Γ' γ u' x := by
  simp only [covariantFirstOrderOperator, (fun i => (CovariantDerivCongr.covariantDerivAlong_eventuallyEq_of_frame_connection he hΓ hu i).eq_of_nhds)]

theorem fieldStrength_eq_of_eventuallyEq {A A' : GaugePotential 2 2} (he : e =ᶠ[𝓝 x] e') (hA : A =ᶠ[𝓝 x] A') : fieldStrength e A x = fieldStrength e' A' x := by
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => A' y j) := fun j => hA.mono fun y hy => by simp only [hy]
  have hc : ∀ i j k, e.structureCoeff i j k x = e'.structureCoeff i j k x := fun i j k => (Frame.structureCoeff_eventuallyEq he i j k).eq_of_nhds
  simp only [fieldStrength, fun i j => CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds (hj j) i, hc, hA.eq_of_nhds]

theorem adjointConnection_eventuallyEq {A A' : GaugePotential 2 2} (hA : A =ᶠ[𝓝 x] A') : adjointConnection A =ᶠ[𝓝 x] adjointConnection A' :=
  hA.mono fun y hy => by
    show (fun i => InfinitesimalGaugeAlgebra.bracket (A y i)) = fun i => InfinitesimalGaugeAlgebra.bracket (A' y i)
    rw [hy]

theorem positiveSpinorConnection_eventuallyEq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation 2 2 V) {A A' : GaugePotential 2 2}
    (he : e =ᶠ[𝓝 x] e') (hA : A =ᶠ[𝓝 x] A') : P.positiveSpinorConnection e A =ᶠ[𝓝 x] P.positiveSpinorConnection e' A' := by
  filter_upwards [eventually_connectionCoeff_eq he, hA] with y hl hy
  funext i; simp only [QuaternionicRepresentation.positiveSpinorConnection, Frame.selfDualConnectionForm, hl, hy]

theorem frame_scalarCurvature_eq_of_eventuallyEq (he : e =ᶠ[𝓝 x] e') : e.scalarCurvature x = e'.scalarCurvature x := by
  have hlc : e.torsionFreeMetricConnection =ᶠ[𝓝 x] e'.torsionFreeMetricConnection := cotangentTensor_eventuallyEq he (EventuallyEq.refl _ _)
  have h := (curvature_congr he hlc).eq_of_nhds
  simp only [Frame.scalarCurvature, Frame.contractedCurvature, Frame.curvatureTensor, h]
end

section
theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by simp [planeComplexCoord, complexEmbedding]

theorem continuous_complexCoord : Continuous planeComplexCoord := by
  have : planeComplexCoord = fun x => Complex.equivRealProdCLM.symm (x 0, x 2) := by funext x; rfl
  rw [this]; fun_prop

theorem tendsto_complexCoord_complexEmbedding (z : ℂ) : Tendsto planeComplexCoord (𝓝 (complexEmbedding z)) (𝓝 z) := by
  have := continuous_complexCoord.tendsto (complexEmbedding z); rwa [complexCoord_complexEmbedding] at this

variable {m m' : WarpedMetric} {c c' : ℂ → FieldSpace} {z : ℂ}

theorem eventually_eq_comp_complexCoord (h : ∀ᶠ x in 𝓝 z, m.logConformalFactor x = m'.logConformalFactor x ∧ m.firstFiberWarp x = m'.firstFiberWarp x ∧ m.secondFiberWarp x = m'.secondFiberWarp x ∧ c x = c' x) :
    ∀ᶠ x in 𝓝 (complexEmbedding z), m.logConformalFactor (planeComplexCoord x) = m'.logConformalFactor (planeComplexCoord x) ∧ m.firstFiberWarp (planeComplexCoord x) = m'.firstFiberWarp (planeComplexCoord x) ∧ m.secondFiberWarp (planeComplexCoord x) = m'.secondFiberWarp (planeComplexCoord x) ∧
      c (planeComplexCoord x) = c' (planeComplexCoord x) := (tendsto_complexCoord_complexEmbedding z).eventually h

variable (h : ∀ᶠ x in 𝓝 z, m.logConformalFactor x = m'.logConformalFactor x ∧ m.firstFiberWarp x = m'.firstFiberWarp x ∧ m.secondFiberWarp x = m'.secondFiberWarp x ∧ c x = c' x)
include h

theorem orthonormalFrame_eventuallyEq : m.orthonormalFrame =ᶠ[𝓝 (complexEmbedding z)] m'.orthonormalFrame :=
  (eventually_eq_comp_complexCoord h).mono fun x hx => by simp only [WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, hx.1, hx.2.1, hx.2.2.1]
theorem liftedPotential_eventuallyEq : liftedPotential c =ᶠ[𝓝 (complexEmbedding z)] liftedPotential c' :=
  (eventually_eq_comp_complexCoord h).mono fun x hx => by simp only [liftedPotential, hx.2.2.2]
theorem liftedSpinor_eventuallyEq : liftedSpinor c =ᶠ[𝓝 (complexEmbedding z)] liftedSpinor c' :=
  (eventually_eq_comp_complexCoord h).mono fun x hx => by simp only [liftedSpinor, hx.2.2.2]

theorem fieldEquations_eq_of_eventuallyEq (t : GaugeFactor 2 2 → ℝ) : fieldEquations t m c z = fieldEquations t m' c' z := by
  have h1 := fieldStrength_eq_of_eventuallyEq (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)
  have h2 := firstOrderOperator_eq_of_eventuallyEq bifundamentalDoubletFirstRep.symbol (orthonormalFrame_eventuallyEq h) (positiveSpinorConnection_eventuallyEq bifundamentalDoubletFirstRep (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)) (liftedSpinor_eventuallyEq h)
  have h3 := (liftedSpinor_eventuallyEq h).eq_of_nhds
  simp only [fieldEquations, QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, QuaternionicRepresentation.chiralOperator, h1, h2, h3]

theorem spinorCovariantDeriv_eq_of_eventuallyEq : spinorCovariantDeriv m c (spinorField c) z = spinorCovariantDeriv m' c' (spinorField c') z :=
  covariantDeriv_eq_of_eventuallyEq (orthonormalFrame_eventuallyEq h) (positiveSpinorConnection_eventuallyEq bifundamentalDoubletFirstRep (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)) (liftedSpinor_eventuallyEq h)

theorem warpedMetric_scalarCurvature_eq_of_eventuallyEq : m.scalarCurvature z = m'.scalarCurvature z := frame_scalarCurvature_eq_of_eventuallyEq (orthonormalFrame_eventuallyEq h)

theorem sumOfSquaresCurrent_eq_of_eventuallyEq (t : GaugeFactor 2 2 → ℝ) : sumOfSquaresCurrentRe t m c z = sumOfSquaresCurrentRe t m' c' z ∧ sumOfSquaresCurrentIm t m c z = sumOfSquaresCurrentIm t m' c' z := by
  obtain ⟨hσ, hP, hQ, hc⟩ := h.self_of_nhds
  have hμ : weightedSecondFiberPotential m c =ᶠ[𝓝 z] weightedSecondFiberPotential m' c' := h.mono fun x hx => by simp only [weightedSecondFiberPotential, secondFiberPotential, hx.2.2.1, hx.2.2.2]
  have hdt : derivAlongReal (weightedSecondFiberPotential m c) z = derivAlongReal (weightedSecondFiberPotential m' c') z := by simp only [derivAlongReal, hμ.fderiv_eq]
  have hdh : derivAlongImag (weightedSecondFiberPotential m c) z = derivAlongImag (weightedSecondFiberPotential m' c') z := by simp only [derivAlongImag, hμ.fderiv_eq]
  have he := fieldEquations_eq_of_eventuallyEq h t
  have hn := spinorCovariantDeriv_eq_of_eventuallyEq h
  have hW : m.fiberWarpProduct z = m'.fiberWarpProduct z := by simp only [WarpedMetric.fiberWarpProduct, hP, hQ]
  constructor
  · simp only [sumOfSquaresCurrentRe, adjointCovDerivIm, spinorCurrent, hdh, he, hn, weightedFirstFiberPotential, weightedSecondFiberPotential, firstFiberPotential, secondFiberPotential, potentialIm, spinorField, hσ, hP, hQ, hc, hW]
  · simp only [sumOfSquaresCurrentIm, adjointCovDerivRe, spinorCurrent, hdt, he, hn, weightedFirstFiberPotential, weightedSecondFiberPotential, firstFiberPotential, secondFiberPotential, potentialRe, spinorField, hσ, hP, hQ, hc, hW]

theorem defectDensity_eq_of_eventuallyEq (t₀ t' : ℝ) : planarDefectDensity t₀ t' m c z = planarDefectDensity t₀ t' m' c' z := by
  obtain ⟨hσ, hP, hQ, hc⟩ := h.self_of_nhds
  have h1 := covariantDeriv_eq_of_eventuallyEq (orthonormalFrame_eventuallyEq h) (positiveSpinorConnection_eventuallyEq bifundamentalDoubletFirstRep (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)) (liftedSpinor_eventuallyEq h)
  have h2 := fieldStrength_eq_of_eventuallyEq (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)
  have h3 := warpedMetric_scalarCurvature_eq_of_eventuallyEq h
  simp only [planarDefectDensity, h1, antiSelfDualFieldStrength, h2, h3, hc]

theorem linearizedEquations_gaugeFixing_eq_of_eventuallyEq (t : GaugeFactor 2 2 → ℝ) (v v' : ℂ → FieldSpace) (hv : ∀ᶠ x in 𝓝 z, v x = v' x) :
    linearizedEquations t m c v z = linearizedEquations t m' c' v' z ∧ gaugeFixingCondition t m c v z = gaugeFixingCondition t m' c' v' z := by
  obtain ⟨hσ, hP, hQ, hc⟩ := h.self_of_nhds
  have hv' : ∀ᶠ x in 𝓝 (complexEmbedding z), v (planeComplexCoord x) = v' (planeComplexCoord x) := (tendsto_complexCoord_complexEmbedding z).eventually hv
  have hvf : liftedPotential v =ᶠ[𝓝 (complexEmbedding z)] liftedPotential v' := hv'.mono fun y hy => by simp only [liftedPotential, hy]
  have hvs : (fun y => (v (planeComplexCoord y)).snd) =ᶠ[𝓝 (complexEmbedding z)] (fun y => (v' (planeComplexCoord y)).snd) :=
    hv'.mono fun y hy => by simp only [hy]
  have hd : codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z) = codiffSelfDualOperator m'.orthonormalFrame (adjointConnection (liftedPotential c')) (liftedPotential v') (complexEmbedding z) :=
    firstOrderOperator_eq_of_eventuallyEq _ (orthonormalFrame_eventuallyEq h) (cotangentTensor_eventuallyEq (orthonormalFrame_eventuallyEq h) (adjointConnection_eventuallyEq (liftedPotential_eventuallyEq h))) hvf
  have hd' : codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (fun y => (v (planeComplexCoord y)).fst) (complexEmbedding z) =
      codiffSelfDualOperator m'.orthonormalFrame (adjointConnection (liftedPotential c')) (fun y => (v' (planeComplexCoord y)).fst) (complexEmbedding z) := hd
  have hD : bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun y => (v (planeComplexCoord y)).snd) (complexEmbedding z) =
      bifundamentalDoubletFirstRep.chiralOperator m'.orthonormalFrame (liftedPotential c') (fun y => (v' (planeComplexCoord y)).snd) (complexEmbedding z) :=
    firstOrderOperator_eq_of_eventuallyEq _ (orthonormalFrame_eventuallyEq h) (positiveSpinorConnection_eventuallyEq bifundamentalDoubletFirstRep (orthonormalFrame_eventuallyEq h) (liftedPotential_eventuallyEq h)) hvs
  have hΦ : liftedSpinor c (complexEmbedding z) = liftedSpinor c' (complexEmbedding z) := (liftedSpinor_eventuallyEq h).eq_of_nhds
  have hv0 : v (planeComplexCoord (complexEmbedding z)) = v' (planeComplexCoord (complexEmbedding z)) := hv'.self_of_nhds
  have hw : bifundamentalDoubletFirstRep.deformationOperator t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun x => v (planeComplexCoord x)) (complexEmbedding z) =
      bifundamentalDoubletFirstRep.deformationOperator t m'.orthonormalFrame (liftedPotential c') (liftedSpinor c') (fun x => v' (planeComplexCoord x)) (complexEmbedding z) := by
    simp only [QuaternionicRepresentation.deformationOperator, hd', hD, hΦ, hv0]
  constructor
  · simp only [linearizedEquations, hw]
  · simp only [gaugeFixingCondition, hd, hc, hv.self_of_nhds]
end

end HyperbolicProductSeedField
end MonopoleEquations
