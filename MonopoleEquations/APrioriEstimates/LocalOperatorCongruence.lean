import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalUnitaryGauge

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem frameDeriv_congr_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Frame) {u v : RealFourSpace → W}
    {y : RealFourSpace} (h : u =ᶠ[𝓝 y] v) (i : Fin 4) : e.directionalDeriv i u y = e.directionalDeriv i v y := by
  unfold Frame.directionalDeriv; rw [h.fderiv_eq]

theorem fieldStrength_congr (e : Frame) {A B : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] B) :
    fieldStrength e A x = fieldStrength e B x := by
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => B y j) := fun j => h.mono fun y hy => by
    simp only [hy]
  simp only [fieldStrength, frameDeriv_congr_of_eventuallyEq e (hj _), h.eq_of_nhds]

theorem fieldStrength_eventuallyEq (e : Frame) {A B : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] B) :
    (fun y => fieldStrength e A y) =ᶠ[𝓝 x] (fun y => fieldStrength e B y) :=
  h.eventuallyEq_nhds.mono fun _ hy => fieldStrength_congr e hy

theorem iteratedCovariantDeriv_eventuallyEq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    {Γ Γ' : Connection W} {u u' : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ =ᶠ[𝓝 x] Γ') (hu : u =ᶠ[𝓝 x] u') :
    ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 x] iteratedCovariantDerivAlong e Γ' I u'
  | [] => hu
  | i :: I => by
    filter_upwards [(iteratedCovariantDeriv_eventuallyEq e hΓ hu I).eventuallyEq_nhds, hΓ] with y hy hΓy
    simp only [iteratedCovariantDerivAlong, covariantDerivAlong, frameDeriv_congr_of_eventuallyEq e hy i, hΓy, hy.eq_of_nhds]

theorem covariantDerivAlong_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    {Γ Γ' : Connection W} {u u' : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ x = Γ' x) (hu : u =ᶠ[𝓝 x] u') (i : Fin 4) :
    covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ' i u' x := by
  simp only [covariantDerivAlong, frameDeriv_congr_of_eventuallyEq e hu i, hΓ, hu.eq_of_nhds]

variable (P : QuaternionicRepresentation r s V)

theorem fieldJetBound_congr {D1 D2 : LocalConfiguration r s V} {x : RealFourSpace} (he : D1.frame = D2.frame) (hA : D1.potential =ᶠ[𝓝 x] D2.potential)
    (hΦ : D1.spinor =ᶠ[𝓝 x] D2.spinor) (d : ℕ) (t : ℝ) : D1.FieldJetBound P d x t ↔ D2.FieldJetBound P d x t := by
  have hAd : adjointConnection D1.potential =ᶠ[𝓝 x] adjointConnection D2.potential := hA.mono fun y hy => by
    show (fun i => InfinitesimalGaugeAlgebra.bracket (D1.potential y i)) = fun i => InfinitesimalGaugeAlgebra.bracket (D2.potential y i)
    rw [hy]
  have h0 : P.gaugeConnection D1.potential =ᶠ[𝓝 x] P.gaugeConnection D2.potential := hA.mono fun y hy => by
    show (fun i => P.infinitesimalAction (D1.potential y i)) = fun i => P.infinitesimalAction (D2.potential y i)
    rw [hy]
  have hF : ∀ i j, D1.fieldStrengthComponent i j =ᶠ[𝓝 x] D2.fieldStrengthComponent i j := fun i j =>
    (fieldStrength_eventuallyEq D1.frame hA).mono fun y hy => by
      show fieldStrength D1.frame D1.potential y i j = fieldStrength D2.frame D2.potential y i j
      simp only at hy
      rw [hy, he]
  have k1 : ∀ i j I, iteratedCovariantDerivAlong D1.frame (adjointConnection D1.potential) I (D1.fieldStrengthComponent i j) x = iteratedCovariantDerivAlong D2.frame (adjointConnection D2.potential) I (D2.fieldStrengthComponent i j) x :=
    fun i j I => by rw [← he]; exact (iteratedCovariantDeriv_eventuallyEq D1.frame hAd (hF i j) I).eq_of_nhds
  have k2 : ∀ I, iteratedCovariantDerivAlong D1.frame (P.gaugeConnection D1.potential) I D1.spinor x = iteratedCovariantDerivAlong D2.frame (P.gaugeConnection D2.potential) I D2.spinor x :=
    fun I => by rw [← he]; exact (iteratedCovariantDeriv_eventuallyEq D1.frame h0 hΦ I).eq_of_nhds
  constructor
  · intro h
    exact ⟨fun i j I hI => by rw [← k1]; exact h.fieldStrength_jetLe i j I hI, fun I hI => by rw [← k2]; exact h.spinor_jetLe I hI⟩
  · intro h
    exact ⟨fun i j I hI => by rw [k1]; exact h.fieldStrength_jetLe i j I hI, fun I hI => by rw [k2]; exact h.spinor_jetLe I hI⟩

theorem weightedDensity_congr (τ : GaugeFactor r s → ℝ) (e : Frame) {A B : GaugePotential r s} {Φ Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) : P.curvatureResidual τ e A Φ x = P.curvatureResidual τ e B Ψ x := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_congr e hA, hΦ.eq_of_nhds]

theorem firstOrderOperator_congr (e : Frame) {A B : GaugePotential r s} {Φ Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) : P.chiralOperator e A Φ x = P.chiralOperator e B Ψ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : P.positiveSpinorConnection e A x = P.positiveSpinorConnection e B x := by
    show (fun i => P.quaternionMul (e.selfDualConnectionForm x i) + P.infinitesimalAction (A x i)) = fun i => P.quaternionMul (e.selfDualConnectionForm x i) + P.infinitesimalAction (B x i)
    rw [hA.eq_of_nhds]
  rw [covariantDerivAlong_congr e hc hΦ i]

theorem covariantDeriv_twistedConnection_congr (e : Frame) {A B : GaugePotential r s} {θ : RealFourSpace → RealFourSpace} {Φ Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) :
    covariantDeriv e (P.twistedConnection e A θ) Φ x = covariantDeriv e (P.twistedConnection e B θ) Ψ x := by
  simp only [covariantDeriv]
  congr 1; funext i
  have hc : P.twistedConnection e A θ x = P.twistedConnection e B θ x := by
    show (fun i => (e.connectionFormICoeff x i + θ x i) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (A x i)) =
      fun i => (e.connectionFormICoeff x i + θ x i) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (B x i)
    rw [hA.eq_of_nhds]
  exact covariantDerivAlong_congr e hc hΦ i

end

theorem twistedCovariantDeriv_congr (e : Frame) (f : RealFourSpace → ℝ) {A B : GaugePotential 2 2} {Φ Ψ : RealFourSpace → RepresentationSpace} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) : twistedCovariantDeriv e f A Φ x = twistedCovariantDeriv e f B Ψ x :=
  covariantDeriv_twistedConnection_congr bifundamentalDoubletFirstRep e hA hΦ

end LocalUnitaryGauge
end MonopoleEquations
