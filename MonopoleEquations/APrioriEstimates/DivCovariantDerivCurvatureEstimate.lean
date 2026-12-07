import MonopoleEquations.APrioriEstimates.TwistedChiralOperatorSquare
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.TwistedChiralOperatorSquare
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem sum_symbol_secondCovariantDeriv_of_firstOrderOperator_eq_zero [Fact GaugeConnectionIdentities] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace} {Ψ : RealFourSpace → V}
    (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ (P.twistedConnection e A θ) U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hD : ∀ y ∈ U, covariantFirstOrderOperator e (P.twistedConnection e A θ) P.symbol Ψ y = 0) {x : RealFourSpace} (hx : x ∈ U) (j : Fin 4) :
    ∑ i, P.symbol i (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j i) =
      ∑ i, P.symbol i (P.quaternionMul (θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j) (covariantDeriv e (P.twistedConnection e A θ) Ψ x i)) := by
  set u := covariantDeriv e (P.twistedConnection e A θ) Ψ with hu_def
  have hu : DifferentiableAt ℝ u x := he.differentiableAt (contDiffOn_covariantDeriv he hΓ hΨ) hx
  have h0 : ∀ y ∈ U, principalSymbol P.symbol (u y) = 0 := fun y hy => by rw [← firstOrderOperator_eq_principalSymbol]; exact hD y hy
  have hd : principalSymbol P.symbol (e.directionalDeriv j u x) = 0 := by
    rw [← Frame.directionalDeriv_continuousLinearMap _ hu]
    have hev : (fun y => principalSymbol P.symbol (u y)) =ᶠ[𝓝 x] fun _ => (0 : V) :=
      Filter.eventually_of_mem (he.isOpen.mem_nhds hx) h0
    rw [Frame.directionalDeriv_congr hev]
    simp [Frame.directionalDeriv]
  have hpar := ((Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol e U A hP).symbol_isParallel.frameDeriv_add_comp_eq_comp x hx j
  have hc : e.directionalDeriv j (fun _ : RealFourSpace => principalSymbol P.symbol) x = 0 := by simp [Frame.directionalDeriv]
  rw [hc, zero_add] at hpar
  have hP0 : principalSymbol P.symbol ((P.positiveSpinorConnection e A).cotangentTensor e x j (u x)) = 0 := by
    have := congrArg (fun L => L (u x)) hpar
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this, h0 x hx, map_zero]
  have h2 : iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j = e.directionalDeriv j u x + (P.twistedConnection e A θ).cotangentTensor e x j (u x) := rfl
  have h3 := congrArg (principalSymbol P.symbol) h2
  rw [map_add, hd, zero_add, tensorAction_twistedConnection_eq, map_add, hP0, zero_add, principalSymbol_apply, principalSymbol_apply] at h3
  simpa using h3

theorem divCovariantDerivCurvatureEstimate_holds [Fact SelfDualCurrentIdentities] [Fact GaugeConnectionIdentities] [Fact CurvatureIdentities] : DivCovariantDerivCurvatureEstimate := by
  refine ⟨16, by norm_num, ?_⟩
  intro r s V _ _ _ P e U A θ Ψ hP he hA hθ hΨ hD x hx
  have hW := (Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature hP he hA hθ
  have hΓ : ContDiffOn ℝ ∞ (P.twistedConnection e A θ) U := hW.1.contDiffOn
  have hR : ∀ i j, iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x i j - iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j i =
      curvature e (P.twistedConnection e A θ) x i j (Ψ x) := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he hΓ hΨ x hx
  have hcurv : ∀ a, P.infinitesimalAction (selfDualFieldStrength e A x a) (Ψ x) + e.twistSelfDualCurvature θ x a • P.quaternionMul (imaginaryUnits 0) (Ψ x) =
      selfDualCurvature e (P.twistedConnection e A θ) x a (Ψ x) := by
    intro a; rw [hW.2 x hx a]; simp
  have hc0 : selfDualCurvature e (P.twistedConnection e A θ) x 0 (Ψ x) = iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 0 1 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 1 0 + (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 2 3 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 3 2) := by rw [hR, hR]; simp [selfDualCurvature]
  have hc1 : selfDualCurvature e (P.twistedConnection e A θ) x 1 (Ψ x) = iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 0 2 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 2 0 + (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 3 1 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 1 3) := by rw [hR, hR]; simp [selfDualCurvature]
  have hc2 : selfDualCurvature e (P.twistedConnection e A θ) x 2 (Ψ x) = iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 0 3 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 3 0 + (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 1 2 -
      iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x 2 1) := by rw [hR, hR]; simp [selfDualCurvature]
  have key : divCovariantDeriv e (P.twistedConnection e A θ) Ψ x -
      ∑ a, P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (selfDualFieldStrength e A x a) (Ψ x) + e.twistSelfDualCurvature θ x a • P.quaternionMul (imaginaryUnits 0) (Ψ x)) =
      ∑ j, P.adjointSymbol j (∑ i, P.symbol i (iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j i)) := by
    rw [sum_adjointSymbol_sum_symbol hP (fun j i => iteratedCovariantDerivTwo e (P.twistedConnection e A θ) Ψ x j i), traceSecondCovariantDeriv_eq_sum]
    simp only [hcurv, Fin.sum_univ_three, hc0, hc1, hc2]
  rw [key]
  simp_rw [sum_symbol_secondCovariantDeriv_of_firstOrderOperator_eq_zero hP he hΓ hΨ hD hx]
  set u := covariantDeriv e (P.twistedConnection e A θ) Ψ x
  have hβ : ∀ j, ‖θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j‖ ≤ ‖θ x‖ + ‖e.connectionFormJKPart x‖ := fun j =>
    (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, norm_imaginaryUnits, mul_one]; exact PiLp.norm_apply_le (θ x) j)
      (PiLp.norm_apply_le _ j))
  calc ‖∑ j, P.adjointSymbol j (∑ i, P.symbol i (P.quaternionMul (θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j) (u i)))‖
      ≤ ∑ j : Fin 4, ∑ i : Fin 4, ‖θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j‖ * ‖u i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [show P.adjointSymbol j = P.quaternionMul (quaternionBasis j) from rfl, hP.norm_quaternionMul, norm_quaternionBasis, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [show P.symbol i = P.quaternionMul (star (quaternionBasis i)) from rfl, hP.norm_quaternionMul, norm_star, norm_quaternionBasis, one_mul, hP.norm_quaternionMul]
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, (‖θ x‖ + ‖e.connectionFormJKPart x‖) * ‖u‖ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul (hβ j) (PiLp.norm_apply_le u i) (norm_nonneg _) (by positivity)
    _ = 16 * (‖θ x‖ + ‖e.connectionFormJKPart x‖) * ‖u‖ := by simp [Finset.sum_const]; ring

end MonopoleEquations.TwistedChiralOperatorSquare

namespace MonopoleEquations
theorem divCovariantDerivCurvatureEstimate_of_curvatureIdentities [Fact SelfDualCurrentIdentities] [Fact GaugeConnectionIdentities] [Fact CurvatureIdentities] : DivCovariantDerivCurvatureEstimate :=
  TwistedChiralOperatorSquare.divCovariantDerivCurvatureEstimate_holds
instance instFactDivCovariantDerivCurvatureEstimate [Fact SelfDualCurrentIdentities] [Fact GaugeConnectionIdentities] [Fact CurvatureIdentities] :
    Fact DivCovariantDerivCurvatureEstimate := ⟨divCovariantDerivCurvatureEstimate_of_curvatureIdentities⟩
end MonopoleEquations
