import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivAlong_comp_equiv (e : Frame) (Γ : Connection W) (E : W ≃L[ℝ] W)
    (hE : ∀ y i v, Γ y i (E v) = E (Γ y i v)) (u : RealFourSpace → W) :
    ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ I (fun y => E (u y)) = fun x => E (iteratedCovariantDerivAlong e Γ I u x)
  | [] => rfl
  | i :: I => by
    funext x
    show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I (fun y => E (u y))) x = E (covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) x)
    rw [iteratedCovariantDerivAlong_comp_equiv e Γ E hE u I]
    have h : (fun x => E (iteratedCovariantDerivAlong e Γ I u x)) = E ∘ iteratedCovariantDerivAlong e Γ I u := rfl
    simp only [covariantDerivAlong, Frame.directionalDeriv]
    rw [h, E.comp_fderiv, hE, ContinuousLinearMap.comp_apply, map_add]
    rfl

def continuousLinearEquivOfNormEqMul [FiniteDimensional ℝ W] (E : W →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hn : ∀ v, ‖E v‖ = c * ‖v‖) : W ≃L[ℝ] W :=
  (LinearEquiv.ofInjectiveEndo (E : W →ₗ[ℝ] W) (by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : ‖E v‖ = 0 := by simpa using congrArg norm hv
    rw [hn] at h1
    exact norm_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc.ne'))).toContinuousLinearEquiv

theorem continuousLinearEquivOfNormEqMul_apply [FiniteDimensional ℝ W] (E : W →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hn : ∀ v, ‖E v‖ = c * ‖v‖) (v : W) : continuousLinearEquivOfNormEqMul E c hc hn v = E v := rfl

theorem iteratedCovariantDerivNormSq_comp_eq_sq_mul [FiniteDimensional ℝ W] (e : Frame) (Γ : Connection W) (E : W →L[ℝ] W) (c : ℝ)
    (hc : 0 < c) (hn : ∀ v, ‖E v‖ = c * ‖v‖) (hE : ∀ y i v, Γ y i (E v) = E (Γ y i v))
    (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ k (fun y => E (u y)) x = c ^ 2 * iteratedCovariantDerivNormSq e Γ k u x := by
  have h := iteratedCovariantDerivAlong_comp_equiv e Γ (continuousLinearEquivOfNormEqMul E c hc hn) (fun y i v => hE y i v) u
  simp only [continuousLinearEquivOfNormEqMul_apply] at h
  unfold iteratedCovariantDerivNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, hn, mul_pow]

theorem iteratedCovariantDerivAlong_eqOn (e : Frame) (Γ : Connection W) {U : Set RealFourSpace}
    (hU : IsOpen U) {u v : RealFourSpace → W} (h : EqOn u v U) : ∀ I, EqOn (iteratedCovariantDerivAlong e Γ I u) (iteratedCovariantDerivAlong e Γ I v) U
  | [] => h
  | i :: I => fun y hy => by
      show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) y = covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I v) y
      exact (covariantDerivAlong_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (iteratedCovariantDerivAlong_eqOn e Γ hU h I)) i).eq_of_nhds

theorem iteratedCovariantDerivNormSq_congr_of_eqOn (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {u v : RealFourSpace → W}
    (h : EqOn u v U) (k : ℕ) {x : RealFourSpace} (hx : x ∈ U) : iteratedCovariantDerivNormSq e Γ k u x = iteratedCovariantDerivNormSq e Γ k v x := by
  unfold iteratedCovariantDerivNormSq
  exact Finset.sum_congr rfl fun I _ => by rw [iteratedCovariantDerivAlong_eqOn e Γ hU h _ hx]

theorem contDiffOn_iteratedCovariantDerivAlong {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => contDiffOn_covariantDerivAlong_of_frame he hΓ (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I) i
end

end BlowUpRescaling
end MonopoleEquations
