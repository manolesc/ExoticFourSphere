import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace FrameGermCongr
variable {e e' : Frame} {x : RealFourSpace}

theorem eventually_connectionCoeff_eq (h : e =ᶠ[𝓝 x] e') : ∀ᶠ y in 𝓝 x, ∀ i j m : Fin 4, e.connectionCoeff i j m y = e'.connectionCoeff i j m y := by
  simp only [Filter.eventually_all]; exact fun i j m => Frame.connectionCoeff_eventuallyEq h i j m

theorem eventuallyEq_selfDualConnectionForm (h : e =ᶠ[𝓝 x] e') : e.selfDualConnectionForm =ᶠ[𝓝 x] e'.selfDualConnectionForm := by
  filter_upwards [eventually_connectionCoeff_eq h] with y hy
  funext i; simp only [Frame.selfDualConnectionForm, hy]

theorem eventuallyEq_connectionFormICoeff (h : e =ᶠ[𝓝 x] e') : e.connectionFormICoeff =ᶠ[𝓝 x] e'.connectionFormICoeff := by
  filter_upwards [eventuallyEq_selfDualConnectionForm h] with y hy
  simp only [Frame.connectionFormICoeff, hy]

theorem eventuallyEq_connectionFormJKPart (h : e =ᶠ[𝓝 x] e') : e.connectionFormJKPart =ᶠ[𝓝 x] e'.connectionFormJKPart := by
  filter_upwards [eventuallyEq_selfDualConnectionForm h, eventuallyEq_connectionFormICoeff h] with y hy hs
  simp only [Frame.connectionFormJKPart, hy, hs]

theorem eventuallyEq_cotangentTensor_zero (h : e =ᶠ[𝓝 x] e') : Connection.cotangentTensor (0 : Connection ℝ) e =ᶠ[𝓝 x] Connection.cotangentTensor (0 : Connection ℝ) e' := by
  filter_upwards [eventually_connectionCoeff_eq h] with y hy
  funext i; simp only [Connection.cotangentTensor, hy]

theorem eventuallyEq_covariantDeriv {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Γ Γ₂ : Connection W} {u v : RealFourSpace → W} (he : e =ᶠ[𝓝 x] e') (hΓ : Γ =ᶠ[𝓝 x] Γ₂)
    (h : u =ᶠ[𝓝 x] v) : covariantDeriv e Γ u =ᶠ[𝓝 x] covariantDeriv e' Γ₂ v := by
  have : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, covariantDerivAlong e Γ i u y = covariantDerivAlong e' Γ₂ i v y := by
    simp only [Filter.eventually_all]
    exact fun i => CovariantDerivCongr.covariantDerivAlong_eventuallyEq_of_frame_connection he hΓ h i
  filter_upwards [this] with y hy
  simp only [covariantDeriv, hy]

theorem eventuallyEq_scaledComplexGradient {f f' : RealFourSpace → ℝ} (c : ℝ) (h : e =ᶠ[𝓝 x] e') (hf : f =ᶠ[𝓝 x] f') :
    e.scaledComplexGradient c f =ᶠ[𝓝 x] e'.scaledComplexGradient c f' := by
  filter_upwards [eventuallyEq_covariantDeriv (Γ := (0 : Connection ℝ)) h (Filter.EventuallyEq.refl _ _) hf] with y hy
  simp only [Frame.scaledComplexGradient, hy]

theorem covariantDeriv_connectionFormICoeff_add_eq_of_eventuallyEq {θ θ' : RealFourSpace → RealFourSpace} (h : e =ᶠ[𝓝 x] e') (hθ : θ =ᶠ[𝓝 x] θ') :
    covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x = covariantDeriv e' (Connection.cotangentTensor 0 e') (fun y => e'.connectionFormICoeff y + θ' y) x := by
  have hu : (fun y => e.connectionFormICoeff y + θ y) =ᶠ[𝓝 x] (fun y => e'.connectionFormICoeff y + θ' y) := by
    filter_upwards [eventuallyEq_connectionFormICoeff h, hθ] with y h1 h2
    simp only [h1, h2]
  exact (eventuallyEq_covariantDeriv h (eventuallyEq_cotangentTensor_zero h) hu).eq_of_nhds

end FrameGermCongr
open FrameGermCongr

theorem curvatureConditionIsLocal : CurvatureConditionIsLocal := by
  intro e e' f f' x ε he hf
  have hθ := eventuallyEq_scaledComplexGradient (1 / 4) he hf
  unfold Frame.IsApproxParallelComplexStructureAt Frame.twistSelfDualCurvature Frame.twistAntiSelfDualCurvature
  rw [(eventuallyEq_connectionFormJKPart he).eq_of_nhds, covariantDeriv_connectionFormICoeff_add_eq_of_eventuallyEq he hθ]

instance instFactCurvatureConditionIsLocal : Fact CurvatureConditionIsLocal := ⟨curvatureConditionIsLocal⟩

end MonopoleEquations
