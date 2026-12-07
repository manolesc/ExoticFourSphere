import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
open _root_.MonopoleEquations.Frame CovariantDerivCongr
namespace GaugeFixingSplitting
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem divergencePart_eq_neg_sum_covariantDeriv (e : Frame) (Γ : Connection W) (a : RealFourSpace → CotangentTensor W) (x : RealFourSpace) :
    (codiffSelfDualOperator e Γ a x).fst = -∑ i, covariantDerivAlong e (Γ.cotangentTensor e) i a x i := by
  unfold codiffSelfDualOperator covariantFirstOrderOperator
  rw [← WithLp.fstₗ_apply (𝕜 := ℝ), map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [codiffSelfDualSymbol, orthogonalSumProd]

theorem cotangentConnection_map_apply (e : Frame) (L : W →L[ℝ] W') (Γ : Connection W) (Γ' : Connection W') (x : RealFourSpace) (i : Fin 4)
    (hΓ : ∀ w, L (Γ x i w) = Γ' x i (L w)) (w : CotangentTensor W) (j : Fin 4) :
    (Γ'.cotangentTensor e) x i (pullbackTensorMap 1 L w) j = L ((Γ.cotangentTensor e) x i w j) := by
  simp [Connection.cotangentTensor, hΓ, map_sum, map_smul]

theorem divergencePart_map_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (he : e =ᶠ[𝓝 x] e') (L : W →L[ℝ] W') (Γ : Connection W)
    (Γ' : Connection W') (hΓ : ∀ i w, L (Γ x i w) = Γ' x i (L w)) {a : RealFourSpace → CotangentTensor W} {b : RealFourSpace → CotangentTensor W'}
    (ha : DifferentiableAt ℝ a x) (hb : b =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 L (a y)) :
    (codiffSelfDualOperator e' Γ' b x).fst = L (codiffSelfDualOperator e Γ a x).fst := by
  rw [divergencePart_eq_neg_sum_covariantDeriv, divergencePart_eq_neg_sum_covariantDeriv, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : e'.directionalDeriv i b x = pullbackTensorMap 1 L (e.directionalDeriv i a x) := by
    rw [directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds.symm hb i, directionalDeriv_continuousLinearMap _ ha]
  have h2 : (Γ'.cotangentTensor e') x i = (Γ'.cotangentTensor e) x i := by
    have hl : ∀ j k, e'.connectionCoeff i j k x = e.connectionCoeff i j k x := fun j k => (connectionCoeff_eventuallyEq he.symm i j k).eq_of_nhds
    simp only [Connection.cotangentTensor, hl]
  simp only [covariantDerivAlong, h1, h2, hb.eq_of_nhds, PiLp.add_apply, map_add, cotangentTensorMap_one_apply]
  rw [cotangentConnection_map_apply e L Γ Γ' x i (hΓ i)]

end GaugeFixingSplitting
end MonopoleEquations
