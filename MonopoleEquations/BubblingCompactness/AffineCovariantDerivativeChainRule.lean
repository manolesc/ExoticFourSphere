import MonopoleEquations.BubblingCompactness.IsometryMatrixDeterminant
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescalingCovariantDeriv

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (e : Frame) (Γ : Connection W) (z : RealFourSpace) (lam : ℝ) (L O : RealFourSpace →L[ℝ] RealFourSpace)

theorem hasFDerivAt_add_smul_apply (y : RealFourSpace) : HasFDerivAt (fun y => z + lam • L y) (lam • L) y :=
  (L.hasFDerivAt.const_smul lam).const_add z

theorem continuous_add_smul_apply : Continuous (fun y : RealFourSpace => z + lam • L y) := by fun_prop

variable {e Γ z lam L O}

theorem directionalDeriv_comp_affine (hL : L.IsInvertible) (i : Fin 4) (y : RealFourSpace) {f : RealFourSpace → A}
    (hf : DifferentiableAt ℝ f (z + lam • L y)) :
    Frame.directionalDeriv (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i (f ∘ fun y => z + lam • L y) y =
      lam • ∑ j, matrixEntry O j i • e.directionalDeriv j f (z + lam • L y) := by
  simp only [Frame.directionalDeriv, Frame.basisVector]
  rw [(hf.hasFDerivAt.comp y (hasFDerivAt_add_smul_apply z lam L y)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    hL.self_apply_inverse, map_smul]
  rw [apply_single_eq_sum_matrixEntry_smul, map_sum, map_sum]
  simp [map_smul, Finset.smul_sum]

theorem covariantDerivAlong_comp_affine (hL : L.IsInvertible) (i : Fin 4) (y : RealFourSpace) {v : RealFourSpace → W}
    (hv : DifferentiableAt ℝ v (z + lam • L y)) :
    covariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) i
      (v ∘ fun y => z + lam • L y) y = lam • ∑ j, matrixEntry O j i • covariantDerivAlong e Γ j v (z + lam • L y) := by
  unfold covariantDerivAlong
  rw [directionalDeriv_comp_affine hL i y hv]
  simp only [Connection.pullback, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    Function.comp_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp only [smul_add]
  rfl

theorem covariantDerivAlong_congr_of_eventuallyEq (i : Fin 4) {v w : RealFourSpace → W} {y : RealFourSpace} (h : v =ᶠ[𝓝 y] w) :
    covariantDerivAlong e Γ i v y = covariantDerivAlong e Γ i w y := by
  unfold covariantDerivAlong Frame.directionalDeriv
  rw [h.fderiv_eq, h.eq_of_nhds]

theorem covariantDerivAlong_smul_sum {ι : Type} [Fintype ι] (a : Fin 4) (x : RealFourSpace) (c : ℝ) (b : ι → ℝ) (f : ι → RealFourSpace → W)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    covariantDerivAlong e Γ a (fun x => c • ∑ j, b j • f j x) x = c • ∑ j, b j • covariantDerivAlong e Γ a (f j) x := by
  have hd : HasFDerivAt (fun x => c • ∑ j, b j • f j x) (c • ∑ j, b j • fderiv ℝ (f j) x) x :=
    (HasFDerivAt.fun_sum fun j _ => (hf j).hasFDerivAt.const_smul (b j)).const_smul c
  unfold covariantDerivAlong Frame.directionalDeriv
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    map_smul, map_sum, Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib]

end AffineRescalingCovariantDeriv
end MonopoleEquations
