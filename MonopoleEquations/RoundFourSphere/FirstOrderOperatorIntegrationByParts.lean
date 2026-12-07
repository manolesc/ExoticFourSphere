import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_volumeDensity (x : RealFourSpace) : Frame.flat.volumeDensity x = 1 := by
  simp [Frame.volumeDensity, Frame.flat, ContinuousLinearMap.det, LinearMap.det_id]

theorem flat_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (i : Fin 4) (f : RealFourSpace → A) (x : RealFourSpace) :
    Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem firstOrderOperator_add_smul (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u w : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (c : ℝ) :
    covariantFirstOrderOperator Frame.flat Γ γ (fun y => u y + c • w y) x =
      covariantFirstOrderOperator Frame.flat Γ γ u x + c • covariantFirstOrderOperator Frame.flat Γ γ w x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, flat_directionalDeriv]
  rw [fderiv_fun_add hu (g := fun y => c • w y) (hw.const_smul c), fderiv_fun_const_smul hw]
  simp only [add_apply, smul_apply, map_add, map_smul,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add]; abel

theorem firstOrderOperator_fun_smul (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {β : RealFourSpace → ℝ} {u : RealFourSpace → W} {x : RealFourSpace}
    (hβ : DifferentiableAt ℝ β x) (hu : DifferentiableAt ℝ u x) :
    covariantFirstOrderOperator Frame.flat Γ γ (fun y => β y • u y) x = β x • covariantFirstOrderOperator Frame.flat Γ γ u x +
      ∑ i, fderiv ℝ β x (EuclideanSpace.single i 1) • γ i (u x) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, flat_directionalDeriv]
  rw [fderiv_fun_smul hβ hu]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

theorem integral_inner_firstOrderOperator_add_eq_zero [Fact FirstOrderOperatorIdentities] [Fact LocalDivergenceTheorem] {Γ : Connection W} {Γ' : Connection W'} {γ γs}
    (hΓ : Γ.IsMetricOn univ) (hΓ' : Γ'.IsMetricOn univ) (hD : HasParallelAnticommutingSymbol Frame.flat univ Γ Γ' γ γs)
    {u : RealFourSpace → W} {v : RealFourSpace → W'} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    ∫ x, (⟪covariantFirstOrderOperator Frame.flat Γ γ u x, v x⟫ + ⟪u x, covariantFirstOrderOperator Frame.flat Γ' γs v x⟫) = 0 := by
  have hg := (Fact.out : FirstOrderOperatorIdentities).divergence_inner_eq (u := u) (v := v) hΓ hΓ' hD
  have hw : ContDiff ℝ ∞ (fun y => (WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫ : RealFourSpace)) :=
    (contDiff_piLp 2).2 fun i => by simpa using ((γ i).contDiff.comp hu).inner ℝ hv
  have hDL : LocalDivergenceTheorem := @Fact.out LocalDivergenceTheorem _
  have hdl : ∫ x in univ, divergence Frame.flat (0 : Connection ℝ)
      (fun y => (WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫ : RealFourSpace)) x * Frame.flat.volumeDensity x = 0 :=
    hDL flat_isSmoothOn_univ hc (subset_univ _) (hw.contDiffOn.of_le (by exact_mod_cast le_top))
      (fun x _ hx => by
        have : u x = 0 := image_eq_zero_of_notMem_tsupport hx
        ext i; simp [this])
  rw [Measure.restrict_univ] at hdl
  rw [← hdl]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [flat_volumeDensity, mul_one]
  exact (hg x (mem_univ _) (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)).symm

end ChiralAdjointL2Kernel
end MonopoleEquations
