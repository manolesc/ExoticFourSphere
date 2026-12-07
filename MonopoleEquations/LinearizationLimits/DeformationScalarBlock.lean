import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_orthogonalSumMk_gaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) (w : DeformationDomainFiber r s V) :
    ⟪(orthogonalSumMk (0 : V) (orthogonalSumMk ξ (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : DeformationDomainFiber r s V), w⟫ = ⟪ξ, w.snd.fst⟫ := by
  simp [orthogonalSumMk, WithLp.prod_inner_apply]

theorem norm_orthogonalSumMk_gaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : ‖(orthogonalSumMk (0 : V) (orthogonalSumMk ξ (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : DeformationDomainFiber r s V)‖ = ‖ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_orthogonalSumMk_gaugeAlgebra]
  simp [orthogonalSumMk]

section
variable (P : QuaternionicRepresentation r s V)
theorem infinitesimalActionDual_smul (v w : V) (c : ℝ) : P.infinitesimalActionDual v (c • w) = c • P.infinitesimalActionDual v w := by
  ext α
  simp [QuaternionicRepresentation.infinitesimalActionDual, inner_smul_right]

theorem deformationOperator_fst_fst (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (u : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) :
    (P.deformationOperator 0 e A Φ u x).fst.fst =
      (covariantFirstOrderOperator e ((adjointConnection A).cotangentTensor e) (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s)) (fun y => (u y).fst) x).fst - P.infinitesimalActionDual (Φ x) (u x).snd := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, codiffSelfDualOperator, sub_eq_add_neg]

theorem directionalDeriv_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Frame) (i : Fin 4)
    {f : RealFourSpace → ℝ} {a : RealFourSpace → W} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    e.directionalDeriv i (fun y => f y • a y) x = f x • e.directionalDeriv i a x + e.directionalDeriv i f x • a x := by
  simp only [Frame.directionalDeriv]
  have h : HasFDerivAt (fun y => f y • a y) (f x • fderiv ℝ a x + (fderiv ℝ f x).smulRight (a x)) x :=
    hf.hasFDerivAt.smul ha.hasFDerivAt
  rw [h.fderiv]
  simp

theorem firstOrderOperator_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W')
    {f : RealFourSpace → ℝ} {a : RealFourSpace → W} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    covariantFirstOrderOperator e Γ γ (fun y => f y • a y) x = f x • covariantFirstOrderOperator e Γ γ a x + ∑ i, e.directionalDeriv i f x • γ i (a x) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directionalDeriv_smul e i hf ha, (Γ x i).map_smul]
  simp only [map_add, map_smul, smul_add]
  abel

theorem deformationOperator_fst_fst_smul (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) {u : RealFourSpace → ConfigurationFibre r s V} {f : RealFourSpace → ℝ} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    (P.deformationOperator 0 e A Φ (fun y => f y • u y) x).fst.fst =
      f x • (P.deformationOperator 0 e A Φ u x).fst.fst + (∑ i, e.directionalDeriv i f x • codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (u x).fst).fst := by
  have ha : DifferentiableAt ℝ (fun y => (u y).fst) x :=
    (WithLp.fstL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x hu
  rw [deformationOperator_fst_fst, deformationOperator_fst_fst]
  have h1 : (fun y => (f y • u y).fst) = fun y => f y • (u y).fst := by
    funext y; simp
  rw [h1, firstOrderOperator_smul e _ _ hf ha]
  simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_snd, infinitesimalActionDual_smul, smul_sub]
  abel
end

section
variable (P : QuaternionicRepresentation r s V)
theorem directionalDeriv_eq_zero_of_eventuallyEq_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Frame) (i : Fin 4)
    {a : RealFourSpace → W} {x : RealFourSpace} (h : a =ᶠ[𝓝 x] fun _ => 0) : e.directionalDeriv i a x = 0 := by
  simp only [Frame.directionalDeriv]
  rw [h.fderiv_eq]
  simp

theorem deformationOperator_fst_fst_eq_zero_of_eventuallyEq_zero (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) {w : RealFourSpace → ConfigurationFibre r s V} {x : RealFourSpace}
    (h : w =ᶠ[𝓝 x] fun _ => 0) : (P.deformationOperator 0 e A Φ w x).fst.fst = 0 := by
  have h0 : w x = 0 := h.self_of_nhds
  have h1 : (fun y => (w y).fst) =ᶠ[𝓝 x] fun _ => 0 := h.mono fun y hy => by simp [hy]
  rw [deformationOperator_fst_fst]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, directionalDeriv_eq_zero_of_eventuallyEq_zero e _ h1, h0]
  simp [QuaternionicRepresentation.infinitesimalActionDual]
  rfl

def scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd 0 (orthogonalSumProd (ContinuousLinearMap.id ℝ _) 0)

theorem gaugeAlgebraInclusion_apply (ξ : InfinitesimalGaugeAlgebra r s) : (scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V) ξ = orthogonalSumMk 0 (orthogonalSumMk ξ 0) := by
  simp [scalarBlockInclusion, orthogonalSumProd, orthogonalSumMk]

theorem covariantDeriv_inclusion_eq_zero (e : Frame) (A : GaugePotential r s) {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace} (hξ : DifferentiableAt ℝ ξ x)
    (h : covariantDeriv e (adjointConnection A) ξ x = 0) :
    covariantDeriv e (P.domainFiberConnection e A) (fun y => (orthogonalSumMk 0 (orthogonalSumMk (ξ y) 0) : DeformationDomainFiber r s V)) x = 0 := by
  have hf : (fun y => (orthogonalSumMk 0 (orthogonalSumMk (ξ y) 0) : DeformationDomainFiber r s V)) = fun y => (scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V) (ξ y) := by
    funext y; rw [gaugeAlgebraInclusion_apply]
  rw [hf]
  ext i : 1
  have hi : covariantDerivAlong e (adjointConnection A) i ξ x = 0 := by
    have := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => w i) h
    simpa [covariantDeriv] using this
  have hd : e.directionalDeriv i (fun y => (scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V) (ξ y)) x = scalarBlockInclusion (e.directionalDeriv i ξ x) := by
    simp only [Frame.directionalDeriv]
    have h2 : HasFDerivAt (fun y => (scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V) (ξ y)) ((scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V).comp (fderiv ℝ ξ x)) x :=
      (scalarBlockInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V).hasFDerivAt.comp x hξ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  simp only [covariantDeriv, covariantDerivAlong, hd] at hi ⊢
  rw [gaugeAlgebraInclusion_apply, gaugeAlgebraInclusion_apply]
  simp only [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, orthogonalSumProd, adjointConnection] at hi ⊢
  simp [orthogonalSumMk, Connection.selfDualTensor, Connection.imaginaryTensor] at hi ⊢
  simp only [orthogonalSumFst, orthogonalSumSnd, WithLp.fstL_apply, WithLp.sndL_apply]
  apply WithLp.ofLp_injective
  simp
  rw [← WithLp.toLp_add, Prod.mk_add_mk, hi, add_zero]
  rfl
end

end DeformationScalarPartLimit
end MonopoleEquations
