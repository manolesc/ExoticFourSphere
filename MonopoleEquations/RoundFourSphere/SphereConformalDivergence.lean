import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SphereConformalDivergence
variable {r s : ℕ}

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem roundConformalFactor_ne_zero (y : RealFourSpace) : roundConformalFactor y ≠ 0 := (roundConformalFactor_pos y).ne'

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem hasFDerivAt_roundConformalFactor (y : RealFourSpace) : HasFDerivAt roundConformalFactor (innerSL ℝ y) y := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1).mul_const (1 / 2 : ℝ)
  have e : roundConformalFactor = fun y : RealFourSpace => (1 + ‖y‖ ^ 2) * (1 / 2) := by funext z; unfold roundConformalFactor; ring
  rw [e]
  refine h.congr_fderiv ?_
  ext v; simp only [smul_apply, two_smul, add_apply]; ring

theorem directionalDeriv_roundConformalFactor (i : Fin 4) (y : RealFourSpace) : Frame.flat.directionalDeriv i roundConformalFactor y = y i := by
  unfold Frame.directionalDeriv Frame.basisVector Frame.flat
  rw [(hasFDerivAt_roundConformalFactor y).fderiv]
  simp [EuclideanSpace.inner_single_right]

def invRoundConformalFactor (y : RealFourSpace) : ℝ := (roundConformalFactor y)⁻¹

theorem contDiff_invRoundConformalFactor : ContDiff ℝ ∞ invRoundConformalFactor := contDiff_roundConformalFactor.inv roundConformalFactor_ne_zero

theorem directionalDeriv_invRoundConformalFactor (i : Fin 4) (y : RealFourSpace) : Frame.flat.directionalDeriv i invRoundConformalFactor y = -(invRoundConformalFactor y ^ 2 * y i) := by
  unfold invRoundConformalFactor
  rw [Frame.directionalDeriv_comp (F := fun t : ℝ => t⁻¹) (differentiableAt_inv (roundConformalFactor_ne_zero y))
    (contDiff_roundConformalFactor.differentiable (by simp) y), fderiv_inv, directionalDeriv_roundConformalFactor]
  simp [inv_pow]; ring

theorem directionalDeriv_coord (i : Fin 4) (y : RealFourSpace) : Frame.flat.directionalDeriv i (fun z : RealFourSpace => z i) y = 1 := by
  unfold Frame.directionalDeriv Frame.basisVector Frame.flat
  have : (fun z : RealFourSpace => z i) = fun z => (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) z := rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp

theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ (fun z : RealFourSpace => z i) :=
  (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).contDiff

theorem contDiff_adjointConnection {A : GaugePotential r s} (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (adjointConnection A) := by
  unfold adjointConnection
  refine contDiff_pi.2 fun i => ?_
  have := InfinitesimalGaugeAlgebra.bracket.contDiff.comp ((PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) i).contDiff.comp h)
  exact this

theorem contDiff_covariantDeriv {A : GaugePotential r s} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hA : ContDiff ℝ ∞ A) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (covariantDeriv Frame.flat (adjointConnection A) η) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_covariantDeriv (Frame.isSmoothOn_flat isOpen_univ) (contDiff_adjointConnection hA).contDiffOn hη.contDiffOn

def conformalGradientTensor (η : RealFourSpace → InfinitesimalGaugeAlgebra r s) (y : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) := WithLp.toLp 2 fun i => y i • η y

theorem contDiff_conformalGradientTensor {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (conformalGradientTensor η) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_toLp fun i => ((contDiff_coord i).smul hη).contDiffOn

def rescaledCovariantDeriv (A : GaugePotential r s) (η : RealFourSpace → InfinitesimalGaugeAlgebra r s) (y : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  invRoundConformalFactor y • (covariantDeriv Frame.flat (adjointConnection A) η y + invRoundConformalFactor y • conformalGradientTensor η y)

theorem contDiff_rescaledCovariantDeriv {A : GaugePotential r s} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hA : ContDiff ℝ ∞ A) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (rescaledCovariantDeriv A η) :=
  contDiff_invRoundConformalFactor.smul ((contDiff_covariantDeriv hA hη).add (contDiff_invRoundConformalFactor.smul (contDiff_conformalGradientTensor hη)))

theorem stereographicSphere_eq_conformalRescale : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl

theorem adjointConnection_smul (A : GaugePotential r s) :
    adjointConnection (fun y => roundConformalFactor y • A y) = fun y => roundConformalFactor y • adjointConnection A y := by
  funext y i
  simp [adjointConnection, map_smul]

theorem pow_three_smul_inv_smul_add {M : Type} [AddCommGroup M] [Module ℝ M] {c : ℝ} (hc : c ≠ 0) (C B : M) :
    c ^ 3 • (c⁻¹ • (C + c⁻¹ • B)) = (c * c) • C + c • B := by
  simp only [smul_add, smul_smul]
  congr 1 <;> congr 1
  all_goals field_simp

theorem differentiableAt_component {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {w : RealFourSpace → CotangentTensor W}
    (hw : ContDiff ℝ ∞ w) (i : Fin 4) (x : RealFourSpace) : DifferentiableAt ℝ (fun y => w y i) x := by
  have := ((PiLp.proj 2 (fun _ : Fin 4 => W) i).contDiff.comp hw).differentiable (by simp) x
  exact this

theorem covariantDeriv_stereographicSphere_smul [Fact MetricConformalChange] {A : GaugePotential r s} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hη : ContDiff ℝ ∞ η)
    (y : RealFourSpace) :
    covariantDeriv (Frame.flat.conformalRescale roundConformalFactor) (fun y => roundConformalFactor y • adjointConnection A y) (fun y => roundConformalFactor y • η y) y =
      roundConformalFactor y ^ 3 • rescaledCovariantDeriv A η y := by
  have hc := (Fact.out : MetricConformalChange)
  have hφ : DifferentiableAt ℝ roundConformalFactor y := contDiff_roundConformalFactor.differentiable (by simp) y
  have hηd : DifferentiableAt ℝ η y := hη.differentiable (by simp) y
  refine PiLp.ext fun i => ?_
  have hR : (roundConformalFactor y ^ 3 • rescaledCovariantDeriv A η y) i =
      (roundConformalFactor y * roundConformalFactor y) • covariantDerivAlong Frame.flat (adjointConnection A) i η y + roundConformalFactor y • (y i • η y) := by
    simp only [rescaledCovariantDeriv, invRoundConformalFactor]
    rw [pow_three_smul_inv_smul_add (roundConformalFactor_ne_zero y)]
    simp [conformalGradientTensor]
  rw [hR, covariantDeriv_apply, covariantDerivAlong, hc.directionalDeriv_conformalRescale, Frame.directionalDeriv_smul hφ hηd, directionalDeriv_roundConformalFactor]
  simp only [covariantDerivAlong, Pi.smul_apply, smul_apply, map_smul]
  module

theorem divergence_flat {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    {w : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hw : DifferentiableAt ℝ w x) :
    divergence Frame.flat Γ w x = ∑ i, covariantDerivAlong Frame.flat Γ i (fun y => w y i) x := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hw, Frame.connectionCoeff_flat, zero_smul, Finset.sum_const_zero,
    sub_zero]

theorem divergence_rescaledCovariantDeriv {A : GaugePotential r s} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hA : ContDiff ℝ ∞ A) (hη : ContDiff ℝ ∞ η)
    (x : RealFourSpace) : divergence Frame.flat (adjointConnection A) (rescaledCovariantDeriv A η) x =
      invRoundConformalFactor x • divCovariantDeriv Frame.flat (adjointConnection A) η x + (2 * invRoundConformalFactor x ^ 3) • η x := by
  have hcov := contDiff_covariantDeriv hA hη
  have hp : DifferentiableAt ℝ invRoundConformalFactor x := contDiff_invRoundConformalFactor.differentiable (by simp) x
  have hηd : DifferentiableAt ℝ η x := hη.differentiable (by simp) x
  have hS : ∀ i, covariantDerivAlong Frame.flat (adjointConnection A) i (fun y => rescaledCovariantDeriv A η y i) x =
      invRoundConformalFactor x • covariantDerivAlong Frame.flat (adjointConnection A) i (fun y => covariantDeriv Frame.flat (adjointConnection A) η y i) x +
        (invRoundConformalFactor x ^ 2 - 2 * invRoundConformalFactor x ^ 3 * x i ^ 2) • η x := by
    intro i
    have hf : (fun y => rescaledCovariantDeriv A η y i) = fun y => invRoundConformalFactor y • (covariantDeriv Frame.flat (adjointConnection A) η y i +
        invRoundConformalFactor y • (y i • η y)) := by
      funext y; simp [rescaledCovariantDeriv, conformalGradientTensor]
    have hci := differentiableAt_component hcov i x
    have hyη : DifferentiableAt ℝ (fun y : RealFourSpace => y i • η y) x :=
      ((contDiff_coord i).differentiable (by simp) x).smul hηd
    have hpy : DifferentiableAt ℝ (fun y => invRoundConformalFactor y • (y i • η y)) x := hp.smul hyη
    have hsum : DifferentiableAt ℝ (fun y => covariantDeriv Frame.flat (adjointConnection A) η y i +
        invRoundConformalFactor y • (y i • η y)) x := hci.add hpy
    rw [hf, covariantDerivAlong_smul hp hsum, covariantDerivAlong_add hci hpy, covariantDerivAlong_smul hp hyη,
      covariantDerivAlong_smul ((contDiff_coord i).differentiable (by simp) x) hηd, directionalDeriv_coord, directionalDeriv_invRoundConformalFactor]
    simp only [covariantDeriv_apply]
    module
  rw [divergence_flat _ ((contDiff_rescaledCovariantDeriv hA hη).differentiable (by simp) x), divCovariantDeriv,
    divergence_flat _ (hcov.differentiable (by simp) x), Finset.sum_congr rfl fun i _ => hS i,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  congr 2
  have hpp : invRoundConformalFactor x * roundConformalFactor x = 1 := inv_mul_cancel₀ (roundConformalFactor_ne_zero x)
  have hphi : roundConformalFactor x = (1 + ‖x‖ ^ 2) / 2 := rfl
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_four]
  linear_combination (-4 * invRoundConformalFactor x ^ 2) * hpp + (4 * invRoundConformalFactor x ^ 3) * hphi + (-2 * invRoundConformalFactor x ^ 3) * hn

theorem divCovariantDeriv_stereographicSphere_sub_two_smul [Fact MetricConformalChange] [Fact GaugeConformalChange] {A : GaugePotential r s} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (hA : ContDiff ℝ ∞ A) (hη : ContDiff ℝ ∞ η) (x : RealFourSpace) :
    divCovariantDeriv Frame.stereographicSphere (adjointConnection (fun y => roundConformalFactor y • A y)) (fun y => roundConformalFactor y • η y) x -
      (2 : ℝ) • (roundConformalFactor x • η x) = roundConformalFactor x ^ 3 • divCovariantDeriv Frame.flat (adjointConnection A) η x := by
  have hcg := (Fact.out : GaugeConformalChange)
  rw [adjointConnection_smul, stereographicSphere_eq_conformalRescale]
  unfold divCovariantDeriv
  rw [show covariantDeriv (Frame.flat.conformalRescale roundConformalFactor) (fun y => roundConformalFactor y • adjointConnection A y) (fun y => roundConformalFactor y • η y) =
      fun y => roundConformalFactor y ^ 3 • rescaledCovariantDeriv A η y from funext (covariantDeriv_stereographicSphere_smul hη)]
  rw [((hcg.antisymmetrize_divergence_conformalRescale (Frame.isSmoothOn_flat isOpen_univ) contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) x
    (Set.mem_univ x)).1 (rescaledCovariantDeriv A η) ((contDiff_rescaledCovariantDeriv hA hη).differentiable (by simp) x)).2]
  rw [divergence_rescaledCovariantDeriv hA hη, divCovariantDeriv]
  have h1 : roundConformalFactor x ^ 4 * invRoundConformalFactor x = roundConformalFactor x ^ 3 := by simp only [invRoundConformalFactor]; field_simp
  have h2 : roundConformalFactor x ^ 4 * (2 * invRoundConformalFactor x ^ 3) = 2 * roundConformalFactor x := by simp only [invRoundConformalFactor]; field_simp
  rw [smul_add, smul_smul, smul_smul, h1, h2, smul_smul]
  abel

end SphereConformalDivergence
end MonopoleEquations
