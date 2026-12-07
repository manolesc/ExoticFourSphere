import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckDecayBound
section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 u x = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  simp [iteratedCovariantDerivAlong]

theorem norm_covariantDerivAlong_le_sqrt (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (i : Fin 4) :
    ‖covariantDerivAlong e Γ i u x‖ ≤ √(iteratedCovariantDerivNormSq e Γ 1 u x) := by
  rw [iteratedCovariantDerivNormSq_one]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun i => ‖covariantDerivAlong e Γ i u x‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)

theorem norm_firstOrderOperator_le {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖covariantFirstOrderOperator e Γ γ u x‖ ≤ (∑ i, ‖γ i‖) * √(iteratedCovariantDerivNormSq e Γ 1 u x) := by
  unfold covariantFirstOrderOperator
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((γ i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_covariantDerivAlong_le_sqrt e Γ u x i) (norm_nonneg _))

theorem directionalDeriv_covariantDeriv_apply (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace)
    (hd : ∀ j, DifferentiableAt ℝ (covariantDerivAlong e Γ j u) x) (i j : Fin 4) :
    (e.directionalDeriv i (covariantDeriv e Γ u) x) j = e.directionalDeriv i (covariantDerivAlong e Γ j u) x := by
  have hF : DifferentiableAt ℝ (covariantDeriv e Γ u) x := (differentiableAt_piLp 2).2 fun j => hd j
  have h1 : HasFDerivAt (fun y => PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => W) j (covariantDeriv e Γ u y))
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => W) j).comp (fderiv ℝ (covariantDeriv e Γ u) x)) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => W) j).hasFDerivAt.comp x hF.hasFDerivAt
  have h2 : (fun y => PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => W) j (covariantDeriv e Γ u y)) = covariantDerivAlong e Γ j u := by
    funext y; rfl
  rw [h2] at h1
  unfold Frame.directionalDeriv
  rw [h1.fderiv]
  rfl

theorem sumCovariantDerivSq_eq_divCovariantDeriv_add (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace)
    (hd : ∀ j, DifferentiableAt ℝ (covariantDerivAlong e Γ j u) x) :
    sumCovariantDerivSq e Γ u x = divCovariantDeriv e Γ u x + ∑ i, ∑ k, e.connectionCoeff i i k x • covariantDerivAlong e Γ k u x := by
  have h : ∀ i, (covariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u) x) i i = covariantDerivAlong e Γ i (covariantDerivAlong e Γ i u) x -
      ∑ k, e.connectionCoeff i i k x • covariantDerivAlong e Γ k u x := by
    intro i
    show (covariantDerivAlong e (Γ.cotangentTensor e) i (covariantDeriv e Γ u) x) i = _
    rw [show covariantDerivAlong e (Γ.cotangentTensor e) i (covariantDeriv e Γ u) x = e.directionalDeriv i (covariantDeriv e Γ u) x + Γ.cotangentTensor e x i (covariantDeriv e Γ u x) from rfl,
      PiLp.add_apply, directionalDeriv_covariantDeriv_apply e Γ u x hd i i,
      show covariantDerivAlong e Γ i (covariantDerivAlong e Γ i u) x = e.directionalDeriv i (covariantDerivAlong e Γ i u) x + Γ x i (covariantDerivAlong e Γ i u x) from rfl]
    simp only [Connection.cotangentTensor, piLpCLM_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      piLpProj_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply]
    rw [add_sub_assoc]
    rfl
  unfold divCovariantDeriv divergence sumCovariantDerivSq
  simp only [h, Finset.sum_sub_distrib]
  abel
end
end NeckDecayBound
end MonopoleEquations
