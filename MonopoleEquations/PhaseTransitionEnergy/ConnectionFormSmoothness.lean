import MonopoleEquations.PhaseTransitionEnergy.QuaternionConjugationDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

theorem isParallel_pullback_zero {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} :
    IsParallel e U ((0 : Connection ℝ).pullback ψ O) (0 : Connection ℝ) (fun _ => (1 : ℝ →L[ℝ] ℝ)) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  ext
  simp [Connection.pullback, Frame.directionalDeriv]

theorem norm_eq_of_forall_norm_apply_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {v w : PiLp 2 (fun _ : Fin 4 => W)} (h : ∀ i, ‖v i‖ = ‖w i‖) : ‖v‖ = ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; simp [h]

theorem selfDualConnectionForm_re (e : Frame) (x : RealFourSpace) (i : Fin 4) : (e.selfDualConnectionForm x i).re = 0 := by
  have h := congrArg (fun z : ℍ => z.re) (Frame.star_selfDualConnectionForm e x i)
  simp at h; linarith

theorem contDiffOn_connectionFormICoeff {g : Frame} {W : Set RealFourSpace} (hg : g.IsSmoothOn W) : ContDiffOn ℝ ∞ g.connectionFormICoeff W := by
  refine contDiffOn_toLp fun i => ?_
  have h1 : (fun y => (g.selfDualConnectionForm y i).imI) = fun y => innerSL ℝ (imaginaryUnits 0) (g.selfDualConnectionForm y i) := by
    funext y; simp [imI_eq_inner_imaginaryUnits_zero]
  rw [h1]
  exact (innerSL ℝ (imaginaryUnits 0)).contDiff.comp_contDiffOn (contDiffOn_pi.1 hg.contDiffOn_selfDualConnectionForm i)

theorem contDiffOn_scaledComplexGradient {g : Frame} {W : Set RealFourSpace} {h : RealFourSpace → ℝ} (hg : g.IsSmoothOn W) (hh : ContDiffOn ℝ ∞ h W)
    (c : ℝ) : ContDiffOn ℝ ∞ (g.scaledComplexGradient c h) W :=
  ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv hg contDiffOn_const hh)).const_smul (-c)

theorem contDiffOn_imI_directionalDeriv_mul_star {e : Frame} {V : Set RealFourSpace} {P : RealFourSpace → ℍ} (he : e.IsSmoothOn V) (hP : ContDiffOn ℝ ∞ P V) :
    ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace)) V := by
  refine contDiffOn_toLp fun j => ?_
  have h1 : (fun y => (e.directionalDeriv j P y * star (P y)).imI) =
      fun y => innerSL ℝ (imaginaryUnits 0) (e.directionalDeriv j P y * star (P y)) := by
    funext y; simp [imI_eq_inner_imaginaryUnits_zero]
  rw [h1]
  exact (innerSL ℝ (imaginaryUnits 0)).contDiff.comp_contDiffOn ((he.contDiffOn_directionalDeriv hP j).mul (contDiffOn_star hP))

end QuaternionTransitionSign
end MonopoleEquations
