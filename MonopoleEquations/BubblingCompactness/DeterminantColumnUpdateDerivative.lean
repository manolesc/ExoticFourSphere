import MonopoleEquations.BubblingCompactness.DeterminantMultilinearIdentities
open scoped ContDiff Topology
open Function
noncomputable section
namespace MonopoleEquations
namespace CofactorDivergence

def fderivColumn (G : RealFourSpace → RealFourSpace) (y : RealFourSpace) (j : Fin 4) : RealFourSpace := fderiv ℝ G y (EuclideanSpace.single j 1)
def detUpdateColumn (G : RealFourSpace → RealFourSpace) (v : RealFourSpace) (i : Fin 4) (y : RealFourSpace) : ℝ := detMultilinear (update (fderivColumn G y) i v)

theorem one_add_one_le_infty : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := by
  have h : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact h

theorem minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact one_add_one_le_infty

theorem hasFDerivAt_fderiv_of_contDiffAt (G : RealFourSpace → RealFourSpace) (x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x) :
    HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x :=
  ((hG.fderiv_right (m := 1) one_add_one_le_infty).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_detUpdateColumn (G : RealFourSpace → RealFourSpace) (v : RealFourSpace) (i : Fin 4) (x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x) :
    HasFDerivAt (detUpdateColumn G v i) ((detMultilinear.linearDeriv (update (fderivColumn G x) i v)).comp
      (ContinuousLinearMap.pi fun j => if j = i then 0 else
        (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ G) x))) x := by
  have h2 := hasFDerivAt_fderiv_of_contDiffAt G x hG
  have hB : HasFDerivAt (fun y => update (fderivColumn G y) i v)
      (ContinuousLinearMap.pi fun j => if j = i then 0 else
        (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ G) x)) x := by
    rw [hasFDerivAt_pi']
    intro j
    by_cases hj : j = i
    · subst hj
      simpa using hasFDerivAt_const v x
    · simp only [ContinuousLinearMap.proj_pi, if_neg hj, update_of_ne hj]
      exact (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j 1)).hasFDerivAt.comp x h2
  exact (detMultilinear.hasFDerivAt _).comp x hB

theorem sum_fderiv_detUpdateColumn_single_eq_zero (G : RealFourSpace → RealFourSpace) (v : RealFourSpace) (x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x) :
    ∑ i, fderiv ℝ (detUpdateColumn G v i) x (EuclideanSpace.single i 1) = 0 := by
  have hS := hG.isSymmSndFDerivAt minSmoothness_two_le_infty
  rw [← sum_sum_det_update_update_of_symm_eq_zero (fderivColumn G x) v
    (fun i j => fderiv ℝ (fderiv ℝ G) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fun i j => hS _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hasFDerivAt_detUpdateColumn G v i x hG).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp only [if_pos rfl, ContinuousLinearMap.pi_apply, ContinuousLinearMap.zero_apply]
    rw [detMultilinear_apply]; exact standardBasis.det.map_update_zero _ _
  · simp [hj, detMultilinear_apply]

theorem sum_fderiv_comp_mul_detUpdateColumn_eq_fderiv_mul_det (G : RealFourSpace → RealFourSpace) (ψ : RealFourSpace → ℝ) (v x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∑ i, fderiv ℝ (fun y => ψ (G y) * detUpdateColumn G v i y) x (EuclideanSpace.single i 1) =
      fderiv ℝ ψ (G x) v * (fderiv ℝ G x).det := by
  have hGd : DifferentiableAt ℝ G x := hG.differentiableAt (by simp)
  have hψG : HasFDerivAt (fun y => ψ (G y)) ((fderiv ℝ ψ (G x)).comp (fderiv ℝ G x)) x :=
    (hψ.differentiable (by simp) (G x)).hasFDerivAt.comp x hGd.hasFDerivAt
  have hterm : ∀ i, fderiv ℝ (fun y => ψ (G y) * detUpdateColumn G v i y) x (EuclideanSpace.single i 1) =
      ψ (G x) * fderiv ℝ (detUpdateColumn G v i) x (EuclideanSpace.single i 1) +
        detUpdateColumn G v i x * fderiv ℝ ψ (G x) (fderivColumn G x i) := by
    intro i
    have hm : HasFDerivAt (fun y => ψ (G y) * detUpdateColumn G v i y)
        (ψ (G x) • fderiv ℝ (detUpdateColumn G v i) x + detUpdateColumn G v i x • (fderiv ℝ ψ (G x)).comp (fderiv ℝ G x)) x := by
      rw [(hasFDerivAt_detUpdateColumn G v i x hG).fderiv]
      exact hψG.mul (hasFDerivAt_detUpdateColumn G v i x hG)
    rw [hm.fderiv]
    simp [fderivColumn]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fderiv_detUpdateColumn_single_eq_zero G v x hG, mul_zero, zero_add]
  have hc := sum_det_update_smul_eq_det_smul (fderivColumn G x) v
  calc ∑ i, detUpdateColumn G v i x * fderiv ℝ ψ (G x) (fderivColumn G x i)
      = fderiv ℝ ψ (G x) (∑ i, standardBasis.det (update (fderivColumn G x) i v) • fderivColumn G x i) := by
        simp [map_sum, detUpdateColumn, detMultilinear_apply]
    _ = fderiv ℝ ψ (G x) v * (fderiv ℝ G x).det := by
        rw [hc, continuousLinearMap_det_eq_det_apply_single, map_smul, smul_eq_mul, mul_comm]; rfl

end CofactorDivergence
end MonopoleEquations
