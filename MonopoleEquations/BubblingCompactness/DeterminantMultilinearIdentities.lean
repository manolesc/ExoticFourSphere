import Mathlib
import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace CofactorDivergence

open Function

abbrev standardBasis : Module.Basis (Fin 4) ℝ RealFourSpace := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem standardBasis_det_eq_matrix_det (a : Fin 4 → RealFourSpace) : standardBasis.det a = Matrix.det (Matrix.of fun k j => a j k) := by
  rw [Module.Basis.det_apply]
  congr 1

def detMultilinear : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => RealFourSpace) ℝ :=
  { standardBasis.det.toMultilinearMap with
    cont := by
      have h : (fun a : Fin 4 → RealFourSpace => standardBasis.det a) = fun a => Matrix.det (Matrix.of fun k j => a j k) :=
        funext standardBasis_det_eq_matrix_det
      change Continuous (fun a : Fin 4 → RealFourSpace => standardBasis.det a)
      rw [h]
      apply Continuous.matrix_det
      fun_prop }

theorem detMultilinear_apply (a : Fin 4 → RealFourSpace) : detMultilinear a = standardBasis.det a := rfl

theorem continuousLinearMap_det_eq_det_apply_single (L : RealFourSpace →L[ℝ] RealFourSpace) : L.det = standardBasis.det (fun j => L (EuclideanSpace.single j 1)) := by
  have h := standardBasis.det_comp L.toLinearMap standardBasis
  rw [Module.Basis.det_self, mul_one] at h
  rw [ContinuousLinearMap.det, ← h]
  congr 1
  funext j
  have e : standardBasis j = EuclideanSpace.single j 1 := by simp [standardBasis]
  simp [e]

theorem sum_det_update_smul_eq_det_smul (a : Fin 4 → RealFourSpace) (v : RealFourSpace) :
    ∑ i, standardBasis.det (update a i v) • a i = standardBasis.det a • v := by
  have hc := Matrix.mulVec_cramer (Matrix.of fun k j => a j k) (fun k => v k)
  have hu : ∀ i, ((Matrix.of fun k j => a j k).updateCol i fun k => v k).det =
      standardBasis.det (update a i v) := by
    intro i; rw [standardBasis_det_eq_matrix_det]; congr 1; ext k j; by_cases h : j = i <;> simp [Matrix.updateCol_apply, h]
  ext k
  have hk := congrFun hc k
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, hu,
    ← standardBasis_det_eq_matrix_det] at hk
  simpa [mul_comm] using hk

theorem sum_sum_det_update_update_of_symm_eq_zero (a : Fin 4 → RealFourSpace) (v : RealFourSpace) (S : Fin 4 → Fin 4 → RealFourSpace) (hS : ∀ i j, S i j = S j i) :
    ∑ i, ∑ j, (if j = i then (0 : ℝ) else standardBasis.det (update (update a i v) j (S i j))) = 0 := by
  set T : Fin 4 → Fin 4 → ℝ :=
    fun i j => if j = i then 0 else standardBasis.det (update (update a i v) j (S i j)) with hT
  have hanti : ∀ i j, T j i = -T i j := by
    intro i j
    by_cases h : j = i
    · subst h; simp [T]
    · have hij : i ≠ j := fun e => h e.symm
      simp only [T, if_neg hij, if_neg h]
      rw [← standardBasis.det.map_swap (v := update (update a i v) j (S i j)) hij]
      congr 1
      funext k
      by_cases hki : k = i
      · subst hki; simp [update_apply, Equiv.swap_apply_def, hS, h]
      · by_cases hkj : k = j
        · subst hkj; simp [update_apply, Equiv.swap_apply_def, hij, hki]
        · simp [update_apply, Equiv.swap_apply_def, hki, hkj]
  have h2 : ∑ i, ∑ j, T i j = ∑ i, ∑ j, T j i := Finset.sum_comm
  have h3 : ∑ i, ∑ j, T j i = ∑ i, ∑ j, -T i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
  simp only [Finset.sum_neg_distrib] at h3
  change ∑ i, ∑ j, T i j = 0
  linarith

end CofactorDivergence
end MonopoleEquations
