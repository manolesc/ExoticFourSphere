import MonopoleEquations.PhaseTransitionEnergy.LeftRightMultiplicationSelfDualParts
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

def starCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add
    map_smul' := fun c z => by
      ext <;> simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul] <;> simp }

@[simp] theorem starCLM_apply (z : ℍ) : starCLM z = star z := rfl

theorem contDiffOn_star {V : Set RealFourSpace} {P : RealFourSpace → ℍ} (hP : ContDiffOn ℝ ∞ P V) :
    ContDiffOn ℝ ∞ (fun y => star (P y)) V :=
  starCLM.contDiff.comp_contDiffOn hP

theorem directionalDeriv_star {e : Frame} {P : RealFourSpace → ℍ} {y : RealFourSpace} (hP : DifferentiableAt ℝ P y) (i : Fin 4) :
    e.directionalDeriv i (fun z => star (P z)) y = star (e.directionalDeriv i P y) := by
  have := Frame.directionalDeriv_continuousLinearMap (e := e) (x := y) starCLM hP i
  simpa using this

theorem directionalDeriv_inner_const {e : Frame} {g : RealFourSpace → ℍ} {y : RealFourSpace} (hg : DifferentiableAt ℝ g y) (a : ℍ)
    (i : Fin 4) : e.directionalDeriv i (fun z => ⟪a, g z⟫) y = ⟪a, e.directionalDeriv i g y⟫ := by
  have := Frame.directionalDeriv_continuousLinearMap (e := e) (x := y) (innerSL ℝ a) hg i
  simpa using this

theorem antisymmetrize_covariantDeriv_imI_form_eq_zero {e : Frame} {V : Set RealFourSpace} {P : RealFourSpace → ℍ} {y0 : RealFourSpace} (he : e.IsSmoothOn V)
    (hy0 : y0 ∈ V) (hP : ContDiffOn ℝ ∞ P V) (hPn : ‖P y0‖ = 1)
    (hw : ∀ i, MemSpanOneI (e.directionalDeriv i P y0 * star (P y0)) ∧ (e.directionalDeriv i P y0 * star (P y0)).re = 0) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace)) y0)
      = 0 := by
  have hdP : ∀ i, ContDiffOn ℝ ∞ (e.directionalDeriv i P) V := fun i => he.contDiffOn_directionalDeriv hP i
  have hw' : ∀ j, ContDiffOn ℝ ∞ (fun y => e.directionalDeriv j P y * star (P y)) V :=
    fun j => (hdP j).mul (contDiffOn_star hP)
  have hβ : ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace)) V := by
    refine contDiffOn_toLp fun j => ?_
    have h1 : (fun y => (e.directionalDeriv j P y * star (P y)).imI) =
        fun y => innerSL ℝ (imaginaryUnits 0) (e.directionalDeriv j P y * star (P y)) := by
      funext y; simp [imI_eq_inner_imaginaryUnits_zero]
    rw [h1]; exact (innerSL ℝ (imaginaryUnits 0)).contDiff.comp_contDiffOn (hw' j)
  have hD : ∀ i j, e.directionalDeriv i (fun y => (e.directionalDeriv j P y * star (P y)).imI) y0 =
      (e.directionalDeriv i (e.directionalDeriv j P) y0 * star (P y0) + e.directionalDeriv j P y0 * star (e.directionalDeriv i P y0)).imI := by
    intro i j
    have h1 : (fun y => (e.directionalDeriv j P y * star (P y)).imI) = fun y => ⟪imaginaryUnits 0, e.directionalDeriv j P y * star (P y)⟫ := by
      funext y; simp [imI_eq_inner_imaginaryUnits_zero]
    rw [h1, directionalDeriv_inner_const (he.differentiableAt (hw' j) hy0), Frame.directionalDeriv_mul (he.differentiableAt (hdP j) hy0)
      (he.differentiableAt (contDiffOn_star hP) hy0), directionalDeriv_star (he.differentiableAt hP hy0), ← imI_eq_inner_imaginaryUnits_zero]
  have hcomm : ∀ i j, (e.directionalDeriv j P y0 * star (e.directionalDeriv i P y0)).imI = (e.directionalDeriv i P y0 * star (e.directionalDeriv j P y0)).imI := by
    intro i j
    have hPP := star_mul_self_eq_one_of_norm_eq_one hPn
    have ex : ∀ a b : ℍ, b * star a = (b * star (P y0)) * star (a * star (P y0)) := by
      intro a b
      rw [star_mul, star_star, ← mul_assoc, mul_assoc b, hPP, mul_one]
    have key : e.directionalDeriv j P y0 * star (e.directionalDeriv i P y0) = e.directionalDeriv i P y0 * star (e.directionalDeriv j P y0) := by
      rw [ex, ex (e.directionalDeriv j P y0) (e.directionalDeriv i P y0)]
      exact mul_star_comm_of_memSpanOneI_of_re_eq_zero (hw i).1 (hw i).2 (hw j).1 (hw j).2
    rw [key]
  have hc := fun i j => he.directionalDeriv_commutator hP hy0 i j
  ext i j
  simp only [antisymmetrize_apply, covariantDeriv_apply, covariantDerivAlong, WithLp.ofLp_add, Pi.add_apply, Connection.cotangentTensor_apply]
  rw [Frame.directionalDeriv_piLp_apply (he.differentiableAt hβ hy0), Frame.directionalDeriv_piLp_apply (he.differentiableAt hβ hy0)]
  simp only [hD]
  have h1 : (e.directionalDeriv i (e.directionalDeriv j P) y0 * star (P y0)).imI - (e.directionalDeriv j (e.directionalDeriv i P) y0 * star (P y0)).imI =
      ∑ k, e.structureCoeff i j k y0 * (e.directionalDeriv k P y0 * star (P y0)).imI := by
    rw [← Quaternion.imI_sub, ← sub_mul, hc, Finset.sum_mul]
    simp only [smul_mul_assoc]
    exact imI_sum_smul _ _
  have h2 : ∑ x, e.connectionCoeff i j x y0 • (e.directionalDeriv x P y0 * star (P y0)).imI -
      ∑ x, e.connectionCoeff j i x y0 • (e.directionalDeriv x P y0 * star (P y0)).imI =
      ∑ k, e.structureCoeff i j k y0 * (e.directionalDeriv k P y0 * star (P y0)).imI := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, Frame.connectionCoeff_sub_swap, smul_eq_mul]
  have h3 := hcomm i j
  simp only [Quaternion.imI_add, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  linear_combination h1 + h3 - h2

end QuaternionTransitionSign
end MonopoleEquations
