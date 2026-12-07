import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentStabilizerDiscreteness
open MonopoleEquations

theorem exp_smul_mem_unitary_of_star_eq_neg {r : ℕ} {ξ : StandardInnerSpaceEnd r} (hξ : star ξ = -ξ) (t : ℝ) :
    NormedSpace.exp (t • ξ) ∈ unitary (StandardInnerSpaceEnd r) := by
  letI : NormedAlgebra ℚ (StandardInnerSpaceEnd r) := NormedAlgebra.restrictScalars ℚ ℝ (StandardInnerSpaceEnd r)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hξ]; simp

def column {r L : ℕ} (X : FrameSamples r L) (l : Fin L) : StandardInnerSpace r := WithLp.toLp 2 fun b => X (b, l)

theorem column_act {r L : ℕ} (g : StandardInnerSpaceEnd r) (X : FrameSamples r L) (l : Fin L) : column (FrameSamples.act g X) l = g (column X l) := by
  have hc : column X l = ∑ b, X (b, l) • EuclideanSpace.single b (1 : ℝ) := by
    ext a; simp [column, Pi.single_apply]
  ext a
  rw [hc, map_sum]
  simp [column, FrameSamples.act, StandardInnerSpaceEnd.entry, mul_comm]

theorem norm_sq_eq_sum_norm_sq_column {r L : ℕ} (X : FrameSamples r L) : ‖X‖ ^ 2 = ∑ l, ‖column X l‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, column, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]

theorem norm_act_of_mem_unitary {r L : ℕ} {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (X : FrameSamples r L) :
    ‖FrameSamples.act g X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_norm_sq_column, norm_sq_eq_sum_norm_sq_column]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [column_act, ContinuousLinearMap.norm_map_of_mem_unitary hg]

theorem continuous_act_exp_smul {r L : ℕ} (ξ : StandardInnerSpaceEnd r) (X : FrameSamples r L) :
    Continuous fun t : ℝ => FrameSamples.act (NormedSpace.exp (t • ξ)) X := by
  letI : NormedAlgebra ℚ (StandardInnerSpaceEnd r) := NormedAlgebra.restrictScalars ℚ ℝ (StandardInnerSpaceEnd r)
  have hg : Continuous fun g : StandardInnerSpaceEnd r => FrameSamples.act g X := by
    unfold FrameSamples.act StandardInnerSpaceEnd.entry
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_finsetSum _ fun b _ => ?_)
    refine Continuous.mul ?_ continuous_const
    exact (continuous_apply p.1).comp ((PiLp.continuous_ofLp 2 _).comp
      (ContinuousLinearMap.apply ℝ (StandardInnerSpace r) (EuclideanSpace.single b (1 : ℝ))).continuous)
  exact hg.comp (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

section
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)

theorem hasDerivAt_toFun_exp_smul_apply (ξ : StandardInnerSpaceEnd r) (e : E) :
    HasDerivAt (fun s : ℝ => R.toFun (NormedSpace.exp (s • ξ)) e) (fderiv ℝ R.toFun 1 ξ e) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • ξ)) ξ 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) ξ (0 : ℝ)
  have h2 : HasFDerivAt R.toFun (fderiv ℝ R.toFun 1) (NormedSpace.exp ((0 : ℝ) • ξ)) := by
    simp only [zero_smul, NormedSpace.exp_zero]
    exact ((R.contDiff.differentiable (by simp)) 1).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) e)
  simpa using h4

theorem toFun_exp_smul_apply_eq_of_fderiv_eq_zero {ξ : StandardInnerSpaceEnd r} {e : E} (h : fderiv ℝ R.toFun 1 ξ e = 0) (t : ℝ) :
    R.toFun (NormedSpace.exp (t • ξ)) e = e := by
  letI : NormedAlgebra ℚ (StandardInnerSpaceEnd r) := NormedAlgebra.restrictScalars ℚ ℝ (StandardInnerSpaceEnd r)
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => R.toFun (NormedSpace.exp (s • ξ)) e) 0 t := by
    intro t
    have k := hasDerivAt_toFun_exp_smul_apply R ξ e
    rw [h] at k
    have k2 : HasDerivAt (fun s : ℝ => R.toFun (NormedSpace.exp (t • ξ)) (R.toFun (NormedSpace.exp (s • ξ)) e)) 0 0 := by
      have := (R.toFun (NormedSpace.exp (t • ξ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) k
      simpa [Function.comp_def] using this
    rw [← sub_self t] at k2
    have k4 := k2.comp_sub_const t t
    refine k4.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    rw [← ContinuousLinearMap.mul_apply, ← R.map_mul, ← NormedSpace.exp_add_of_commute
      (((Commute.refl ξ).smul_left t).smul_right (x - t)), ← add_smul, add_sub_cancel]
  have hc := is_const_of_deriv_eq_zero (f := fun s : ℝ => R.toFun (NormedSpace.exp (s • ξ)) e)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [R.map_one] using hc

theorem fderiv_toFun_apply_eq_zero_of_exp_smul_fixed {ξ : StandardInnerSpaceEnd r} {e : E} (h : ∀ t : ℝ, R.toFun (NormedSpace.exp (t • ξ)) e = e) :
    fderiv ℝ R.toFun 1 ξ e = 0 := by
  have k := hasDerivAt_toFun_exp_smul_apply R ξ e
  have hf : (fun s : ℝ => R.toFun (NormedSpace.exp (s • ξ)) e) = fun _ => e := funext h
  rw [hf] at k
  exact k.unique (hasDerivAt_const 0 e)

end
end MonopoleEquations.MomentStabilizerDiscreteness
