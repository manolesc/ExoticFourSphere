import Mathlib
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Nat
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem apply_one_eq_exp_apply_zero_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (c : ℝ → E) (hc : ∀ t, HasDerivAt c (A (c t)) t) :
    c 1 = NormedSpace.exp A (c 0) := by
  let H : ℝ → E := fun t ↦ NormedSpace.exp (t • -A) (c t)
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (-A) t).clm_apply (hc t)
    refine h1.congr_deriv ?_
    have hcomm : Commute A (NormedSpace.exp (t • -A)) :=
      ((Commute.refl A).neg_right.smul_right t).exp_right
    have e : NormedSpace.exp (t • -A) (A (c t)) = (A * NormedSpace.exp (t • -A)) (c t) := by
      rw [hcomm.eq]; rfl
    rw [e, neg_mul, ContinuousLinearMap.neg_apply, neg_add_cancel]
  have hc1 := is_const_of_deriv_eq_zero (fun t ↦ (hH t).differentiableAt) (fun t ↦ (hH t).deriv) 1 0
  simp only [H, one_smul, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply] at hc1
  have e1 : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).neg_right)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  calc c 1 = (NormedSpace.exp A * NormedSpace.exp (-A)) (c 1) := by rw [e1]; rfl
    _ = NormedSpace.exp A (c 0) := by
      show NormedSpace.exp A (NormedSpace.exp (-A) (c 1)) = _
      rw [hc1]

theorem hasFDerivAt_groupAction (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) g :=
  ((h.contDiff_groupAction.differentiable (by simp)) g).hasFDerivAt

theorem fderiv_groupAction_toGaugeAlgebra_mul (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.groupAction g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) = P.infinitesimalAction ξ * P.groupAction g := by
  have h1 := (hasFDerivAt_groupAction h (1 * g)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => P.groupAction a * P.groupAction g) (Filter.Eventually.of_forall fun a => (h.groupAction_mul a g).symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.groupAction g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (hasFDerivAt_groupAction h 1)
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e

theorem groupAction_exp_toGaugeAlgebra (hP : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) = NormedSpace.exp (P.infinitesimalAction ξ) := by
  let L : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (P.infinitesimalAction ξ)
  let c : ℝ → (V →L[ℝ] V) := fun t => P.groupAction (NormedSpace.exp (t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
  have hc : ∀ t, HasDerivAt c (L (c t)) t := by
    intro t
    have h1 := (hasFDerivAt_groupAction hP _).comp_hasDerivAt t (hasDerivAt_exp_smul_const' (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) t)
    refine h1.congr_deriv ?_
    rw [fderiv_groupAction_toGaugeAlgebra_mul hP]; rfl
  let d : ℝ → (V →L[ℝ] V) := fun t => NormedSpace.exp (t • P.infinitesimalAction ξ)
  have hd : ∀ t, HasDerivAt d (L (d t)) t := fun t => hasDerivAt_exp_smul_const' (P.infinitesimalAction ξ) t
  have e1 := apply_one_eq_exp_apply_zero_of_hasDerivAt L c hc
  have e2 := apply_one_eq_exp_apply_zero_of_hasDerivAt L d hd
  simp only [c, d, one_smul, zero_smul, NormedSpace.exp_zero, hP.groupAction_one] at e1 e2
  rw [e1, e2]

theorem apply_eq_zero_of_exp_apply_eq_self (T : V →L[ℝ] V) (hT : ‖T‖ < 1 / 2) (v : V) (h : NormedSpace.exp T v = v) : T v = 0 := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have hv : HasSum (fun n => ((n ! : ℝ)⁻¹) • (T ^ n) v) (NormedSpace.exp T v) := by
    simpa using hs.mapL (ContinuousLinearMap.apply ℝ V v)
  have h2 := (hasSum_nat_add_iff' 2).mpr hv
  have e : NormedSpace.exp T v - ∑ i ∈ Finset.range 2, ((i ! : ℝ)⁻¹) • (T ^ i) v = -(T v) := by
    simp [Finset.sum_range_succ, h]
  rw [e] at h2
  set w := T v with hw
  set t := ‖T‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  have hg : HasSum (fun n : ℕ => t * t ^ n * ‖w‖) (t * (1 - t)⁻¹ * ‖w‖) :=
    ((hasSum_geometric_of_lt_one t0 (by linarith)).mul_left t).mul_right ‖w‖
  have hb := h2.norm_le_of_bounded hg (fun n => by
    have e3 : (T ^ (n + 2)) v = (T ^ (n + 1)) w := by
      rw [hw, pow_succ, ContinuousLinearMap.mul_apply]
    rw [e3, norm_smul]
    have f1 : ‖((((n + 2) ! : ℕ) : ℝ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Real.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    have f2 : ‖(T ^ (n + 1)) w‖ ≤ t * t ^ n * ‖w‖ := by
      calc ‖(T ^ (n + 1)) w‖ ≤ ‖T ^ (n + 1)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ t ^ (n + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (norm_pow_le' T (Nat.succ_pos n)) (norm_nonneg _)
        _ = t * t ^ n * ‖w‖ := by ring
    calc ‖((((n + 2) ! : ℕ) : ℝ)⁻¹)‖ * ‖(T ^ (n + 1)) w‖ ≤ 1 * ‖(T ^ (n + 1)) w‖ :=
          mul_le_mul_of_nonneg_right f1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact f2)
  rw [norm_neg] at hb
  have hk : t * (1 - t)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.mp this

end MonopoleEquations.SmallStabilizerLogarithm
