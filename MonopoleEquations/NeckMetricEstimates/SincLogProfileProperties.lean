import MonopoleEquations.NeckMetricEstimates.SincLogProfileDerivBounds
import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsOperations
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SincLogProfile

theorem isSmoothNear_logSincSum_of_mem_Ioo (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 2) : IsSmoothNear logSincSum y := by
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using contDiffOn_logSincSum.contDiffAt (Ioo_mem_nhds hz.1 hz.2)

theorem isSmoothNear_neg_two_mul_log (y : ℝ) (hy : 0 < y) : IsSmoothNear (fun t : ℝ => -2 * Real.log t) y := by
  filter_upwards [Ioi_mem_nhds hy] with z hz using
    contDiffAt_const.mul (Real.contDiffAt_log.2 (ne_of_gt hz))

theorem hasUniformDerivBounds_mul_left (k : ℕ) (w : Ioc (0 : ℝ) 1 → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (hC : ∀ i : Ioc (0 : ℝ) 1, (i : ℝ) ≤ C * w i) :
    HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) w (fun i t => (i : ℝ) * t) := by
  have := HasUniformDerivBounds.affine k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) w (fun _ => (0 : ℝ))
    (fun i => (i : ℝ) • ContinuousLinearMap.id ℝ ℝ) ⟨2 * C, fun i => ⟨?_, fun x hx => ?_⟩⟩ hw
  · exact this.congr_eventuallyEq (fun i x _ => Filter.Eventually.of_forall fun t => by simp)
  · have hi : 0 < (i : ℝ) := i.2.1
    have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
    have := hC i
    have : 0 ≤ C * w i := by linarith
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℝ)]
  · have hi : 0 < (i : ℝ) := i.2.1
    simp only [zero_add, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    rw [abs_of_pos (mul_pos hi (by linarith [hx.1]))]
    have := hC i
    nlinarith [hx.2]

theorem hasUniformDerivBounds_id (k : ℕ) :
    HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1 (fun _ t => t) := by
  have := HasUniformDerivBounds.affine k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1 (fun _ => (0 : ℝ))
    (fun _ => ContinuousLinearMap.id ℝ ℝ) ⟨2, fun i => ⟨?_, fun x hx => ?_⟩⟩ (fun _ => zero_le_one)
  · exact this.congr_eventuallyEq (fun i x _ => Filter.Eventually.of_forall fun t => by simp)
  · have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
    simp only [Pi.one_apply]; linarith
  · simp only [zero_add, ContinuousLinearMap.id_apply, Real.norm_eq_abs, Pi.one_apply]
    rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]

theorem mapsTo_mul_left_Icc (i : Ioc (0 : ℝ) 1) :
    MapsTo (fun t => (i : ℝ) * t) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc 0 (3 / 2)) := by
  intro t ht
  have h0 : 0 < (i : ℝ) := i.2.1
  have h1 : (i : ℝ) ≤ 1 := i.2.2
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem isSmoothNear_logSincSum_of_mem_Icc (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (3 / 2)) : IsSmoothNear logSincSum y :=
  isSmoothNear_logSincSum_of_mem_Ioo y ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem hasUniformDerivBounds_sincLogProfile_comp_mul [hU : Fact UniformDerivBoundsClosedUnderComp] (k : ℕ) : HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1
    fun y₀ t => sincLogProfile (y₀ * t) + 2 * Real.log y₀ := by
  have hU' : UniformDerivBoundsClosedUnderComp := hU.out
  unfold UniformDerivBoundsClosedUnderComp at hU'
  have hC := hU' (ι := Ioc (0 : ℝ) 1) (E := ℝ) (A := ℝ) (B := ℝ) k
    (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1
  have hsc := hasUniformDerivBounds_mul_left k 1 (fun _ => zero_le_one) 1 (fun i => by simpa using i.2.2)
  have h1 := (hC.2.1 (Icc 0 (3 / 2)) logSincSum (fun i t => (i : ℝ) * t) (fun i t => (i : ℝ) * t)
    isCompact_Icc isSmoothNear_logSincSum_of_mem_Icc hsc mapsTo_mul_left_Icc).1
  have h2 := (hC.2.1 (Icc (1 / 2) (3 / 2)) (fun t => -2 * Real.log t) (fun _ t => t) (fun _ t => t)
    isCompact_Icc (fun y hy => isSmoothNear_neg_two_mul_log y (by linarith [hy.1])) (hasUniformDerivBounds_id k)
    (fun _ _ ht => ht)).1
  refine (h2.sub h1).congr_eventuallyEq (fun i t ht => ?_)
  have hi : 0 < (i : ℝ) := i.2.1
  filter_upwards [Ioi_mem_nhds (show 0 < t by linarith [ht.1])] with s hs
  simp only [Function.comp_apply]
  unfold sincLogProfile logSincSum
  rw [Real.log_mul hi.ne' (ne_of_gt hs)]
  ring

theorem hasUniformDerivBounds_log_sincSum_comp_mul [hU : Fact UniformDerivBoundsClosedUnderComp] (k : ℕ) : HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2))
    (fun y₀ => y₀) fun y₀ t => Real.log (sincSum (y₀ * t)) := by
  have hU' : UniformDerivBoundsClosedUnderComp := hU.out
  unfold UniformDerivBoundsClosedUnderComp at hU'
  have hC := hU' (ι := Ioc (0 : ℝ) 1) (E := ℝ) (A := ℝ) (B := ℝ) k
    (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) (fun i => (i : ℝ))
  have hsc := hasUniformDerivBounds_mul_left k 1 (fun _ => zero_le_one) 1 (fun i => by simpa using i.2.2)
  have h0 : HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1 (fun _ _ => (0 : ℝ)) :=
    HasUniformDerivBounds.const k _ 1 (fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩ (fun _ => zero_le_one)
  have hdiff : HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) (fun i => (i : ℝ))
      (fun i x => (fun i t => (i : ℝ) * t) i x - (fun _ _ => (0 : ℝ)) i x) :=
    (hasUniformDerivBounds_mul_left k (fun i => (i : ℝ)) (fun i => i.2.1.le) 1 (fun i => by simp)).sub
      (HasUniformDerivBounds.const k _ _ (fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩ (fun i => i.2.1.le))
  have := (hC.2.1 (Icc 0 (3 / 2)) logSincSum (fun i t => (i : ℝ) * t) (fun _ _ => (0 : ℝ))
    isCompact_Icc isSmoothNear_logSincSum_of_mem_Icc hsc mapsTo_mul_left_Icc).2 h0 (fun _ _ _ => ⟨le_refl 0, by norm_num⟩) hdiff
  refine this.congr_eventuallyEq (fun i t _ => Filter.Eventually.of_forall fun s => ?_)
  simp only
  unfold logSincSum
  rw [sincSum_zero_and_sincSum_one.1, Real.log_one, sub_zero]

end SincLogProfile

theorem sincLogProfileProperties_of_uniformDerivBoundsClosedUnderComp [Fact UniformDerivBoundsClosedUnderComp] : SincLogProfileProperties where
  contDiff_sincSum := SincLogProfile.contDiff_sincSum
  sincSum_pos := SincLogProfile.sincSum_pos
  sincSum_one_sub := SincLogProfile.sincSum_one_sub
  sincSum_zero_and_sincSum_one := SincLogProfile.sincSum_zero_and_sincSum_one
  exists_pos_le_sincSum_le_two := SincLogProfile.exists_bounds_sincSum
  sincSum_eq_sin_div := SincLogProfile.sincSum_eq
  eq_neg_log_sub_log_sinc := SincLogProfile.sincLogProfile_eq
  contDiffOn := SincLogProfile.contDiffOn_sincLogProfile
  sincLogProfile_one := SincLogProfile.sincLogProfile_one
  add_apply_one_sub := SincLogProfile.sincLogProfile_add_one_sub
  deriv_le_neg_inv := SincLogProfile.deriv_sincLogProfile_le
  inv_sq_le_deriv_deriv := SincLogProfile.one_div_sq_le_deriv_deriv_sincLogProfile
  exists_abs_deriv_le_deriv_deriv_le := SincLogProfile.exists_bound_of_pos_of_le_three_halves
  deriv_deriv_add_deriv_deriv_one_sub := SincLogProfile.deriv_deriv_sincLogProfile_add_one_sub
  hasUniformDerivBounds_rescaled := SincLogProfile.hasUniformDerivBounds_sincLogProfile_comp_mul
  hasUniformDerivBounds_log_sincSum_rescaled := SincLogProfile.hasUniformDerivBounds_log_sincSum_comp_mul

instance instFactSincLogProfileProperties [Fact UniformDerivBoundsClosedUnderComp] : Fact SincLogProfileProperties := ⟨sincLogProfileProperties_of_uniformDerivBoundsClosedUnderComp⟩

end MonopoleEquations
