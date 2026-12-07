import Mathlib

open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

theorem hasDerivAt_line_of_hasDerivAt_zero (f : E → F) (D : E → E →L[ℝ] F) (A : Submodule ℝ E)
    (h : ∀ z ∈ A, ∀ w ∈ A, HasDerivAt (fun s : ℝ => f (z + s • w)) (D z w) 0)
    {z w : E} (hz : z ∈ A) (hw : w ∈ A) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • w)) (D (z + s • w) w) s := by
  have h1 := h (z + s • w) (A.add_mem hz (A.smul_mem s hw)) w hw
  have h1' : HasDerivAt (fun r : ℝ => f (z + s • w + r • w)) (D (z + s • w) w) ((fun x : ℝ => x - s) s) := by
    simpa using h1
  have h3 : HasDerivAt (fun x : ℝ => x - s) 1 s := (hasDerivAt_id' s).sub_const s
  have h2 := HasDerivAt.scomp (h := fun x : ℝ => x - s) s h1' h3
  rw [one_smul] at h2
  convert h2 using 1
  funext s'
  simp only [Function.comp, id]
  congr 1
  rw [sub_smul]; abel

theorem sub_eq_integral_line_of_mem (f : E → F) (D : E → E →L[ℝ] F) (hD : Continuous D) (A : Submodule ℝ E)
    (h : ∀ z ∈ A, ∀ w ∈ A, HasDerivAt (fun s : ℝ => f (z + s • w)) (D z w) 0)
    {z w : E} (hz : z ∈ A) (hw : w ∈ A) :
    f (z + w) - f z = ∫ s in (0 : ℝ)..1, D (z + s • w) w := by
  have hc : Continuous fun s : ℝ => D (z + s • w) w :=
    (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => f (z + s • w))
    (fun s _ => hasDerivAt_line_of_hasDerivAt_zero f D A h hz hw s) (hc.intervalIntegrable 0 1)
  rw [this]; simp

theorem sub_eq_integral_line (f : E → F) (D : E → E →L[ℝ] F) (hf : Continuous f) (hD : Continuous D)
    (A : Submodule ℝ E) (hA : Dense (A : Set E))
    (h : ∀ z ∈ A, ∀ w ∈ A, HasDerivAt (fun s : ℝ => f (z + s • w)) (D z w) 0) (z w : E) :
    f (z + w) - f z = ∫ s in (0 : ℝ)..1, D (z + s • w) w := by
  have hP : Continuous fun p : E × E => f (p.1 + p.2) - f p.1 :=
    (hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_fst)
  have hQ : Continuous fun p : E × E => ∫ s in (0 : ℝ)..1, D (p.1 + s • p.2) p.2 := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hD.comp ((continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst)))).clm_apply
      (continuous_snd.comp continuous_fst)
  have heq := Continuous.ext_on (hA.prod hA) hP hQ (fun p hp => sub_eq_integral_line_of_mem f D hD A h hp.1 hp.2)
  exact congrFun heq (z, w)

theorem hasFDerivAt_of_hasDerivAt_line (f : E → F) (D : E → E →L[ℝ] F) (hf : Continuous f) (hD : Continuous D)
    (A : Submodule ℝ E) (hA : Dense (A : Set E))
    (h : ∀ z ∈ A, ∀ w ∈ A, HasDerivAt (fun s : ℝ => f (z + s • w)) (D z w) 0) (z : E) :
    HasFDerivAt f (D z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hD.continuousAt c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with w hw
  have hw' : ‖w‖ < δ := by simpa using hw
  have hc1 : Continuous fun s : ℝ => D (z + s • w) w :=
    (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hconst : D z w = ∫ _s in (0 : ℝ)..1, D z w := by simp
  rw [sub_eq_integral_line f D hf hD A hA h z w, hconst,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
  calc ‖∫ s in (0 : ℝ)..1, (D (z + s • w) w - D z w)‖ ≤ c * ‖w‖ * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hs
        have hd : dist (z + s • w) z < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs'.1]
          calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs'.2 (norm_nonneg _)
            _ < δ := by rwa [one_mul]
        have hb := hball hd
        rw [dist_eq_norm] at hb
        calc ‖D (z + s • w) w - D z w‖ = ‖(D (z + s • w) - D z) w‖ := by
              simp only [ContinuousLinearMap.sub_apply]
          _ ≤ ‖D (z + s • w) - D z‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)
    _ = c * ‖w‖ := by simp

end SuperpositionOperatorSmoothness
end MonopoleEquations
