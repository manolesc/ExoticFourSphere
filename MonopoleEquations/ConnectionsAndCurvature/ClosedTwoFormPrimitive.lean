import MonopoleEquations.ConnectionsAndCurvature.StarConvexPrimitive
open scoped ContDiff Topology Interval
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialHomotopyIntegral
variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem exists_oneForm_primitive_of_closed_twoForm {U : Set H} {z : H} {β : H → H →L[ℝ] H →L[ℝ] W} (hU : IsOpen U)
    (hz : StarConvex ℝ z U) (hβ : ContDiffOn ℝ ∞ β U)
    (hskew : ∀ x ∈ U, ∀ v w, β x v w = -β x w v)
    (hcl : ∀ x ∈ U, ∀ u v w,
      fderiv ℝ β x u v w + fderiv ℝ β x v w u + fderiv ℝ β x w u v = 0) :
    ∃ α : H → H →L[ℝ] W, ContDiffOn ℝ ∞ α U ∧
      ∀ x ∈ U, ∀ v w, fderiv ℝ α x v w - fderiv ℝ α x w v = β x v w := by
  set F : ℝ × H → H →L[ℝ] W := fun p => p.1 • β (z + p.1 • (p.2 - z)) (p.2 - z) with hFdef
  have hF : ContDiffOn ℝ ∞ F (radialHomotopyPreimage z U) :=
    contDiffOn_fst.smul ((hβ.comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × H => z + p.1 • (p.2 - z))).contDiffOn
      (fun p hp => hp)).clm_apply (by fun_prop))
  refine ⟨fun y => ∫ t in (0:ℝ)..1, F (t, y),
    contDiffOn_integral_unitInterval (isOpen_radialHomotopyPreimage hU) hU hF (unitInterval_prod_subset_radialHomotopyPreimage hz), fun x hx v w => ?_⟩
  rw [(hasFDerivAt_integral_fderivSnd (isOpen_radialHomotopyPreimage hU) hF (unitInterval_prod_subset_radialHomotopyPreimage hz) hx).fderiv]
  have hdiff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ β (z + t • (x - z)) := fun t ht =>
    (hβ.contDiffAt (hU.mem_nhds (add_smul_sub_mem_of_starConvex hz ht hx))).differentiableAt (by simp)
  have hpd : ∀ t ∈ Icc (0:ℝ) 1, ∀ v w, fderivSnd F (t, x) v w =
      t • (β (z + t • (x - z)) v w + t • fderiv ℝ β (z + t • (x - z)) v (x - z) w) := by
    intro t ht v w
    have := (hasFDerivAt_fderivSnd (isOpen_radialHomotopyPreimage hU) hF (unitInterval_prod_subset_radialHomotopyPreimage hz ⟨ht, hx⟩)).unique
      ((hasFDerivAt_apply_homothety_sub (hdiff t ht)).const_smul t)
    rw [this]; simp
  have hcont : ContinuousOn (fun t : ℝ => fderivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_fderivSnd (isOpen_radialHomotopyPreimage hU) hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => unitInterval_prod_subset_radialHomotopyPreimage hz ⟨ht, hx⟩)
  have hcv : ∀ v, ContinuousOn (fun t : ℝ => fderivSnd F (t, x) v) (Icc 0 1) := fun v =>
    (ContinuousLinearMap.apply ℝ (H →L[ℝ] W) v).continuous.comp_continuousOn hcont
  have hcvw : ∀ v w, ContinuousOn (fun t : ℝ => fderivSnd F (t, x) v w) (Icc 0 1) := fun v w =>
    (ContinuousLinearMap.apply ℝ W w).continuous.comp_continuousOn (hcv v)
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable_of_Icc zero_le_one),
    ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable_of_Icc zero_le_one),
    ContinuousLinearMap.intervalIntegral_apply ((hcv v).intervalIntegrable_of_Icc zero_le_one),
    ContinuousLinearMap.intervalIntegral_apply ((hcv w).intervalIntegrable_of_Icc zero_le_one),
    ← intervalIntegral.integral_sub ((hcvw v w).intervalIntegrable_of_Icc zero_le_one)
      ((hcvw w v).intervalIntegrable_of_Icc zero_le_one)]
  have hft : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => (s * s) • β (z + s • (x - z)) v w)
      (fderivSnd F (t, x) v w - fderivSnd F (t, x) w v) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hp := add_smul_sub_mem_of_starConvex hz ht hx
    have h1 : HasDerivAt (fun s : ℝ => β (z + s • (x - z)) v w)
        (fderiv ℝ β (z + t • (x - z)) (x - z) v w) t := by
      have := ((ContinuousLinearMap.apply ℝ W w ∘L ContinuousLinearMap.apply ℝ (H →L[ℝ] W) v
        ).hasFDerivAt.comp (z + t • (x - z)) (hdiff t ht).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_lineMap z x t)
      exact this
    have h2 : HasDerivAt (fun s : ℝ => (s * s) • β (z + s • (x - z)) v w)
        ((t * t) • fderiv ℝ β (z + t • (x - z)) (x - z) v w +
          (1 * t + t * 1) • β (z + t • (x - z)) v w) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).smul h1
    convert h2 using 1
    rw [hpd t ht v w, hpd t ht w v, hskew _ hp w v,
      fderiv_antisymm_of_antisymm hU hp (hdiff t ht) hskew v (x - z) w]
    have hb := hcl _ hp (x - z) v w
    linear_combination (norm := module) (-(t * t)) • hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hft
    (((hcvw v w).sub (hcvw w v)).intervalIntegrable_of_Icc zero_le_one)]
  simp

end RadialHomotopyIntegral
end MonopoleEquations
