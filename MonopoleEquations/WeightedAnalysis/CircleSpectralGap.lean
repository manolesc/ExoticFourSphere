import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleSpectralGap
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_norm_le_mul_norm_of_injective (T : W →L[ℝ] W) (hT : Function.Injective T) :
    ∃ K, 0 ≤ K ∧ ∀ v, ‖v‖ ≤ K * ‖T v‖ := by
  have hs : Function.Surjective (T : W →ₗ[ℝ] W) := LinearMap.injective_iff_surjective.1 hT
  let e : W ≃ₗ[ℝ] W := LinearEquiv.ofBijective (T : W →ₗ[ℝ] W) ⟨hT, hs⟩
  let e' : W ≃L[ℝ] W := e.toContinuousLinearEquiv
  refine ⟨‖(e'.symm : W →L[ℝ] W)‖, norm_nonneg _, fun v => ?_⟩
  have h1 : e'.symm (T v) = v := by
    have : e' v = T v := rfl
    rw [← this, ContinuousLinearEquiv.symm_apply_apply]
  calc ‖v‖ = ‖(e'.symm : W →L[ℝ] W) (T v)‖ := by rw [ContinuousLinearEquiv.coe_coe, h1]
    _ ≤ _ := ContinuousLinearMap.le_opNorm _ _

end CircleSpectralGap

theorem CircleSpectralGap.sq_intervalIntegral_le_pi_mul_integral_sq (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0:ℝ)..Real.pi, g θ) ^ 2 ≤ Real.pi * ∫ θ in (0:ℝ)..Real.pi, g θ ^ 2 := by
  set I := ∫ θ in (0:ℝ)..Real.pi, g θ
  set J := ∫ θ in (0:ℝ)..Real.pi, g θ ^ 2
  have hpi := Real.pi_pos
  set a := I / Real.pi
  have h0 : 0 ≤ ∫ θ in (0:ℝ)..Real.pi, (g θ - a) ^ 2 :=
    intervalIntegral.integral_nonneg hpi.le (fun θ _ => sq_nonneg _)
  have hexp : ∫ θ in (0:ℝ)..Real.pi, (g θ - a) ^ 2 = J - 2 * a * I + a ^ 2 * Real.pi := by
    have : (fun θ => (g θ - a) ^ 2) = fun θ => (g θ ^ 2 - (2 * a) * g θ) + a ^ 2 := by
      ext; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [smul_eq_mul, sub_zero]; ring
    · exact (hg.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hg).intervalIntegrable _ _
    · exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have key : J - 2 * a * I + a ^ 2 * Real.pi = J - I ^ 2 / Real.pi := by
    simp only [a]; field_simp; ring
  rw [hexp, key, sub_nonneg, div_le_iff₀ hpi] at h0
  linarith

theorem halfCircleTwistedEstimate_holds : HalfCircleTwistedEstimate := by
  intro W _ _ _ σ S hgap
  set X : W →L[ℝ] W := NormedSpace.exp (Real.pi • S) with hXdef
  set E : ℝ → W →L[ℝ] W := fun t => NormedSpace.exp (t • (-S)) with hEdef
  have hEd : ∀ t, HasDerivAt E (E t * (-S)) t := fun t => hasDerivAt_exp_smul_const (-S) t
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t => (hEd t).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    hEc.continuousOn
  let T : W →L[ℝ] W := 1 - σ ∘L X
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply hgap
    have : v - σ (X v) = 0 := hv
    exact (sub_eq_zero.1 this).symm
  obtain ⟨K, hK0, hK⟩ := CircleSpectralGap.exists_norm_le_mul_norm_of_injective T hTinj
  refine ⟨(K * ‖σ‖ * ‖X‖ * M) ^ 2 * Real.pi, fun u hu hper => ?_⟩
  have hud : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hu'c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  set f : ℝ → W := fun θ => deriv u θ - S (u θ) with hfdef
  have hfc : Continuous f := hu'c.sub (S.continuous.comp hu.continuous)
  have hv : ∀ θ, HasDerivAt (fun t => E t (u t)) (E θ (f θ)) θ := by
    intro θ
    have h2 := (hEd θ).clm_apply (hud θ).hasDerivAt
    convert h2 using 1
    simp only [hfdef]
    rw [map_sub]
    change _ = E θ (-(S (u θ))) + _
    rw [map_neg]
    abel
  have hgc : Continuous fun θ => E θ (f θ) := hEc.clm_apply hfc
  have hFTC : ∫ θ in (0:ℝ)..Real.pi, E θ (f θ) = E Real.pi (u Real.pi) - E 0 (u 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hv θ) (hgc.intervalIntegrable _ _)
  set w := ∫ θ in (0:ℝ)..Real.pi, E θ (f θ) with hwdef
  have hE0 : E 0 = 1 := by simp [hEdef]
  have hXE : X * E Real.pi = 1 := by
    simp only [hXdef, hEdef]
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
    · simp
    · exact ((Commute.refl S).neg_right).smul_left _ |>.smul_right _
    · exact (NormedSpace.expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top _ _
    · exact (NormedSpace.expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top _ _
  have huπ : u Real.pi = X (u 0 + w) := by
    have : E Real.pi (u Real.pi) = u 0 + w := by
      rw [hFTC, hE0]; simp
    rw [← this, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hXE]; rfl
  have hTu : T (u 0) = σ (X w) := by
    calc T (u 0) = u 0 - σ (X (u 0)) := rfl
      _ = σ (X (u 0 + w)) - σ (X (u 0)) := by rw [← huπ, ← hper]
      _ = σ (X w) := by rw [map_add, map_add]; abel
  have hw : ‖w‖ ≤ M * ∫ θ in (0:ℝ)..Real.pi, ‖f θ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
      (Filter.Eventually.of_forall fun θ hθ => ?_) ((continuous_const.mul hfc.norm).intervalIntegrable _ _)
    calc ‖E θ (f θ)‖ ≤ ‖E θ‖ * ‖f θ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖f θ‖ := mul_le_mul_of_nonneg_right (hM θ (Set.Ioc_subset_Icc_self hθ)) (norm_nonneg _)
  have hA : 0 ≤ K * ‖σ‖ * ‖X‖ := by positivity
  have h1 : ‖u 0‖ ≤ K * ‖σ‖ * ‖X‖ * (M * ∫ θ in (0:ℝ)..Real.pi, ‖f θ‖) := by
    calc ‖u 0‖ ≤ K * ‖T (u 0)‖ := hK _
      _ = K * ‖σ (X w)‖ := by rw [hTu]
      _ ≤ K * (‖σ‖ * (‖X‖ * ‖w‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          exact (σ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))
      _ = K * ‖σ‖ * ‖X‖ * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hA
  have hCS := CircleSpectralGap.sq_intervalIntegral_le_pi_mul_integral_sq (fun θ => ‖f θ‖) hfc.norm
  have h2 : ‖u 0‖ ^ 2 ≤ (K * ‖σ‖ * ‖X‖ * (M * ∫ θ in (0:ℝ)..Real.pi, ‖f θ‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖u 0‖ ^ 2 ≤ _ := h2
    _ = (K * ‖σ‖ * ‖X‖ * M) ^ 2 * (∫ θ in (0:ℝ)..Real.pi, ‖f θ‖) ^ 2 := by ring
    _ ≤ (K * ‖σ‖ * ‖X‖ * M) ^ 2 * (Real.pi * ∫ θ in (0:ℝ)..Real.pi, ‖f θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = _ := by ring

instance instFactHalfCircleTwistedEstimate : Fact HalfCircleTwistedEstimate := ⟨halfCircleTwistedEstimate_holds⟩

end MonopoleEquations
