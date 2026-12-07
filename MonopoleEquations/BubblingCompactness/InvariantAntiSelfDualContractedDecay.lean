import MonopoleEquations.BubblingCompactness.InvariantAntiSelfDualContractedDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace InvariantAntiSelfDualPotential
variable {r s : ℕ}

theorem norm_sum_smul_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (x : RealFourSpace) (b : Fin 4 → W)
    (B : ℝ) (hb : ∀ m, ‖b m‖ ≤ B) : ‖∑ m, x m • b m‖ ≤ 4 * ‖x‖ * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  calc ‖∑ m, x m • b m‖ ≤ ∑ m, ‖x m • b m‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin 4, ‖x‖ * B := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le x m) (hb m) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖x‖ * B := by simp; ring

theorem exists_bound_near_zero_of_norm_covariantDerivAlong_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W) (u : RealFourSpace → W)
    (hΓ : Γ.IsMetricOn {0}ᶜ) (hu : ContDiffOn ℝ ∞ u {0}ᶜ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : RealFourSpace, z ≠ 0 → ‖z‖ ≤ 1 → ∀ j, ‖covariantDerivAlong Frame.flat Γ j u z‖ ≤ K) :
    ∃ C, ∀ y : RealFourSpace, y ≠ 0 → ‖y‖ < 1 → ‖u y‖ ≤ C := by
  have hsub : sphere (0 : RealFourSpace) 1 ⊆ {0}ᶜ := fun z hz => by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨C1, hC1⟩ := (isCompact_sphere (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    (hu.continuousOn.mono hsub)
  refine ⟨1 + C1 + 4 * K, fun y hy hy1 => ?_⟩
  have ha0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set θ : RealFourSpace := ‖y‖⁻¹ • y with hθ
  have hθn : ‖θ‖ = 1 := by
    rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne']
  have hne : ∀ t : ℝ, 0 < t → t • θ ≠ 0 := fun t ht => smul_ne_zero ht.ne'
    (by intro h; rw [h, norm_zero] at hθn; exact zero_ne_one hθn)
  have hnt : ∀ t : ℝ, 0 < t → ‖t • θ‖ = t := fun t ht => by
    rw [norm_smul, hθn, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  let g : ℝ → ℝ := fun t => √(1 + ‖u (t • θ)‖ ^ 2)
  let g' : ℝ → ℝ := fun t => (2 * ⟪u (t • θ), fderiv ℝ u (t • θ) θ⟫) / (2 * √(1 + ‖u (t • θ)‖ ^ 2))
  have hder : ∀ t ∈ Icc ‖y‖ 1, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ 4 * K := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have hz := hne t ht0
    have hdu : DifferentiableAt ℝ u (t • θ) :=
      (Frame.isSmoothOn_flat isOpen_compl_singleton).differentiableAt hu hz
    have h1 : HasDerivAt (fun t => u (t • θ)) (fderiv ℝ u (t • θ) θ) t := by
      have := hdu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const θ)
      simp only [one_smul] at this
      exact this
    have h3 := (h1.norm_sq.const_add 1).sqrt (by positivity)
    refine ⟨h3, ?_⟩
    set v := u (t • θ) with hv
    set D := fderiv ℝ u (t • θ) θ with hD
    have hskew0 : ∀ j, ⟪v, Γ (t • θ) j v⟫ = 0 := fun j => by
      have := hΓ.inner_apply_eq_neg (t • θ) hz j v v
      rw [real_inner_comm] at this; linarith
    have hDsum : ⟪v, D⟫ = ∑ j, θ j * ⟪v, covariantDerivAlong Frame.flat Γ j u (t • θ)⟫ := by
      rw [hD, fderiv_apply_eq_sum_flat_directionalDeriv, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
      congr 1
      have : covariantDerivAlong Frame.flat Γ j u (t • θ) = Frame.flat.directionalDeriv j u (t • θ) + Γ (t • θ) j v := rfl
      rw [this, inner_add_right, hskew0, add_zero]
    have hinner : |⟪v, D⟫| ≤ 4 * K * ‖v‖ := by
      rw [hDsum]
      calc |∑ j, θ j * ⟪v, covariantDerivAlong Frame.flat Γ j u (t • θ)⟫|
          ≤ ∑ j, |θ j * ⟪v, covariantDerivAlong Frame.flat Γ j u (t • θ)⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 4, K * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have e1 : |θ j| ≤ 1 := by
              have := PiLp.norm_apply_le θ j; rwa [Real.norm_eq_abs, hθn] at this
            have e2 : |⟪v, covariantDerivAlong Frame.flat Γ j u (t • θ)⟫| ≤ K * ‖v‖ := by
              refine (abs_real_inner_le_norm _ _).trans ?_
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hK _ hz (by rw [hnt t ht0]; exact ht.2) j) (norm_nonneg _)
            calc |θ j| * |⟪v, covariantDerivAlong Frame.flat Γ j u (t • θ)⟫| ≤ 1 * (K * ‖v‖) :=
                  mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
              _ = K * ‖v‖ := one_mul _
        _ = 4 * K * ‖v‖ := by simp; ring
    have hs : ‖v‖ ≤ √(1 + ‖v‖ ^ 2) := by
      have := Real.abs_le_sqrt (x := ‖v‖) (y := 1 + ‖v‖ ^ 2) (by linarith)
      rwa [abs_norm] at this
    have hpos : 0 < √(1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    show ‖(2 * ⟪v, D⟫) / (2 * √(1 + ‖v‖ ^ 2))‖ ≤ 4 * K
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(1 + ‖v‖ ^ 2)),
      div_le_iff₀ (by positivity), abs_two]
    nlinarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (C := 4 * K)
    (fun t ht => (hder t ht).1.hasDerivWithinAt) (fun t ht => (hder t (Ico_subset_Icc_self ht)).2)
    1 ⟨hy1.le, le_rfl⟩
  have hga : g ‖y‖ = √(1 + ‖u y‖ ^ 2) := by
    show √(1 + ‖u (‖y‖ • θ)‖ ^ 2) = _
    rw [hθ, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  have hθs : θ ∈ sphere (0 : RealFourSpace) 1 := mem_sphere_zero_iff_norm.mpr hθn
  have hg1 : g 1 ≤ 1 + C1 := by
    show √(1 + ‖u ((1 : ℝ) • θ)‖ ^ 2) ≤ 1 + C1
    rw [one_smul]
    have hb := hC1 θ hθs
    have hn := norm_nonneg (u θ)
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hs : ‖u y‖ ≤ g ‖y‖ := by
    rw [hga]
    have := Real.abs_le_sqrt (x := ‖u y‖) (y := 1 + ‖u y‖ ^ 2) (by linarith)
    rwa [abs_norm] at this
  rw [Real.norm_eq_abs, abs_le] at hmvt
  nlinarith [hmvt.1, hmvt.2]

theorem tendsto_contractLeftMulVectorField_cocompact {A : GaugePotential r s} (I : ℍ) (hdec : ∃ C, ∀ y : RealFourSpace, 1 ≤ ‖y‖ → ‖A y‖ ≤ C / ‖y‖ ^ 2) :
    Tendsto (contractLeftMulVectorField A I) (cocompact RealFourSpace) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hdec
  have hev : ∀ᶠ y in cocompact RealFourSpace, ‖contractLeftMulVectorField A I y‖ ≤ 4 * ‖I‖ * C * ‖y‖⁻¹ := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with y hy
    have hy0 : 0 < ‖y‖ := by linarith
    calc ‖contractLeftMulVectorField A I y‖ ≤ 4 * ‖leftRightMulCLM I 1 y‖ * (C / ‖y‖ ^ 2) :=
          norm_sum_smul_le _ _ _ fun m => (PiLp.norm_apply_le (A y) m).trans (hC y hy)
      _ = 4 * ‖I‖ * C * ‖y‖⁻¹ := by rw [norm_leftRightMulCLM_one]; field_simp
  refine squeeze_zero_norm' hev ?_
  have := (tendsto_norm_cocompact_atTop (E := RealFourSpace)).inv_tendsto_atTop
  simpa using this.const_mul (4 * ‖I‖ * C)

end InvariantAntiSelfDualPotential
end MonopoleEquations
