import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaledBumpFunction

def unitBump : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, one_lt_two⟩

def scaledBump (ρ : ℝ) (c : RealFourSpace) (y : RealFourSpace) : ℝ := unitBump (ρ⁻¹ • (y - c))

theorem contDiff_scaledBump (ρ : ℝ) (c : RealFourSpace) : ContDiff ℝ ∞ (scaledBump ρ c) :=
  unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

theorem scaledBump_nonneg (ρ : ℝ) (c y : RealFourSpace) : 0 ≤ scaledBump ρ c y := unitBump.nonneg

theorem scaledBump_le_one (ρ : ℝ) (c y : RealFourSpace) : scaledBump ρ c y ≤ 1 := unitBump.le_one

theorem norm_inv_smul_sub_eq_dist_div {ρ : ℝ} (hρ : 0 < ρ) (c y : RealFourSpace) : ‖ρ⁻¹ • (y - c)‖ = dist y c / ρ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), dist_eq_norm, inv_mul_eq_div]

theorem scaledBump_eq_one_of_dist_le {ρ : ℝ} (hρ : 0 < ρ) {c y : RealFourSpace} (h : dist y c ≤ ρ) : scaledBump ρ c y = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_inv_smul_sub_eq_dist_div hρ]
  exact (div_le_one hρ).2 h

theorem scaledBump_eq_zero_of_two_mul_le_dist {ρ : ℝ} (hρ : 0 < ρ) {c y : RealFourSpace} (h : 2 * ρ ≤ dist y c) : scaledBump ρ c y = 0 := by
  apply unitBump.zero_of_le_dist
  rw [dist_zero_right, norm_inv_smul_sub_eq_dist_div hρ]
  exact (le_div_iff₀ hρ).2 h

theorem contDiff_one_unitBump : ContDiff ℝ 1 (unitBump : RealFourSpace → ℝ) := unitBump.contDiff

theorem hasFDerivAt_scaledBump (ρ : ℝ) (c y : RealFourSpace) :
    HasFDerivAt (scaledBump ρ c) (fderiv ℝ unitBump (ρ⁻¹ • (y - c)) ∘L (ρ⁻¹ • ContinuousLinearMap.id ℝ RealFourSpace)) y := by
  have hA : HasFDerivAt (fun y : RealFourSpace => ρ⁻¹ • (y - c)) (ρ⁻¹ • ContinuousLinearMap.id ℝ RealFourSpace) y :=
    ((hasFDerivAt_id y).sub_const c).const_smul ρ⁻¹
  exact (contDiff_one_unitBump.differentiable one_ne_zero _).hasFDerivAt.comp y hA

theorem exists_bound_norm_fderiv_unitBump : ∃ C0, 0 ≤ C0 ∧ ∀ z, ‖fderiv ℝ unitBump z‖ ≤ C0 := by
  obtain ⟨C, hC⟩ := (contDiff_one_unitBump.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (unitBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

theorem norm_fderiv_scaledBump_le {C0 : ℝ} (hC0 : ∀ z, ‖fderiv ℝ unitBump z‖ ≤ C0) {ρ : ℝ} (hρ : 0 < ρ) (c y : RealFourSpace) :
    ‖fderiv ℝ (scaledBump ρ c) y‖ ≤ C0 / ρ := by
  rw [(hasFDerivAt_scaledBump ρ c y).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ρ⁻¹ • ContinuousLinearMap.id ℝ RealFourSpace‖ ≤ ρ⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    exact mul_le_of_le_one_right (inv_pos.2 hρ).le (ContinuousLinearMap.norm_id_le)
  rw [div_eq_mul_inv]
  exact mul_le_mul (hC0 _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC0 0))

theorem scaledBump_eventuallyEq_zero_of_two_mul_lt_dist {ρ : ℝ} (hρ : 0 < ρ) {c y : RealFourSpace} (h : 2 * ρ < dist y c) :
    scaledBump ρ c =ᶠ[𝓝 y] fun _ => 0 := by
  have : {z : RealFourSpace | 2 * ρ < dist z c} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h
  filter_upwards [this] with z hz
  exact scaledBump_eq_zero_of_two_mul_le_dist hρ hz.le

theorem covariantDeriv_zero_apply (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (i : Fin 4) :
    covariantDeriv e (0 : Connection ℝ) u x i = fderiv ℝ u x (e x (EuclideanSpace.single i 1)) := by
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]

theorem covariantDeriv_zero_congr_of_eventuallyEq (e : Frame) {u v : RealFourSpace → ℝ} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v) :
    covariantDeriv e (0 : Connection ℝ) u x = covariantDeriv e (0 : Connection ℝ) v x := by
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem covariantDeriv_zero_eq_zero_of_eventuallyEq_zero (e : Frame) {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] fun _ => 0) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  rw [covariantDeriv_zero_congr_of_eventuallyEq e h]
  ext i
  simp [covariantDeriv_zero_apply]

theorem norm_covariantDeriv_zero_sq_le (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) :
    ‖covariantDeriv e (0 : Connection ℝ) u x‖ ^ 2 ≤ 4 * (‖fderiv ℝ u x‖ * ‖e x‖) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ i, ‖covariantDeriv e (0 : Connection ℝ) u x i‖ ^ 2 ≤ (‖fderiv ℝ u x‖ * ‖e x‖) ^ 2 := by
    intro i
    rw [covariantDeriv_zero_apply]
    have h1 : ‖fderiv ℝ u x (e x (EuclideanSpace.single i 1))‖ ≤ ‖fderiv ℝ u x‖ * ‖e x‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [EuclideanSpace.norm_single, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∑ i, ‖covariantDeriv e (0 : Connection ℝ) u x i‖ ^ 2 ≤ ∑ _i : Fin 4, (‖fderiv ℝ u x‖ * ‖e x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = 4 * (‖fderiv ℝ u x‖ * ‖e x‖) ^ 2 := by simp

end ScaledBumpFunction
end MonopoleEquations
