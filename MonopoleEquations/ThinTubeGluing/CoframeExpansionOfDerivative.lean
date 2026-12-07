import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
open scoped Topology RealInnerProductSpace ContDiff ENNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem contDiffOn_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro x hx
  obtain ⟨E, hE⟩ := he.isInvertible x hx
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e x) := hE ▸ contDiffAt_map_inverse E
  exact (h1.comp x ((he.contDiffOn x hx).contDiffAt (he.isOpen.mem_nhds hx))).contDiffWithinAt

theorem sum_smul_single_eq (v : RealFourSpace) : ∑ m, v m • EuclideanSpace.single m (1 : ℝ) = v := by
  ext i
  simp [Pi.single_apply]

theorem sum_coframe_smul_basisVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {z : RealFourSpace} (hz : z ∈ U) (v : RealFourSpace) :
    ∑ i, e.coframe z v i • e.basisVector i z = v := by
  conv_rhs => rw [← (he.isInvertible z hz).self_apply_inverse v, ← sum_smul_single_eq ((e z).inverse v)]
  simp [map_sum, map_smul, Frame.basisVector, Frame.coframe]

theorem fderiv_eq_sum_coframe_smul_directionalDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {z : RealFourSpace} (hz : z ∈ U)
    (ξ : RealFourSpace → W) (v : RealFourSpace) : fderiv ℝ ξ z v = ∑ i, e.coframe z v i • e.directionalDeriv i ξ z := by
  conv_lhs => rw [← sum_coframe_smul_basisVector he hz v]
  simp [map_sum, map_smul, Frame.directionalDeriv]

theorem inner_fderiv_eq_sum_coframe_mul_inner_covariantDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {z : RealFourSpace} (hz : z ∈ U)
    (Γ : Connection W) (hΓ : ∀ i v, ⟪Γ z i v, v⟫ = 0) (ξ : RealFourSpace → W) (v : RealFourSpace) :
    ⟪ξ z, fderiv ℝ ξ z v⟫ = ∑ i, e.coframe z v i * ⟪ξ z, covariantDeriv e Γ ξ z i⟫ := by
  rw [fderiv_eq_sum_coframe_smul_directionalDeriv he hz, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]
  congr 1
  simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, inner_add_right]
  rw [show ⟪ξ z, Γ z i (ξ z)⟫ = 0 by rw [real_inner_comm]; exact hΓ i (ξ z), add_zero]

theorem abs_inner_fderiv_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {z : RealFourSpace} (hz : z ∈ U)
    (Γ : Connection W) (hΓ : ∀ i v, ⟪Γ z i v, v⟫ = 0) (ξ : RealFourSpace → W) (v : RealFourSpace) :
    |⟪ξ z, fderiv ℝ ξ z v⟫| ≤ 4 * (‖e.coframe z‖ * ‖v‖ * ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖) := by
  rw [inner_fderiv_eq_sum_coframe_mul_inner_covariantDeriv he hz Γ hΓ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |e.coframe z v i * ⟪ξ z, covariantDeriv e Γ ξ z i⟫| ≤ ‖e.coframe z‖ * ‖v‖ * ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖ := by
    intro i
    rw [abs_mul]
    have h1 : |e.coframe z v i| ≤ ‖e.coframe z‖ * ‖v‖ := by
      have := PiLp.norm_apply_le (e.coframe z v) i
      rw [Real.norm_eq_abs] at this
      exact this.trans ((e.coframe z).le_opNorm v)
    have h2 : |⟪ξ z, covariantDeriv e Γ ξ z i⟫| ≤ ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ i) (norm_nonneg _)
    calc |e.coframe z v i| * |⟪ξ z, covariantDeriv e Γ ξ z i⟫| ≤ (‖e.coframe z‖ * ‖v‖) * (‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc ∑ i, |e.coframe z v i * ⟪ξ z, covariantDeriv e Γ ξ z i⟫| ≤ ∑ _i : Fin 4, ‖e.coframe z‖ * ‖v‖ * ‖covariantDeriv e Γ ξ z‖ * ‖ξ z‖ :=
        Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp

end MonopoleEquations.CovariantJetNormEstimates
