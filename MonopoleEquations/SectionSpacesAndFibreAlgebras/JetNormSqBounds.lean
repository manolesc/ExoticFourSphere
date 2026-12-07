import MonopoleEquations.SectionSpacesAndFibreAlgebras.FieldStrengthJetContinuity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeInvariantOpenDomain
open MonopoleEquations

theorem norm_lt_and_norm_fderiv_lt_of_jetNormSq_lt {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {x : RealFourSpace} {d : ℝ}
    (hd : 0 ≤ d) (h : jetNormSq 1 f x < d ^ 2) : ‖f x‖ < d ∧ ‖fderiv ℝ f x‖ < d := by
  have h0 := DegreeHomotopyInvariance.sq_norm_iteratedFDeriv_le_jetNormSq (k := 1) (j := 0) (by omega) f x
  have h1 := DegreeHomotopyInvariance.sq_norm_iteratedFDeriv_le_jetNormSq (k := 1) (j := 1) le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hd (h0.trans_lt h), lt_of_pow_lt_pow_left₀ 2 hd (h1.trans_lt h)⟩

theorem abs_sq_norm_apply_sub_sq_norm_apply_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : V →L[ℝ] V) {p q : V}
    {d C0 : ℝ} (hd : ‖p - q‖ ≤ d) (hd1 : d ≤ 1) (hq : ‖q‖ ≤ C0) :
    |‖L p‖ ^ 2 - ‖L q‖ ^ 2| ≤ ‖L‖ ^ 2 * (2 * C0 + 1) * d := by
  have h1 : |‖L p‖ - ‖L q‖| ≤ ‖L‖ * d := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hp : ‖p‖ ≤ C0 + d := by
    have := norm_le_norm_add_norm_sub' p q
    linarith [norm_sub_rev p q]
  have h2 : ‖L p‖ + ‖L q‖ ≤ ‖L‖ * (2 * C0 + 1) := by
    have a1 := L.le_opNorm p
    have a2 := L.le_opNorm q
    have hL := norm_nonneg L
    nlinarith
  have e : ‖L p‖ ^ 2 - ‖L q‖ ^ 2 = (‖L p‖ - ‖L q‖) * (‖L p‖ + ‖L q‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  calc |‖L p‖ - ‖L q‖| * (‖L p‖ + ‖L q‖) ≤ (‖L‖ * d) * (‖L‖ * (2 * C0 + 1)) :=
        mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = ‖L‖ ^ 2 * (2 * C0 + 1) * d := by ring

theorem tendsto_of_abs_sub_lt_inv_succ {l : Filter ℕ} (hl : l ≤ atTop) {tn : ℕ → ℝ} {t : ℝ}
    (htn : ∀ n, |tn n - t| < 1 / ((n : ℝ) + 1)) : Tendsto tn l (𝓝 t) :=
  tendsto_of_norm_sub_le_inv_succ hl (g := fun _ => t) tendsto_const_nhds
    (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact (htn n).le)

theorem eventually_mul_inv_succ_lt {l : Filter ℕ} (hl : l ≤ atTop) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in l, k * (1 / ((n : ℝ) + 1)) < ε := by
  have h : Tendsto (fun n : ℕ => k * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul k
  exact (h.eventually (gt_mem_nhds hε)).filter_mono hl

end MonopoleEquations.GaugeInvariantOpenDomain
