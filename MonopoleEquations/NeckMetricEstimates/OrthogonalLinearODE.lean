import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeCorrectionCocycle

abbrev RealFourSpaceEnd := RealFourSpace →L[ℝ] RealFourSpace

theorem eq_zero_of_hasDerivAt_mul_self {A w : ℝ → RealFourSpaceEnd} (hA : Continuous A) (h0 : w 0 = 0)
    (hw : ∀ t, HasDerivAt w (A t * w t) t) (τ : ℝ) : w τ = 0 := by
  have hT : 0 < |τ| + 1 := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|τ| + 1)) (b := |τ| + 1)).exists_bound_of_continuousOn
    hA.continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : ∀ t ∈ Ioo (-(|τ| + 1)) (|τ| + 1), LipschitzOnWith K (fun v : RealFourSpaceEnd => A t * v) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun u v => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  have := ODE_solution_unique_of_mem_Ioo (v := fun t v => A t * v) (s := fun _ => univ)
    (f := w) (g := fun _ => (0 : RealFourSpaceEnd)) hlip (t₀ := 0) ⟨by linarith, hT⟩
    (fun t _ => ⟨hw t, mem_univ _⟩)
    (fun t _ => ⟨(hasDerivAt_const t (0 : RealFourSpaceEnd)).congr_deriv (by simp), mem_univ _⟩) h0
  exact this ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩

theorem norm_apply_eq_iff_star_mul_self_eq_one (O : RealFourSpaceEnd) : (∀ v, ‖O v‖ = ‖v‖) ↔ star O * O = 1 :=
  ContinuousLinearMap.norm_map_iff_adjoint_comp_self O

theorem mul_star_eq_one_of_star_mul_eq_one {O : RealFourSpaceEnd} (h : star O * O = 1) : O * star O = 1 := by
  have h1 : ((star O : RealFourSpaceEnd) : RealFourSpace →ₗ[ℝ] RealFourSpace) * (O : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1 := by
    ext1 v; exact congrArg (fun T : RealFourSpaceEnd => T v) h
  have h2 := mul_eq_one_comm.1 h1
  ext1 v
  exact congrArg (fun T : RealFourSpace →ₗ[ℝ] RealFourSpace => T v) h2

theorem star_star_mul_deriv_eq_neg {O : ℝ → RealFourSpaceEnd} {O' : RealFourSpaceEnd} {s : ℝ} (h : ∀ t, star (O t) * O t = 1)
    (hd : HasDerivAt O O' s) : star (star (O s) * O') = -(star (O s) * O') := by
  have h1 := hd.star.mul hd
  have h2 : HasDerivAt (fun t => star (O t) * O t) 0 s := by
    simp only [h]; exact hasDerivAt_const _ _
  have h3 := h1.unique h2
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left h3

theorem star_mul_self_eq_one_of_skew_ode {A h : ℝ → RealFourSpaceEnd} (hA : ∀ t, star (A t) = -A t) (h0 : h 0 = 1)
    (hw : ∀ t, HasDerivAt h (A t * h t) t) (τ : ℝ) : star (h τ) * h τ = 1 := by
  have h1 : ∀ t, HasDerivAt (fun t => star (h t) * h t) 0 t := fun t =>
    ((hw t).star.mul (hw t)).congr_deriv (by rw [star_mul, hA]; noncomm_ring)
  have := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) τ 0
  simpa [h0] using this

theorem det_pos_of_continuous_orthogonal {h : ℝ → RealFourSpaceEnd} (hc : Continuous h) (h0 : h 0 = 1)
    (ho : ∀ t, star (h t) * h t = 1) (τ : ℝ) : 0 < (h τ).det := by
  have hne : ∀ t, (h t).det ≠ 0 := by
    intro t ht
    have h1 : ((star (h t) : RealFourSpaceEnd) : RealFourSpace →ₗ[ℝ] RealFourSpace) * (h t : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1 := by
      ext1 v; exact congrArg (fun T : RealFourSpaceEnd => T v) (ho t)
    have h2 := congrArg LinearMap.det h1
    rw [map_mul, map_one, show LinearMap.det (h t : RealFourSpace →ₗ[ℝ] RealFourSpace) = 0 from ht] at h2
    simp at h2
  have hcd : Continuous fun t => (h t).det := ContinuousLinearMap.continuous_det.comp hc
  by_contra hn
  have h1 : (h 0).det = 1 := by
    rw [h0]; exact (map_one LinearMap.det : LinearMap.det (1 : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1)
  obtain ⟨t, ht⟩ := intermediate_value_univ τ 0 hcd
    (show (0 : ℝ) ∈ Icc (h τ).det (h 0).det from ⟨not_lt.1 hn, by rw [h1]; norm_num⟩)
  exact hne t ht

theorem solution_commute_of_coeff_commute {A h : ℝ → RealFourSpaceEnd} {J : RealFourSpaceEnd} (hc : Continuous A) (hA : ∀ t, A t * J = J * A t)
    (h0 : h 0 = 1) (hw : ∀ t, HasDerivAt h (A t * h t) t) (τ : ℝ) : h τ * J = J * h τ := by
  have := eq_zero_of_hasDerivAt_mul_self (w := fun t => h t * J - J * h t) hc (by simp [h0]) (fun t =>
    (((hw t).mul_const J).sub ((hw t).const_mul J)).congr_deriv
      (by rw [mul_sub, ← mul_assoc J, ← hA]; noncomm_ring)) τ
  exact sub_eq_zero.1 this

theorem star_mul_deriv_commute_of_commute_sign {O : ℝ → RealFourSpaceEnd} {O' J : RealFourSpaceEnd} {s ε : ℝ} (hε : ε * ε = 1) (h : star (O s) * O s = 1)
    (hJ : ∀ t, O t * J = ε • (J * O t)) (hd : HasDerivAt O O' s) :
    star (O s) * O' * J = J * (star (O s) * O') := by
  have h1 : O' * J = ε • (J * O') := by
    have h2 := hd.mul_const J
    simp only [hJ] at h2
    exact h2.unique ((hd.const_mul J).const_smul ε)
  have h3 : J * star (O s) = ε • (star (O s) * J) := by
    calc J * star (O s) = star (O s) * (O s * J) * star (O s) := by
          rw [← mul_assoc, h, one_mul]
      _ = ε • (star (O s) * J * (O s * star (O s))) := by
          rw [hJ]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [mul_star_eq_one_of_star_mul_eq_one h, mul_one]
  rw [mul_assoc, h1, ← mul_assoc J, h3]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

def complexStructureOperator : RealFourSpaceEnd := leftRightMulCLM (imaginaryUnits 0) 1
theorem complexStructure_apply (v : RealFourSpace) : complexStructureOperator v = complexStructure v := rfl

theorem exists_sign_commute_of_continuous (hL : OrthogonalComplexStructureFacts) {O : ℝ → RealFourSpaceEnd} (hc : Continuous O) (h : ∀ t, IsOrientedOrthogonalNormalizingIf (O t) True) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ t, O t * complexStructureOperator = ε • (complexStructureOperator * O t) := by
  have hs : Continuous fun t => complexStructureSign (O t) := by
    unfold complexStructureSign
    simp only [← complexStructure_apply]
    exact (hc.clm_apply continuous_const).inner (complexStructureOperator.continuous.comp (hc.clm_apply continuous_const))
  have hpm : ∀ t, complexStructureSign (O t) = 1 ∨ complexStructureSign (O t) = -1 := fun t =>
    (hL.commute_or_anticommute_complexStructure (h t)).imp And.left And.left
  have hne : ∀ a b, complexStructureSign (O a) = -1 → complexStructureSign (O b) = 1 → False := by
    intro a b ha hb
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hs
      (show (0 : ℝ) ∈ Icc (complexStructureSign (O a)) (complexStructureSign (O b)) by rw [ha, hb]; norm_num)
    have ht' : complexStructureSign (O t) = 0 := ht
    rcases hpm t with h1 | h1 <;> rw [ht'] at h1 <;> norm_num at h1
  rcases hpm 0 with h0 | h0
  · refine ⟨1, by norm_num, fun t => ?_⟩
    rcases hL.commute_or_anticommute_complexStructure (h t) with ⟨_, h1⟩ | ⟨h1, _⟩
    · ext1 v; simpa [complexStructure_apply] using h1 v
    · exact (hne _ _ h1 h0).elim
  · refine ⟨-1, by norm_num, fun t => ?_⟩
    rcases hL.commute_or_anticommute_complexStructure (h t) with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact (hne _ _ h0 h1).elim
    · ext1 v; simpa [complexStructure_apply] using h1 v

theorem conj_star_mul_deriv_of_mul_eq {P Q T : ℝ → RealFourSpaceEnd} {P' Q' T' : RealFourSpaceEnd} {s : ℝ} (h : ∀ t, Q t * P t = T t)
    (hP : HasDerivAt P P' s) (hQ : HasDerivAt Q Q' s) (hT : HasDerivAt T T' s)
    (oP : star (P s) * P s = 1) (oQ : star (Q s) * Q s = 1) :
    P s * (star (T s) * T') = star (Q s) * Q' * P s + P' := by
  have h1 : T' = Q' * P s + Q s * P' := by
    have h2 : HasDerivAt (fun t => Q t * P t) T' s := by simp only [h]; exact hT
    exact h2.unique (hQ.mul hP)
  rw [h1, ← h, star_mul, ← mul_assoc, ← mul_assoc, mul_star_eq_one_of_star_mul_eq_one oP, one_mul, mul_add,
    ← mul_assoc, ← mul_assoc, oQ, one_mul]

theorem mul_solution_eq_of_intertwining {P P' A B h k : ℝ → RealFourSpaceEnd} (hB : Continuous B)
    (hP : ∀ t, HasDerivAt P (P' t) t) (hh : ∀ t, HasDerivAt h (A t * h t) t)
    (hk : ∀ t, HasDerivAt k (B t * k t) t) (h0 : h 0 = 1) (k0 : k 0 = 1)
    (he : ∀ t, P t * A t + P' t = B t * P t) (τ : ℝ) : P τ * h τ = k τ * P 0 := by
  have := eq_zero_of_hasDerivAt_mul_self (w := fun t => P t * h t - k t * P 0) hB (by simp [h0, k0]) (fun t =>
    (((hP t).mul (hh t)).sub ((hk t).mul_const (P 0))).congr_deriv
      (by rw [mul_sub, ← mul_assoc (B t), ← he]; noncomm_ring)) τ
  exact sub_eq_zero.1 this

end GaugeCorrectionCocycle
end MonopoleEquations
