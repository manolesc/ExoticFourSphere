import MonopoleEquations.ConnectionsAndCurvature.SquareRootIsometryCommute
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorSqrt

theorem star_eq_self_of_inner_symm {S : ContinuousEndomorphism} (hS : ∀ v w, ⟪S v, w⟫ = ⟪v, S w⟫) : star S = S := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hS]

theorem inner_map_eq_inner_map_of_star_eq_self {g : ContinuousEndomorphism} (h : star g = g) : ∀ v w, ⟪g v, w⟫ = ⟪v, g w⟫ := fun v w => by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h]

theorem hasFDerivAt_mul_self (h₀ : ContinuousEndomorphism) : HasFDerivAt (fun h : ContinuousEndomorphism => h * h)
    (ContinuousLinearMap.mul ℝ ContinuousEndomorphism h₀ + (ContinuousLinearMap.mul ℝ ContinuousEndomorphism).flip h₀) h₀ := by
  have := (hasFDerivAt_id (𝕜 := ℝ) h₀).mul' (hasFDerivAt_id (𝕜 := ℝ) h₀)
  refine this.congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
  simp

theorem contDiffOn_invPosSqrt : ContDiffOn ℝ ∞ invPosSqrt posDefOperators := by
  intro S₀ hS₀
  obtain ⟨hh₀, hsq₀⟩ := posSqrt_mem_and_mul_self_eq hS₀
  let D : ContinuousEndomorphism →L[ℝ] ContinuousEndomorphism := ContinuousLinearMap.mul ℝ ContinuousEndomorphism (posSqrt S₀) +
    (ContinuousLinearMap.mul ℝ ContinuousEndomorphism).flip (posSqrt S₀)
  have hDapp : ∀ X, D X = posSqrt S₀ * X + X * posSqrt S₀ := fun X => rfl
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun X hX => eq_zero_of_mul_add_mul_eq_zero hh₀ hh₀ ?_
    rw [← hDapp]; exact hX
  let Lsq : ContinuousEndomorphism ≃L[ℝ] ContinuousEndomorphism := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have hD : HasFDerivAt (fun h : ContinuousEndomorphism => h * h) (Lsq : ContinuousEndomorphism →L[ℝ] ContinuousEndomorphism) (posSqrt S₀) := by
    exact (hasFDerivAt_mul_self (posSqrt S₀)).congr_fderiv (ContinuousLinearMap.ext fun X => rfl)
  have hsm : ContDiffAt ℝ ∞ (fun h : ContinuousEndomorphism => h * h) (posSqrt S₀) :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let P := hsm.toOpenPartialHomeomorph _ hD hn
  let g := hsm.localInverse hD hn
  have hgP : g = P.symm := rfl
  have hP : ∀ h, P h = h * h := fun h => rfl
  have hg : ContDiffAt ℝ ∞ g S₀ := by
    have := hsm.to_localInverse hD hn
    simp only [hsq₀] at this
    exact this
  have hg0 : g S₀ = posSqrt S₀ := by
    have := hsm.localInverse_apply_image hD hn
    simp only [hsq₀] at this
    exact this
  have hsrc : P.source ∈ 𝓝 (posSqrt S₀) :=
    P.open_source.mem_nhds (hsm.mem_toOpenPartialHomeomorph_source hD hn)
  have htgt : P.target ∈ 𝓝 S₀ := by
    have := hsm.image_mem_toOpenPartialHomeomorph_target hD hn
    simp only [hsq₀] at this
    exact P.open_target.mem_nhds this
  obtain ⟨c, hc, hcv⟩ := exists_pos_mul_norm_sq_le_inner hh₀
  have hgc : ContinuousAt g S₀ := hg.continuousAt
  have hstar : ContinuousAt (fun S => star (g S)) S₀ := continuous_star.continuousAt.comp hgc
  have h1 : ∀ᶠ S in 𝓝 S₀, g S ∈ P.source := hgc.preimage_mem_nhds (by rw [hg0]; exact hsrc)
  have h2 : ∀ᶠ S in 𝓝 S₀, star (g S) ∈ P.source :=
    hstar.preimage_mem_nhds (by
      show P.source ∈ 𝓝 (star (g S₀))
      rw [hg0, star_eq_self_of_inner_symm hh₀.1]; exact hsrc)
  have h3 : ∀ᶠ S in 𝓝 S₀, ‖g S - posSqrt S₀‖ < c := by
    have hct : ContinuousAt (fun S => ‖g S - posSqrt S₀‖) S₀ := (hgc.sub continuousAt_const).norm
    exact hct.eventually (gt_mem_nhds (by simp [hg0, hc]))
  have hev : invPosSqrt =ᶠ[𝓝[posDefOperators] S₀] fun S => Ring.inverse (g S) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [h1, h2, h3, htgt] with S hs1 hs2 hs3 hs4 hS
    have hsq : g S * g S = S := by rw [← hP, hgP]; exact P.right_inv hs4
    have hst : star (g S) = g S := by
      refine P.injOn hs2 hs1 ?_
      rw [hP, hP, ← star_mul, hsq, star_eq_self_of_inner_symm hS.1]
    have hmem : g S ∈ posDefOperators := by
      refine ⟨inner_map_eq_inner_map_of_star_eq_self hst, fun v hv => ?_⟩
      have e1 := hcv v
      have e2 : |⟪(g S - posSqrt S₀) v, v⟫| ≤ ‖g S - posSqrt S₀‖ * ‖v‖ ^ 2 := by
        calc _ ≤ ‖(g S - posSqrt S₀) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖g S - posSqrt S₀‖ * ‖v‖ * ‖v‖ := by
            gcongr; exact (g S - posSqrt S₀).le_opNorm v
          _ = _ := by ring
      have e3 : ⟪g S v, v⟫ = ⟪posSqrt S₀ v, v⟫ + ⟪(g S - posSqrt S₀) v, v⟫ := by
        rw [ContinuousLinearMap.sub_apply, inner_sub_left]; ring
      have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
      rw [e3]
      nlinarith [abs_le.1 e2, mul_lt_mul_of_pos_right hs3 hv2]
    show Ring.inverse (posSqrt S) = Ring.inverse (g S)
    rw [posSqrt_eq_of_mul_self_eq hS hmem hsq]
  have hu : IsUnit (posSqrt S₀) := isUnit_of_mem_posDefOperators hh₀
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (g S₀) := by
    rw [hg0]
    have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [hu.unit_spec] at this
  exact (hinv.comp S₀ hg).contDiffWithinAt.congr_of_eventuallyEq_of_mem hev hS₀

end PositiveOperatorSqrt

open PositiveOperatorSqrt in
theorem existsSmoothInvSqrt : ExistsSmoothInvSqrt :=
  ⟨invPosSqrt, contDiffOn_invPosSqrt, invPosSqrt_one, fun _ hS => ⟨invPosSqrt_mem_posDefOperators hS, invPosSqrt_mul_mul_invPosSqrt hS, invPosSqrt_isInvertible hS, det_pos_of_mem_posDefOperators (invPosSqrt_mem_posDefOperators hS),
    fun _ hS' _ hO hn => mul_invPosSqrt_eq_invPosSqrt_mul_of_isometry hS hS' hO hn⟩⟩

instance instFactExistsSmoothInvSqrt : Fact ExistsSmoothInvSqrt := ⟨existsSmoothInvSqrt⟩

end MonopoleEquations
