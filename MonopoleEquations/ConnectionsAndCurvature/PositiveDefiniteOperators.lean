import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorSqrt

abbrev ContinuousEndomorphism := RealFourSpace →L[ℝ] RealFourSpace

theorem ext_orthonormalBasis (b : OrthonormalBasis (Fin 4) ℝ RealFourSpace) {A B : ContinuousEndomorphism} (h : ∀ j, A (b j) = B (b j)) :
    A = B := by
  ext1 v
  rw [← b.sum_repr' v]
  simp [map_sum, map_smul, h]

theorem exists_orthonormalBasis_eigenvectors (S : ContinuousEndomorphism) (hS : ∀ v w, ⟪S v, w⟫ = ⟪v, S w⟫) :
    ∃ (b : OrthonormalBasis (Fin 4) ℝ RealFourSpace) (μ : Fin 4 → ℝ), ∀ i, S (b i) = μ i • b i := by
  have hT : (S : RealFourSpace →ₗ[ℝ] RealFourSpace).IsSymmetric := hS
  have hn : Module.finrank ℝ RealFourSpace = 4 := finrank_euclideanSpace_fin
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => hT.apply_eigenvectorBasis hn i⟩

theorem eigenvalue_pos_of_mem_posDefOperators {h : ContinuousEndomorphism} (hh : h ∈ posDefOperators) {b : OrthonormalBasis (Fin 4) ℝ RealFourSpace} {μ : Fin 4 → ℝ}
    (hb : ∀ i, h (b i) = μ i • b i) (i : Fin 4) : 0 < μ i := by
  have := hh.2 (b i) (b.orthonormal.ne_zero i)
  rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at this
  simpa using this

theorem eq_zero_of_mul_add_mul_eq_zero {h k X : ContinuousEndomorphism} (hh : h ∈ posDefOperators) (hk : k ∈ posDefOperators) (hX : h * X + X * k = 0) : X = 0 := by
  obtain ⟨b, μ, hb⟩ := exists_orthonormalBasis_eigenvectors h hh.1
  obtain ⟨c, ν, hc⟩ := exists_orthonormalBasis_eigenvectors k hk.1
  have key : ∀ i j, ⟪X (c j), b i⟫ = 0 := by
    intro i j
    have e := congrArg (fun T : ContinuousEndomorphism => ⟪T (c j), b i⟫) hX
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.zero_apply, inner_zero_left, inner_add_left] at e
    rw [hh.1, hb, hc, map_smul, real_inner_smul_right, real_inner_smul_left] at e
    have h1 := eigenvalue_pos_of_mem_posDefOperators hh hb i
    have h2 := eigenvalue_pos_of_mem_posDefOperators hk hc j
    have : (μ i + ν j) * ⟪X (c j), b i⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact h3
  have hXc : ∀ j, X (c j) = 0 := fun j => by
    have e : ∀ i, ⟪b i, X (c j)⟫ = 0 := fun i => by rw [real_inner_comm]; exact key i j
    rw [← b.sum_repr' (X (c j))]
    simp [e]
  exact ext_orthonormalBasis c fun j => by rw [hXc]; rfl

theorem eq_of_mul_self_eq_mul_self {h k : ContinuousEndomorphism} (hh : h ∈ posDefOperators) (hk : k ∈ posDefOperators) (e : h * h = k * k) : h = k :=
  sub_eq_zero.1 (eq_zero_of_mul_add_mul_eq_zero hh hk (by rw [mul_sub, sub_mul, e]; abel))

theorem exists_pos_mul_norm_sq_le_inner {h : ContinuousEndomorphism} (hh : h ∈ posDefOperators) : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪h v, v⟫ := by
  have hK : IsCompact (Metric.sphere (0 : RealFourSpace) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : RealFourSpace) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne
    (show Continuous fun v => ⟪h v, v⟫ by fun_prop).continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hu
  refine ⟨⟪h u, u⟫, hh.2 u hu0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : RealFourSpace) 1 := by
    simp [norm_smul, hn.ne']
  have := hmin hw
  simp only [Set.mem_setOf_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at this
  have e : ⟪h v, v⟫ = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪h v, v⟫)) := by
    field_simp
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem isUnit_of_mem_posDefOperators {h : ContinuousEndomorphism} (hh : h ∈ posDefOperators) : IsUnit h := by
  obtain ⟨c, hc, hcv⟩ := exists_pos_mul_norm_sq_le_inner hh
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map h (c := ⟨c, hc.le⟩)
    (by exact_mod_cast hc) fun x => ?_
  have := hcv x
  show ‖x‖ ^ 2 * c ≤ ‖⟪h x, x⟫‖
  rw [Real.norm_eq_abs]
  nlinarith [le_abs_self ⟪h x, x⟫]

theorem det_pos_of_mem_posDefOperators {k : ContinuousEndomorphism} (hk : k ∈ posDefOperators) : 0 < k.det := by
  have hT : (k : RealFourSpace →ₗ[ℝ] RealFourSpace).IsSymmetric := hk.1
  have hn : Module.finrank ℝ RealFourSpace = 4 := finrank_euclideanSpace_fin
  have e := hT.det_eq_prod_eigenvalues hn
  have hpos : ∀ i, 0 < hT.eigenvalues hn i := fun i =>
    eigenvalue_pos_of_mem_posDefOperators hk (b := hT.eigenvectorBasis hn) (fun j => hT.apply_eigenvectorBasis hn j) i
  rw [ContinuousLinearMap.det, e]
  exact Finset.prod_pos fun i _ => by simpa using hpos i

end PositiveOperatorSqrt
end MonopoleEquations
