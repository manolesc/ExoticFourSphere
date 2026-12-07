import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FrameDivergenceTrace

def coordTrace (A : RealFourSpace →L[ℝ] RealFourSpace) : ℝ := ∑ i, A (EuclideanSpace.single i 1) i

theorem coordTrace_eq_trace (A : RealFourSpace →L[ℝ] RealFourSpace) : coordTrace A = LinearMap.trace ℝ RealFourSpace (A : RealFourSpace →ₗ[ℝ] RealFourSpace) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, Matrix.trace]
  simp [coordTrace, LinearMap.toMatrix_apply]

theorem coordTrace_add (A B : RealFourSpace →L[ℝ] RealFourSpace) : coordTrace (A + B) = coordTrace A + coordTrace B := by
  simp [coordTrace, Finset.sum_add_distrib]

theorem coordTrace_smul (a : ℝ) (A : RealFourSpace →L[ℝ] RealFourSpace) : coordTrace (a • A) = a * coordTrace A := by
  simp [coordTrace, Finset.mul_sum]

theorem coordTrace_comp_comm (A B : RealFourSpace →L[ℝ] RealFourSpace) : coordTrace (A ∘L B) = coordTrace (B ∘L A) := by
  rw [coordTrace_eq_trace, coordTrace_eq_trace]
  exact LinearMap.trace_comp_comm' (B : RealFourSpace →ₗ[ℝ] RealFourSpace) (A : RealFourSpace →ₗ[ℝ] RealFourSpace)

theorem coordTrace_smulRight (L : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : coordTrace (L.smulRight v) = L v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [coordTrace, map_sum, mul_comm]

theorem det_eq_sum_perm (A : RealFourSpace →L[ℝ] RealFourSpace) : A.det = ∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (EuclideanSpace.single i 1) (σ i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_apply]
  simp [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]

theorem contDiff_det : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) := by
  simp_rw [det_eq_sum_perm]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  have : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A (EuclideanSpace.single i 1)) :=
    contDiff_id.clm_apply contDiff_const
  exact (contDiff_piLp 2).1 this (σ i)

theorem differentiableAt_det (A : RealFourSpace →L[ℝ] RealFourSpace) : DifferentiableAt ℝ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) A :=
  (contDiff_det.differentiable (by simp)) A

theorem hasDerivAt_det_one_add_smul (A : RealFourSpace →L[ℝ] RealFourSpace) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) (coordTrace A) 0 := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set M := LinearMap.toMatrix b b (A : RealFourSpace →ₗ[ℝ] RealFourSpace)
  set p := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have h : ∀ t : ℝ, (1 + t • A).det = 1 + M.trace * t + p.eval t * t ^ 2 := by
    intro t
    rw [← Matrix.det_one_add_smul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    simp [M, map_add, map_smul, LinearMap.toMatrix_one]
  have htr : M.trace = coordTrace A := by rw [coordTrace_eq_trace, LinearMap.trace_eq_matrix_trace ℝ b]
  rw [show (fun t : ℝ => (1 + t • A).det) = fun t => 1 + M.trace * t + p.eval t * t ^ 2 from
    funext h]
  have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul M.trace).const_add (1:ℝ)
  have h2 := (Polynomial.hasDerivAt p 0).mul (hasDerivAt_pow 2 (0:ℝ))
  exact (h1.add h2).congr_deriv (by simp [htr])

theorem hasDerivAt_det_add_smul {E : RealFourSpace →L[ℝ] RealFourSpace} (hE : E.IsInvertible) (H : RealFourSpace →L[ℝ] RealFourSpace) :
    HasDerivAt (fun t : ℝ => (E + t • H).det) (E.det * coordTrace (E.inverse ∘L H)) 0 := by
  obtain ⟨M, rfl⟩ := hE
  have h : ∀ t : ℝ, ((M : RealFourSpace →L[ℝ] RealFourSpace) + t • H).det =
      (M : RealFourSpace →L[ℝ] RealFourSpace).det * (1 + t • ((M.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L H)).det := by
    intro t
    simp only [ContinuousLinearMap.det, ← LinearMap.det_comp]
    congr 1; ext v; simp
  simp_rw [h, ContinuousLinearMap.inverse_equiv]
  exact (hasDerivAt_det_one_add_smul _).const_mul _

theorem fderiv_det_apply {E : RealFourSpace →L[ℝ] RealFourSpace} (hE : E.IsInvertible) (H : RealFourSpace →L[ℝ] RealFourSpace) :
    fderiv ℝ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) E H = E.det * coordTrace (E.inverse ∘L H) := by
  have hc : HasDerivAt (fun t : ℝ => E + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add E
  have := (differentiableAt_det E).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc (by simp)
  exact this.unique (hasDerivAt_det_add_smul hE H)

end FrameDivergenceTrace
end MonopoleEquations
