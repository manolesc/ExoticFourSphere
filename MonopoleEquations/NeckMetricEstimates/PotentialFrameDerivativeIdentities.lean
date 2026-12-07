import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.QuaternionMultiplicationTwoForms
import MonopoleEquations.ConnectionsAndCurvature.CoordinateTraceDeterminant
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace PotentialFrameComplexStructure
open ParallelComplexStructureCurvature

section
variable {F A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem fderiv_clm_comp_apply (Λ : F →L[ℝ] A) {f : RealFourSpace → F} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (Z : RealFourSpace) :
    fderiv ℝ (fun y => Λ (f y)) x Z = Λ (fderiv ℝ f x Z) := by
  have := (Λ.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun L : RealFourSpace →L[ℝ] A => L Z) this

theorem clm_fderiv_apply_eq_of_eventuallyEq (Λ Λ' : F →L[ℝ] A) {f : RealFourSpace → F} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, Λ (f y) = Λ' (f y)) (Z : RealFourSpace) : Λ (fderiv ℝ f x Z) = Λ' (fderiv ℝ f x Z) := by
  rw [← fderiv_clm_comp_apply Λ hf, ← fderiv_clm_comp_apply Λ' hf]
  have : (fun y => Λ (f y)) =ᶠ[𝓝 x] fun y => Λ' (f y) := h
  rw [this.fderiv_eq]
end

def thirdFDeriv (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x

theorem contDiffAt_fderiv_of_contDiffAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {u : RealFourSpace → A} {x : RealFourSpace}
    (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (fderiv ℝ u) x := h.fderiv_right FrameVectorFieldBracket.infty_add_one_le

theorem fderiv_fderiv_fderiv_apply_eq_thirdFDeriv {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ u x) (v w Z : RealFourSpace) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v w) x Z = thirdFDeriv u x Z v w :=
  fderiv_clm_comp_apply ((ContinuousLinearMap.apply ℝ ℝ w) ∘L (ContinuousLinearMap.apply ℝ (RealFourSpace →L[ℝ] ℝ) v))
    ((contDiffAt_fderiv_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt h)).differentiableAt (by simp)) Z

theorem thirdFDeriv_swap_left {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ u x) (a b c : RealFourSpace) :
    thirdFDeriv u x a b c = thirdFDeriv u x b a c := by
  have := ((contDiffAt_fderiv_of_contDiffAt h).isSymmSndFDerivAt FrameVectorFieldBracket.minSmoothness_two_le_infty).eq a b
  unfold thirdFDeriv
  rw [this]

theorem thirdFDeriv_swap_right {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear u x) (a b c : RealFourSpace) :
    thirdFDeriv u x a b c = thirdFDeriv u x a c b := by
  have h0 : ContDiffAt ℝ ∞ u x := h.self_of_nhds
  rw [← fderiv_fderiv_fderiv_apply_eq_thirdFDeriv h0, ← fderiv_fderiv_fderiv_apply_eq_thirdFDeriv h0]
  have : (fun y => fderiv ℝ (fderiv ℝ u) y b c) =ᶠ[𝓝 x] fun y => fderiv ℝ (fderiv ℝ u) y c b := by
    filter_upwards [h] with y hy
    exact (hy.isSymmSndFDerivAt FrameVectorFieldBracket.minSmoothness_two_le_infty).eq b c
  rw [this.fderiv_eq]

theorem fderiv_inner_complexSecondDeriv [Fact ComplexSecondDerivCalculus] {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear u x) (v w Z : RealFourSpace) :
    fderiv ℝ (fun y => ⟪complexSecondDeriv u y v, w⟫) x Z = (thirdFDeriv u x Z v w + thirdFDeriv u x Z (complexStructure v) (complexStructure w)) / 2 := by
  have h0 : ContDiffAt ℝ ∞ u x := h.self_of_nhds
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x := (contDiffAt_fderiv_of_contDiffAt (contDiffAt_fderiv_of_contDiffAt h0)).differentiableAt (by simp)
  let ev : RealFourSpace → RealFourSpace → ((RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) →L[ℝ] ℝ) := fun a b =>
    (ContinuousLinearMap.apply ℝ ℝ b) ∘L (ContinuousLinearMap.apply ℝ (RealFourSpace →L[ℝ] ℝ) a)
  have : (fun y => ⟪complexSecondDeriv u y v, w⟫) =ᶠ[𝓝 x]
      fun y => ((1 / 2 : ℝ) • (ev v w + ev (complexStructure v) (complexStructure w))) (fderiv ℝ (fderiv ℝ u) y) := by
    filter_upwards [h.eventually_nhds] with y hy
    rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq hy]
    simp [ev]; ring
  rw [this.fderiv_eq, fderiv_clm_comp_apply _ hd]
  simp [ev, thirdFDeriv]; ring

abbrev stdBasisVector (i : Fin 4) : RealFourSpace := EuclideanSpace.single i 1

theorem complexStructure_apply_zero (v : RealFourSpace) : complexStructure v 0 = -v 1 := leftRightMulCLM_imaginaryUnit_apply_zero v
theorem complexStructure_apply_one (v : RealFourSpace) : complexStructure v 1 = v 0 := leftRightMulCLM_imaginaryUnit_apply_one v
theorem complexStructure_apply_two (v : RealFourSpace) : complexStructure v 2 = -v 3 := leftRightMulCLM_imaginaryUnit_apply_two v
theorem complexStructure_apply_three (v : RealFourSpace) : complexStructure v 3 = v 2 := leftRightMulCLM_imaginaryUnit_apply_three v
theorem complexStructure_stdBasisVector_zero : complexStructure (stdBasisVector 0) = stdBasisVector 1 := by
  ext i; fin_cases i <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]
theorem complexStructure_stdBasisVector_one : complexStructure (stdBasisVector 1) = -stdBasisVector 0 := by
  ext i; fin_cases i <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]
theorem complexStructure_stdBasisVector_two : complexStructure (stdBasisVector 2) = stdBasisVector 3 := by
  ext i; fin_cases i <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]
theorem complexStructure_stdBasisVector_three : complexStructure (stdBasisVector 3) = -stdBasisVector 2 := by
  ext i; fin_cases i <;> simp [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]

theorem entries_of_comm_complexStructure {B : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, B (complexStructure v) = complexStructure (B v)) :
    (B (stdBasisVector 1) 0 = -B (stdBasisVector 0) 1 ∧ B (stdBasisVector 1) 1 = B (stdBasisVector 0) 0 ∧ B (stdBasisVector 1) 2 = -B (stdBasisVector 0) 3 ∧ B (stdBasisVector 1) 3 = B (stdBasisVector 0) 2) ∧
    (B (stdBasisVector 3) 0 = -B (stdBasisVector 2) 1 ∧ B (stdBasisVector 3) 1 = B (stdBasisVector 2) 0 ∧ B (stdBasisVector 3) 2 = -B (stdBasisVector 2) 3 ∧ B (stdBasisVector 3) 3 = B (stdBasisVector 2) 2) := by
  rw [← complexStructure_stdBasisVector_zero, ← complexStructure_stdBasisVector_two, h, h]
  simp only [complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, and_self]

theorem entries_symm_of_isSymmetric {B : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (i j : Fin 4) :
    B (stdBasisVector i) j = B (stdBasisVector j) i := by
  have := h (stdBasisVector i) (stdBasisVector j)
  simpa [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] using this

theorem comp_entries_sum_eq_zero_of_comm_complexStructure {C D : RealFourSpace →L[ℝ] RealFourSpace} (hC : ∀ v, C (complexStructure v) = complexStructure (C v)) (hD : ∀ v, D (complexStructure v) = complexStructure (D v))
    (sC : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) (sD : ∀ v w, ⟪D v, w⟫ = ⟪v, D w⟫) :
    C (D (stdBasisVector 0)) 1 + C (D (stdBasisVector 2)) 3 = 0 := by
  have key : ∀ (v : RealFourSpace) k, C v k = ∑ m, v m * C (stdBasisVector k) m := by
    intro v k
    have := sC v (stdBasisVector k)
    rw [EuclideanSpace.inner_single_right, PiLp.inner_apply] at this
    simpa [mul_comm] using this
  rw [key, key]
  obtain ⟨⟨c1, c2, c3, c4⟩, c5, c6, c7, c8⟩ := entries_of_comm_complexStructure hC
  obtain ⟨⟨d1, d2, d3, d4⟩, d5, d6, d7, d8⟩ := entries_of_comm_complexStructure hD
  have C01 : C (stdBasisVector 0) 1 = 0 := by linarith [entries_symm_of_isSymmetric sC 0 1]
  have D01 : D (stdBasisVector 0) 1 = 0 := by linarith [entries_symm_of_isSymmetric sD 0 1]
  have C23 : C (stdBasisVector 2) 3 = 0 := by linarith [entries_symm_of_isSymmetric sC 2 3]
  have D23 : D (stdBasisVector 2) 3 = 0 := by linarith [entries_symm_of_isSymmetric sD 2 3]
  have C20 := entries_symm_of_isSymmetric sC 2 0
  have D20 := entries_symm_of_isSymmetric sD 2 0
  have C21 : C (stdBasisVector 2) 1 = -C (stdBasisVector 0) 3 := by linarith [entries_symm_of_isSymmetric sC 2 1]
  have D21 : D (stdBasisVector 2) 1 = -D (stdBasisVector 0) 3 := by linarith [entries_symm_of_isSymmetric sD 2 1]
  simp only [Fin.sum_univ_four, c1, c2, c3, c4, c5, c6, c7, c8, C01, D01, C23, D23, C20, D20, C21, D21]
  ring

theorem fderiv_log_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (Z : RealFourSpace) :
    fderiv ℝ (fun y => Real.log (e.volumeDensity y)) x Z = -∑ j, e.coframe x (fderiv ℝ e x Z (stdBasisVector j)) j := by
  have hd : DifferentiableAt ℝ e x := h.differentiableAt h.contDiffOn hx
  have hf : (fun y => Real.log (e.volumeDensity y)) = fun y => -Real.log (e y).det := by
    funext y; simp [Frame.volumeDensity]
  have h1 := (((FrameDivergenceTrace.differentiableAt_det (e x)).hasFDerivAt.comp x hd.hasFDerivAt).log (h.det_ne_zero hx)).neg
  rw [hf]
  have h2 := congrArg (fun L : RealFourSpace →L[ℝ] ℝ => L Z) h1.fderiv
  refine Eq.trans h2 ?_
  have hne := h.det_ne_zero hx
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    FrameDivergenceTrace.fderiv_det_apply (h.isInvertible x hx), Function.comp_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rfl

end PotentialFrameComplexStructure
end MonopoleEquations
