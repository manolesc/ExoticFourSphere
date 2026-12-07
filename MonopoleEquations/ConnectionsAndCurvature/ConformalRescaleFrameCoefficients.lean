import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalCurvature

variable {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}

theorem conformalRescale_apply (e : Frame) (φ : RealFourSpace → ℝ) (x : RealFourSpace) : e.conformalRescale φ x = φ x • e x := rfl

theorem basisVector_conformalRescale (e : Frame) (φ : RealFourSpace → ℝ) (i : Fin 4) :
    (e.conformalRescale φ).basisVector i = fun y => φ y • e.basisVector i y := rfl

theorem directionalDeriv_conformalRescale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (e : Frame) (φ : RealFourSpace → ℝ)
    (f : RealFourSpace → A) (x : RealFourSpace) (i : Fin 4) : (e.conformalRescale φ).directionalDeriv i f x = φ x • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv, basisVector_conformalRescale, map_smul]

theorem isSmoothOn_conformalRescale (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) :
    (e.conformalRescale φ).IsSmoothOn U := by
  refine ⟨h.isOpen, ?_, fun x hx => ?_⟩
  · exact hφ.smul h.contDiffOn
  · have hne : φ x ≠ 0 := (hpos x hx).ne'
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (φ x)⁻¹ • e.coframe x) ?_ ?_
    · ext1 v
      simp [conformalRescale_apply, smul_smul, hne, h.frame_apply_coframe hx]
    · ext1 v
      simp [conformalRescale_apply, smul_smul, hne, h.coframe_apply_frame hx]

theorem volumeDensity_conformalRescale (e : Frame) (φ : RealFourSpace → ℝ) (x : RealFourSpace) :
    (e.conformalRescale φ).volumeDensity x = (φ x ^ 4)⁻¹ * e.volumeDensity x := by
  simp only [Frame.volumeDensity, conformalRescale_apply, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, mul_inv]
  rw [abs_pow, Even.pow_abs (by decide : Even 4)]

theorem bracket_basisVector_conformalRescale (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : VectorField.lieBracket ℝ ((e.conformalRescale φ).basisVector i) ((e.conformalRescale φ).basisVector j) x =
      ∑ k, (φ x * e.structureCoeff i j k x + (if j = k then e.directionalDeriv i φ x else 0) -
        (if i = k then e.directionalDeriv j φ x else 0)) • (e.conformalRescale φ).basisVector k x := by
  have hφd : DifferentiableAt ℝ φ x := h.differentiableAt hφ hx
  have hvd : ∀ a, DifferentiableAt ℝ (e.basisVector a) x := fun a => h.differentiableAt (h.contDiffOn_basisVector a) hx
  rw [basisVector_conformalRescale, basisVector_conformalRescale, VectorField.lieBracket_smul_left hφd (hvd i),
    VectorField.lieBracket_smul_right hφd (hvd j), h.vectorFieldBracket_basisVector hx]
  simp only [basisVector_conformalRescale, sub_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_smul, smul_eq_mul]
  simp only [Frame.directionalDeriv, Finset.smul_sum, smul_smul]
  rw [show ∑ k, (φ x * e.structureCoeff i j k x * φ x) • e.basisVector k x = φ x • ∑ k, (φ x * e.structureCoeff i j k x) • e.basisVector k x by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [smul_smul]; congr 1; ring]
  module

theorem structureCoeff_conformalRescale (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (i j k : Fin 4) : (e.conformalRescale φ).structureCoeff i j k x = φ x * e.structureCoeff i j k x +
      (if j = k then e.directionalDeriv i φ x else 0) - (if i = k then e.directionalDeriv j φ x else 0) := by
  unfold Frame.structureCoeff
  rw [bracket_basisVector_conformalRescale h hφ hx]
  exact FrameVectorFieldBracket.coframe_sum_smul_basisVector (isSmoothOn_conformalRescale h hφ hpos) hx _ k

theorem connectionCoeff_conformalRescale (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (i j k : Fin 4) : (e.conformalRescale φ).connectionCoeff i j k x = φ x * e.connectionCoeff i j k x +
      (if i = j then e.directionalDeriv k φ x else 0) - (if i = k then e.directionalDeriv j φ x else 0) := by
  simp only [Frame.connectionCoeff, structureCoeff_conformalRescale h hφ hpos hx]
  split_ifs <;> subst_vars <;> first | ring1 | (exfalso; simp_all)

end ConformalCurvature
end MonopoleEquations
