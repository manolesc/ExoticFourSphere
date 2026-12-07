import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivCutoffInterpolation
import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivNormalizerInvariance
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SecondDerivComplexStructure

theorem hasUniformDerivBounds_fderiv [Fact UniformDerivBoundsClosedUnderAlgebra] {ι A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ)
    (S : ι → Set RealFourSpace) (w : ι → ℝ) (g : ι → RealFourSpace → A) (h : HasUniformDerivBounds (k + 1) S w g) :
    HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) := by
  have hU : UniformDerivBoundsClosedUnderAlgebra := (‹Fact UniformDerivBoundsClosedUnderAlgebra›).out
  exact (((hU (ι := ι) (E := RealFourSpace) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g).mp h).2

theorem hasUniformDerivBounds_clm_comp [Fact UniformDerivBoundsClosedUnderAlgebra] {ι A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (g : ι → RealFourSpace → A)
    (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w fun i x => L (g i x) := by
  have hU : UniformDerivBoundsClosedUnderAlgebra := (‹Fact UniformDerivBoundsClosedUnderAlgebra›).out
  exact (hU (ι := ι) (E := RealFourSpace) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.1 g L h

theorem fun_complexSecondDeriv_eq {ι : Type} (u : ι → RealFourSpace → ℝ) :
    (fun i => complexSecondDeriv (u i)) = fun i x => complexLinearPartCLM (fderiv ℝ (fderiv ℝ (u i)) x) := by
  funext i
  exact complexSecondDeriv_eq (u i)

end SecondDerivComplexStructure

namespace ComplexSecondDeriv
open SecondDerivComplexStructure

theorem hasUniformDerivBounds_complexSecondDeriv_of_fderiv [Fact UniformDerivBoundsClosedUnderAlgebra] {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (u : ι → RealFourSpace → ℝ)
    (_ : ∀ i, ∀ x ∈ S i, IsSmoothNear (u i) x) (h : HasUniformDerivBounds (k + 1) S w (fun i => fderiv ℝ (u i))) :
    HasUniformDerivBounds k S w fun i => complexSecondDeriv (u i) := by
  rw [fun_complexSecondDeriv_eq]
  exact hasUniformDerivBounds_clm_comp k S w _ complexLinearPartCLM (hasUniformDerivBounds_fderiv k S w _ h)

theorem hasUniformDerivBounds_complexSecondDeriv [Fact UniformDerivBoundsClosedUnderAlgebra] {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (u : ι → RealFourSpace → ℝ)
    (h : HasUniformDerivBounds (k + 2) S w u) : HasUniformDerivBounds k S w fun i => complexSecondDeriv (u i) := by
  rw [fun_complexSecondDeriv_eq]
  exact hasUniformDerivBounds_clm_comp k S w _ complexLinearPartCLM (hasUniformDerivBounds_fderiv k S w _ (hasUniformDerivBounds_fderiv (k + 1) S w u h))

end ComplexSecondDeriv

theorem complexSecondDerivCalculus [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] : ComplexSecondDerivCalculus where
  inner_complexSecondDeriv_eq := ComplexSecondDeriv.inner_apply_eq_fderiv_fderiv
  complexSecondDeriv_selfAdjoint_complexLinear := ComplexSecondDeriv.inner_symm_and_map_complexStructure
  isSmoothNear_complexSecondDeriv := ComplexSecondDeriv.isSmoothNear
  contDiffOn_parametric := ComplexSecondDeriv.contDiffOn_family
  complexSecondDeriv_congr_eventuallyEq := ComplexSecondDeriv.eventuallyEq_of_eventuallyEq
  inner_complexSymmProduct_apply := ComplexSecondDeriv.inner_complexSymmProduct_apply
  norm_complexSymmProduct_le := ComplexSecondDeriv.norm_complexSymmProduct_le
  exists_bilinear_complexSymmProduct := ComplexSecondDeriv.exists_continuousBilinear_eq_complexSymmProduct
  complexSecondDeriv_const_add_linear := ComplexSecondDeriv.const_add_clm_eq_zero
  complexSecondDeriv_add_sub := ComplexSecondDeriv.add_and_sub
  complexSecondDeriv_const_mul := ComplexSecondDeriv.const_mul
  complexSecondDeriv_mul := ComplexSecondDeriv.mul
  complexSecondDeriv_comp := ComplexSecondDeriv.comp
  norm_complexSecondDeriv_le := ComplexSecondDeriv.norm_le_norm_iteratedFDeriv
  complexSecondDeriv_slowlyVarying := ComplexSecondDeriv.le_inner_apply_cutoff_interpolation
  inner_complexSecondDeriv_comp_of_normalizes := ComplexSecondDeriv.inner_complexSecondDeriv_comp_of_normalizesComplexStructure
  hasUniformDerivBounds_complexSecondDeriv := ComplexSecondDeriv.hasUniformDerivBounds_complexSecondDeriv
  hasUniformDerivBounds_weighted := ComplexSecondDeriv.hasUniformDerivBounds_complexSecondDeriv_of_fderiv

instance instFactComplexSecondDerivCalculus [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] : Fact ComplexSecondDerivCalculus :=
  ⟨complexSecondDerivCalculus⟩

end MonopoleEquations
