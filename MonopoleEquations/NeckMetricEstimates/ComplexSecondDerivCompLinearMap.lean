import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivLogSumNormSq
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace HolomorphicMapRealForm
open ComplexStructureNormalizer

theorem isSmoothNear_comp_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : RealFourSpace →L[ℝ] F)
    {g : F → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g (P x)) : IsSmoothNear (g ∘ P) x := by
  filter_upwards [(P.continuous.tendsto x).eventually hg] with y hy
  exact hy.comp y P.contDiff.contDiffAt

theorem fderiv_fderiv_comp_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : RealFourSpace →L[ℝ] F)
    {g : F → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g (P x)) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ (g ∘ P)) x v w = fderiv ℝ (fderiv ℝ g) (P x) (P v) (P w) := by
  have hev : fderiv ℝ (g ∘ P) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (P y)).comp P := by
    filter_upwards [(P.continuous.tendsto x).eventually hg] with y hy
    rw [fderiv_comp y (hy.differentiableAt (by simp)) P.differentiableAt, P.fderiv]
  rw [hev.fderiv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ g) (P x) :=
    (hg.self_of_nhds.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have H : HasFDerivAt (fun y => (fderiv ℝ g (P y)).comp P)
      (((ContinuousLinearMap.compL ℝ RealFourSpace F ℝ).flip P).comp ((fderiv ℝ (fderiv ℝ g) (P x)).comp P)) x :=
    ((ContinuousLinearMap.compL ℝ RealFourSpace F ℝ).flip P).hasFDerivAt.comp x (hD.hasFDerivAt.comp x P.hasFDerivAt)
  rw [H.fderiv]; rfl

theorem bilin_add_bilin_I_mul_eq_mul_norm_sq (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hB : B 1 Complex.I = B Complex.I 1) (z : ℂ) :
    B z z + B (Complex.I * z) (Complex.I * z) = (B 1 1 + B Complex.I Complex.I) * ‖z‖ ^ 2 := by
  obtain ⟨s, t, rfl⟩ : ∃ s t : ℝ, z = s • (1 : ℂ) + t • Complex.I :=
    ⟨z.re, z.im, by apply Complex.ext <;> simp⟩
  have e2 : Complex.I * (s • (1 : ℂ) + t • Complex.I) = (-t) • (1 : ℂ) + s • Complex.I := by
    apply Complex.ext <;> simp
  have e3 : ‖s • (1 : ℂ) + t • Complex.I‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [e2, e3]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hB]; ring

variable [Fact ComplexSecondDerivCalculus]

theorem inner_complexSecondDeriv_comp_re_re {g : ℝ × ℝ → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g (x 0, x 2)) (v w : RealFourSpace) :
    ⟪complexSecondDeriv (fun y => g (y 0, y 2)) x v, w⟫ = (fderiv ℝ (fderiv ℝ g) (x 0, x 2) (v 0, v 2) (w 0, w 2) +
      fderiv ℝ (fderiv ℝ g) (x 0, x 2) (v 1, v 3) (w 1, w 3)) / 2 := by
  set P : RealFourSpace →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 2) with hP
  have hPa : ∀ y : RealFourSpace, P y = (y 0, y 2) := fun y => rfl
  have hPJ : ∀ y : RealFourSpace, P (complexStructure y) = -(y 1, y 3) := fun y => by simp [hPa, complexStructure_apply]
  have hg' : IsSmoothNear g (P x) := hg
  rw [show (fun y : RealFourSpace => g (y 0, y 2)) = g ∘ P from rfl,
    (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq (isSmoothNear_comp_clm P hg'), fderiv_fderiv_comp_clm P hg', fderiv_fderiv_comp_clm P hg',
    hPJ, hPJ]
  simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  rfl

theorem inner_complexSecondDeriv_comp_fst {g : ℂ → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g (realFourSpaceToComplexPair x).1) (v : RealFourSpace) :
    ⟪complexSecondDeriv (fun y => g (realFourSpaceToComplexPair y).1) x v, v⟫ = Laplacian.laplacian g (realFourSpaceToComplexPair x).1 / 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 := by
  set P : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)) with hP
  have hPa : ∀ y : RealFourSpace, P y = (realFourSpaceToComplexPair y).1 := fun y => rfl
  have hPJ : ∀ y : RealFourSpace, P (complexStructure y) = Complex.I * P y := fun y => by
    rw [hPa, hPa, realFourSpaceToComplexPair_complexStructure]; rfl
  have hg' : IsSmoothNear g (P x) := hg
  have hsym := hg'.self_of_nhds.isSymmSndFDerivAt (n := ∞) (by simp; exact WithTop.coe_le_coe.2 le_top)
  rw [show (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).1) = g ∘ P from rfl,
    (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq (isSmoothNear_comp_clm P hg'), fderiv_fderiv_comp_clm P hg', fderiv_fderiv_comp_clm P hg',
    hPJ, bilin_add_bilin_I_mul_eq_mul_norm_sq _ (hsym 1 Complex.I), InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hPa]
  simp
  ring

theorem inner_complexSecondDeriv_comp_snd {g : ℂ → ℝ} {x : RealFourSpace} (hg : IsSmoothNear g (realFourSpaceToComplexPair x).2) (v : RealFourSpace) :
    ⟪complexSecondDeriv (fun y => g (realFourSpaceToComplexPair y).2) x v, v⟫ = Laplacian.laplacian g (realFourSpaceToComplexPair x).2 / 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2 := by
  set P : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)) with hP
  have hPa : ∀ y : RealFourSpace, P y = (realFourSpaceToComplexPair y).2 := fun y => rfl
  have hPJ : ∀ y : RealFourSpace, P (complexStructure y) = Complex.I * P y := fun y => by
    rw [hPa, hPa, realFourSpaceToComplexPair_complexStructure]; rfl
  have hg' : IsSmoothNear g (P x) := hg
  have hsym := hg'.self_of_nhds.isSymmSndFDerivAt (n := ∞) (by simp; exact WithTop.coe_le_coe.2 le_top)
  rw [show (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = g ∘ P from rfl,
    (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq (isSmoothNear_comp_clm P hg'), fderiv_fderiv_comp_clm P hg', fderiv_fderiv_comp_clm P hg',
    hPJ, bilin_add_bilin_I_mul_eq_mul_norm_sq _ (hsym 1 Complex.I), InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hPa]
  simp
  ring

end HolomorphicMapRealForm
end MonopoleEquations
